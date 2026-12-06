//! The regions a record type's views are valid for, and how they move.
//!
//! `wiki/spec/language/lifetimes.md`: "Lifetime arguments are erased regions,
//! separate from runtime generic arity, layout and monomorphization. Erasure
//! does not remove semantic lifetime relations or loan obligations." So a
//! region never selects a structural row: `@'a [u8]` and `@'b [u8]` lower to
//! one byte-view row, and `Message<'a>` and `Message<'b>` to one record row.
//! The region is part of the type the reader compares instead
//! (`body::Regions`), and this module owns what a region is and the two
//! operations that move one:
//!
//! - Substitution. A record row's field types name its declaration's own
//!   lifetime parameters. A value of `Message<'a>` has those parameters at
//!   `'a`, so a field read of it, a literal of it and a store into it see the
//!   field types with the declaration's parameters replaced by the value's
//!   regions (`field_regions`). The same holds for a machine generic over a
//!   lifetime: its signature names its own parameters, and a call sees that
//!   signature with them replaced by the caller's regions.
//! - Instantiation at a call. Nothing in the typed trees records which
//!   region a call passes for each of its callee's lifetime parameters, so
//!   the call infers it: from the type the caller expects of the result, then
//!   from each argument in order (`unify`). One parameter given two regions
//!   is refused. A result lifetime no input carries is the caller's to
//!   choose (lifetimes.md, "Caller-chosen result lifetimes"): where nothing
//!   expected decides it, it is a region variable the result's first use
//!   decides.
//!
//! A named lifetime is the parameter it
//! resolves to (`Region::Parameter`): the declaration that binds it and its
//! position there, which is what substitution replaces. An elided reference's
//! or a byte literal's fixed region keeps the text identity the typed trees
//! render for it (`Region::Fixed`): it stands for one region that no substitution
//! names, so a view of it is a value only of a place of that same region.
//! Storage owned by this invocation instead retains its exact
//! machine and storage root: it cannot establish one of that machine's universal
//! result lifetimes, even when the borrowed window is empty.
use crate::read::refuse_at;

use crate::source_state::type_identity::LifetimeParameterIdentity;
use semantic_vocabulary::MachineId;
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

use crate::Unserved;
use crate::body::{Regions, ValueType};
use crate::read::Program;

mod result_lifetimes;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Region {
    /// A lifetime parameter of a data declaration or a machine.
    Parameter(LifetimeParameterIdentity),
    /// A fixed source type region, by its position in `Program::fixed_regions`.
    Fixed(u32),
    /// Storage held by one owned root of this machine's invocation, distinct
    /// from the backing a reference descriptor stored there may denote.
    Storage {
        machine: MachineId,
        root: OwnedStorageRoot,
    },
    /// A region not yet decided, by its position in
    /// `Program::region_variables` (`Elision::Variables`).
    Variable(u32),
}

impl std::hash::Hash for Region {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            Self::Parameter(parameter) => {
                parameter.declaration.hash(state);
                parameter.ordinal.hash(state);
            }
            Self::Fixed(index) | Self::Variable(index) => index.hash(state),
            Self::Storage { machine, root } => {
                machine.hash(state);
                root.hash(state);
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum OwnedStorageRoot {
    Binding(SymbolHandle),
    Temporary(crate::source_state::expression::ExpressionHandle),
}

/// One region variable. Undecided, it is some region no rule has pinned
/// yet; a typing rule that needs it to be another region decides it
/// (`decide`).
///
/// A variable that stands for a loan also has a ceiling. loans.md lists a
/// loan resource's "captured place" and "parent lifetime" separately: the
/// loan is formed where the program forms it and lives within the storage it
/// lends, so its own region is some region inside the lent place's, not that
/// place's region itself. That is what lets one lifetime take the loans of
/// two places (`selected(left, right, first)` for `selected<'storage>(left:
/// @'storage mutable Cell, right: @'storage mutable Cell, ..)`, a record literal in
/// each arm of a `match`, a reference field assigned from another formal):
/// lifetimes.md, "Returned views": "every reference leaf carrying the
/// selected lifetime remains a possible source". The one region those loans
/// share is within each lent place. Nothing here orders two named regions:
/// a variable is decided as a named region only if that region is every
/// ceiling it has, so a loan of one formal still never passes for a
/// reference of another formal's lifetime.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct RegionVariable {
    /// What the variable was decided as, if it was: a named region, or the
    /// variable it was made one with.
    decided: Option<Region>,
    /// The region the loan this variable stands for is within.
    within: Option<Region>,
    /// The next variable decided to be this same region: a cycle through
    /// every variable made one with this one, so deciding the region asks
    /// each member's ceiling without a search of the table.
    peer: u32,
}

/// One substitution: each listed parameter stands for the region beside it.
pub(crate) type Substitution = Vec<(LifetimeParameterIdentity, Region)>;

/// A source call can reject incompatible named regions once the result,
/// a static argument or writable storage fixes the callee's chosen lifetime.
#[derive(Clone, Copy)]
pub(in crate::read) struct CallRegionSite<'a> {
    pub origin: crate::SourceOrigin,
    pub fixed: &'a [LifetimeParameterIdentity],
    pub intersect: &'a [LifetimeParameterIdentity],
}

/// Two source arguments can have the same lifetime at the first formation of
/// a shared layout. That parameter can be rebound only if both uses agree.
fn record_lifetime_bindings(
    own: &[Region],
    applied: &[Region],
) -> Result<Substitution, &'static str> {
    if own.len() != applied.len() {
        return Err("record applied at another number of regions than it declares");
    }
    let mut bindings = Vec::new();
    for (&parameter, &actual) in own.iter().zip(applied) {
        let Region::Parameter(parameter) = parameter else {
            continue;
        };
        if let Some((_, prior)) = bindings.iter().find(|(key, _)| *key == parameter) {
            if *prior != actual {
                return Err("one retained record region has distinct occurrence arguments");
            }
        } else {
            bindings.push((parameter, actual));
        }
    }
    bindings.retain(|(parameter, actual)| Region::Parameter(*parameter) != *actual);
    Ok(bindings)
}

impl Program<'_> {
    /// A region nothing has decided yet.
    pub(crate) fn fresh_region(&mut self) -> Region {
        self.bounded_region(None)
    }

    /// The region of a loan of storage that is valid for `within`: some
    /// region inside it, which the places the loan is given to decide.
    pub(crate) fn loan_region(&mut self, within: Region) -> Region {
        self.bounded_region(Some(within))
    }

    fn bounded_region(&mut self, within: Option<Region>) -> Region {
        let variable = self.region_variables.len() as u32;
        self.region_variables.push(RegionVariable {
            decided: None,
            within,
            peer: variable,
        });
        Region::Variable(variable)
    }

    /// Decides the undecided `variable` as `other`, which is resolved and is
    /// not `variable`. Two variables become one region with the ceilings of
    /// both. A named region is admitted only when it is every ceiling of the
    /// variable's members: a ceiling that is itself undecided is decided as
    /// that region too, and any other ceiling refuses. On `false` the table
    /// holds partial decisions, which the caller restores.
    fn decide(&mut self, variable: u32, other: Region) -> bool {
        self.region_variables[variable as usize].decided = Some(other);
        if let Region::Variable(joined) = other {
            let peer = self.region_variables[variable as usize].peer;
            self.region_variables[variable as usize].peer =
                self.region_variables[joined as usize].peer;
            self.region_variables[joined as usize].peer = peer;
            return true;
        }
        let mut member = variable;
        loop {
            if let Some(ceiling) = self.region_variables[member as usize].within {
                let admitted = match self.resolved(ceiling) {
                    ceiling if ceiling == other => true,
                    Region::Variable(open) => self.decide(open, other),
                    Region::Parameter(_) | Region::Fixed(_) | Region::Storage { .. } => false,
                };
                if !admitted {
                    return false;
                }
            }
            member = self.region_variables[member as usize].peer;
            if member == variable {
                return true;
            }
        }
    }

    /// `region` as a diagnostic should name it: an undecided loan stands
    /// for the one named region it is within, when there is exactly one.
    pub(in crate::read) fn named_ceiling(&self, region: Region) -> Region {
        self.ceiling_within(region, self.region_variables.len())
    }

    /// An intersection is bounded by every source that contributed to it.
    /// A diagnostic needs only one unrelated input to explain a failed use.
    pub(in crate::read) fn has_region_ceiling(
        &self,
        region: Region,
        matches: impl Fn(Region) -> bool,
    ) -> bool {
        let mut pending = vec![region];
        let mut visited = std::collections::HashSet::new();
        while let Some(region) = pending.pop() {
            let region = self.resolved(region);
            if matches(region) {
                return true;
            }
            match region {
                Region::Variable(variable) => {
                    if !visited.insert(variable) {
                        continue;
                    }
                    let mut member = variable;
                    loop {
                        let row = self.region_variables[member as usize];
                        pending.extend(row.within);
                        member = row.peer;
                        if member == variable {
                            break;
                        }
                    }
                }
                _ => {}
            }
        }
        false
    }

    /// `named_ceiling`, following at most `depth` ceilings: two variables
    /// made one region can each be the other's ceiling.
    fn ceiling_within(&self, region: Region, depth: usize) -> Region {
        let Region::Variable(variable) = self.resolved(region) else {
            return self.resolved(region);
        };
        if depth == 0 {
            return Region::Variable(variable);
        }
        let mut found = None;
        let mut member = variable;
        loop {
            let row = self.region_variables[member as usize];
            if let Some(ceiling) = row.within {
                let ceiling = self.ceiling_within(ceiling, depth - 1);
                match found {
                    // Its own class adds no ceiling.
                    _ if ceiling == Region::Variable(variable) => {}
                    None => found = Some(ceiling),
                    Some(known) if known == ceiling => {}
                    Some(_) => return Region::Variable(variable),
                }
            }
            member = row.peer;
            if member == variable {
                return found.unwrap_or(Region::Variable(variable));
            }
        }
    }
}

impl Program<'_> {
    /// The tuple a `Regions` names.
    pub(crate) fn region_tuple(&self, regions: Regions) -> &[Region] {
        self.region_tuples
            .get(regions.0 as usize)
            .map_or(&[], Vec::as_slice)
    }

    /// The `Regions` of `tuple`, interned: equal tuples get equal handles,
    /// so comparing two types compares their regions.
    pub(crate) fn intern_regions(&mut self, tuple: Vec<Region>) -> Regions {
        if tuple.is_empty() {
            return Regions::NONE;
        }
        if let Some(&regions) = self.region_tuple_index.get(&tuple) {
            return regions;
        }
        let regions = Regions(self.region_tuples.len() as u32);
        self.region_tuple_index.insert(tuple.clone(), regions);
        self.region_tuples.push(tuple);
        regions
    }

    /// The region a text identity stands for, interned.
    pub(crate) fn fixed_region(&mut self, identity: String) -> Region {
        if let Some(&region) = self.fixed_region_index.get(&identity) {
            return region;
        }
        let region = Region::Fixed(self.fixed_regions.len() as u32);
        self.fixed_region_index.insert(identity.clone(), region);
        self.fixed_regions.push(identity);
        region
    }

    /// A copied declaration keeps the named lifetimes of its exact source.
    /// Use the same retained owner that typed reference lookup uses.
    fn declared_lifetimes(
        &self,
        owner: SymbolHandle,
    ) -> impl ExactSizeIterator<Item = LifetimeParameterIdentity> {
        self.typed.executable_lifetime_parameters(owner).into_iter()
    }

    /// The lifetime parameters `owner` declares, as regions in order.
    pub(crate) fn own_regions(&self, owner: SymbolHandle) -> Vec<Region> {
        self.declared_lifetimes(owner)
            .map(Region::Parameter)
            .collect()
    }

    /// An invocation-local outer borrow may end at the call. A region which
    /// also occurs inside a value, in the result, or on another formal keeps
    /// its ordinary loan. Only the requirement's own family members qualify.
    pub(crate) fn scoped_input_addresses(
        &self,
        declaration: SymbolHandle,
        signature: &crate::body::Signature,
    ) -> Vec<usize> {
        let Some(requirement) = self.typed.retained_static_machine_contract(declaration) else {
            return Vec::new();
        };
        let requirement = requirement.signature();
        if !requirement.type_parameters.is_empty() {
            return Vec::new();
        }
        let family = self.machine_lifetimes(requirement.symbol);
        signature
            .borrowed
            .iter()
            .filter_map(|input| {
                let [region @ Region::Parameter(parameter)] = self.region_tuple(input.regions)
                else {
                    return None;
                };
                if input.referent != crate::body::BorrowedReferent::Value
                    || !family.contains(parameter)
                    || signature
                        .parameters
                        .iter()
                        .copied()
                        .chain(signature.result)
                        .any(|value| self.region_tuple(value.regions()).contains(region))
                    || signature.borrowed.iter().any(|other| {
                        other.position != input.position
                            && self.region_tuple(other.regions).contains(region)
                    })
                {
                    return None;
                }
                Some(input.position)
            })
            .collect()
    }

    /// `value_type` with every parameter `substitution` lists replaced by
    /// its region. A type that names no region is unchanged.
    pub(crate) fn substitute(
        &mut self,
        value_type: ValueType,
        substitution: &[(LifetimeParameterIdentity, Region)],
    ) -> ValueType {
        let ValueType::Record(record, qualification, regions) = value_type else {
            return value_type;
        };
        if regions == Regions::NONE || substitution.is_empty() {
            return value_type;
        }
        ValueType::Record(
            record,
            qualification,
            self.substituted_regions(regions, substitution),
        )
    }

    pub(crate) fn substituted_regions(
        &mut self,
        regions: Regions,
        substitution: &[(LifetimeParameterIdentity, Region)],
    ) -> Regions {
        let tuple = self
            .region_tuple(regions)
            .iter()
            .map(|region| match region {
                Region::Parameter(parameter) => substitution
                    .iter()
                    .find(|(bound, _)| bound == parameter)
                    .map_or(*region, |(_, argument)| *argument),
                Region::Fixed(_) | Region::Variable(_) | Region::Storage { .. } => *region,
            })
            .collect();
        self.intern_regions(tuple)
    }

    /// Field types in a closed generic record can name the borrow that
    /// was substituted for a type parameter in the original declaration.
    pub(crate) fn record_region_parameters(
        &self,
        id: MachineId,
        record: semantic_vocabulary::StructuralTypeId,
    ) -> Checked<Vec<Region>> {
        let source = self.record_source(id, record)?;
        let mut own = self.own_regions(source.declaration);
        let mut next_ordinal = own.len();
        if let Some(application) = &source.application {
            for (_, argument) in &application.substitutions {
                let parameters = crate::read::source_records::retained_regions(
                    self.typed,
                    &application.scope,
                    *argument,
                )
                .ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Typing("record application lost its argument regions"),
                    )
                })?;
                for parameter in parameters {
                    match parameter {
                        crate::read::source_records::RetainedRegion::Named(parameter) => {
                            own.push(Region::Parameter(parameter));
                        }
                        crate::read::source_records::RetainedRegion::Elided(_, _) => {
                            own.push(Region::Parameter(LifetimeParameterIdentity {
                                declaration: source.declaration,
                                ordinal: next_ordinal,
                            }));
                            next_ordinal += 1;
                        }
                    }
                }
            }
        }
        Ok(own)
    }

    /// The substitution a value of `record` at `regions` gives its row's
    /// field types: the record's declaration's own parameters, each at the
    /// region the value holds in its place. Empty for a row with no
    /// declaration of its own (a view, an array, a literal) and for a value
    /// at its declaration's own regions.
    pub(crate) fn field_regions(
        &self,
        id: MachineId,
        record: semantic_vocabulary::StructuralTypeId,
        regions: Regions,
    ) -> Checked<Substitution> {
        let declaration = self.source_declaration(id, record)?;
        if !declaration.is_valid() {
            return Ok(Vec::new());
        }
        if regions == Regions::NONE {
            if self
                .record_source(id, record)?
                .application
                .as_ref()
                .is_some_and(|app| {
                    app.substitutions.iter().any(|(_, arg)| {
                        crate::read::source_records::retained_regions(self.typed, &app.scope, *arg)
                            .is_none_or(|parameters| !parameters.is_empty())
                    })
                })
            {
                return Err(refuse_at(
                    id,
                    Unserved::Typing("record occurrence lost its borrowed argument regions"),
                ));
            }
            return Ok(Vec::new());
        }
        let own = self.record_region_parameters(id, record)?;
        let applied = self.region_tuple(regions);
        self.record_field_lifetime_bindings(record, &own, applied)
            .map_err(|reason| refuse_at(id, Unserved::Typing(reason)))
    }

    pub(super) fn record_field_lifetime_bindings(
        &self,
        record: semantic_vocabulary::StructuralTypeId,
        own: &[Region],
        applied: &[Region],
    ) -> Result<Substitution, &'static str> {
        match record_lifetime_bindings(own, applied) {
            Ok(bindings) => Ok(bindings),
            Err(reason) => {
                if own.len() != applied.len() {
                    return Err(reason);
                }
                let mut visited = Vec::new();
                if !self.record_transitively_carries_references(record, &mut visited) {
                    return Ok(Vec::new());
                }
                // A mixed container (e.g. `AccessOutcome<Run<P, T>, AccessReturn<Vacant, T>, E>`)
                // may have a phantom-only child record (`Run<P, T>`) whose type arguments
                // carry regions alongside a reference-carrying child (`AccessReturn<Vacant, T>`).
                // Bind only the regions contributed by non-phantom arguments.
                let Some(source) = self.record_sources.get(record) else {
                    return Err(reason);
                };
                let Some(application) = &source.application else {
                    return Err(reason);
                };
                let own_declared = self.own_regions(source.declaration).len();
                let mut filtered_own = own[..own_declared.min(own.len())].to_vec();
                let mut filtered_applied = applied[..own_declared.min(applied.len())].to_vec();
                let mut offset = own_declared;
                for (_, argument) in &application.substitutions {
                    let Some(parameters) = crate::read::source_records::retained_regions(
                        self.typed,
                        &application.scope,
                        *argument,
                    ) else {
                        return Err(reason);
                    };
                    let count = parameters.len();
                    if offset + count > own.len() {
                        return Err(reason);
                    }
                    if !self.type_argument_is_phantom_only_field(record, *argument) {
                        filtered_own.extend_from_slice(&own[offset..offset + count]);
                        filtered_applied.extend_from_slice(&applied[offset..offset + count]);
                    }
                    offset += count;
                }
                record_lifetime_bindings(&filtered_own, &filtered_applied)
            }
        }
    }

    fn record_transitively_carries_references(
        &self,
        record: semantic_vocabulary::StructuralTypeId,
        visited: &mut Vec<semantic_vocabulary::StructuralTypeId>,
    ) -> bool {
        if visited.contains(&record) {
            return false;
        }
        visited.push(record);
        let carries = self.records.get(record).is_none_or(|row| match &row.shape {
            crate::body::StorageShape::Record(fields) => fields
                .iter()
                .any(|field| self.value_type_carries_references(field.value_type, visited)),
            crate::body::StorageShape::Sum(cases) => cases
                .iter()
                .flat_map(|case| case.fields.iter())
                .any(|field| self.value_type_carries_references(field.value_type, visited)),
            crate::body::StorageShape::FixedArray { element, .. } => {
                self.record_transitively_carries_references(*element, visited)
            }
            crate::body::StorageShape::Reference { .. }
            | crate::body::StorageShape::ElementView { .. }
            | crate::body::StorageShape::BorrowingOpaque { .. } => true,
            crate::body::StorageShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                | terminal_psi::ByteSequenceCarrier::BoundedView { .. },
            ) => true,
            crate::body::StorageShape::Opaque
            | crate::body::StorageShape::TypeParameter(_)
            | crate::body::StorageShape::ByteSequence(_)
            | crate::body::StorageShape::AtomicCell(..)
            | crate::body::StorageShape::PrimitiveScalar { .. } => false,
        });
        visited.pop();
        carries
    }

    fn value_type_carries_references(
        &self,
        value_type: ValueType,
        visited: &mut Vec<semantic_vocabulary::StructuralTypeId>,
    ) -> bool {
        match value_type {
            ValueType::Record(child, _, regions) => {
                regions != Regions::NONE
                    && self.record_transitively_carries_references(child, visited)
            }
            _ => false,
        }
    }

    fn type_argument_is_phantom_only_field(
        &self,
        parent: semantic_vocabulary::StructuralTypeId,
        mut argument: crate::source_state::types::TypeReferenceHandle,
    ) -> bool {
        let table = &self.typed.type_reference_table;
        while table.contains_type_reference(argument) {
            match table.type_reference(argument) {
                crate::source_state::types::TypeReferenceNode::Constrained {
                    base_type, ..
                } => argument = *base_type,
                crate::source_state::types::TypeReferenceNode::Generic { base_symbol, .. }
                | crate::source_state::types::TypeReferenceNode::Named {
                    symbol: base_symbol,
                    ..
                } => {
                    let Some(row) = self.records.get(parent) else {
                        return false;
                    };
                    let mut matched = false;
                    let mut any_carries = false;
                    let mut check_field = |field: &crate::body::RecordField| {
                        if let ValueType::Record(child, _, _) = field.value_type
                            && self
                                .record_sources
                                .get(child)
                                .is_some_and(|src| src.declaration == *base_symbol)
                        {
                            matched = true;
                            let mut visited = Vec::new();
                            if self.record_transitively_carries_references(child, &mut visited) {
                                any_carries = true;
                            }
                        }
                    };
                    match &row.shape {
                        crate::body::StorageShape::Record(fields) => {
                            for field in fields {
                                check_field(field);
                            }
                        }
                        crate::body::StorageShape::Sum(cases) => {
                            for case in cases {
                                for field in &case.fields {
                                    check_field(field);
                                }
                            }
                        }
                        _ => return false,
                    }
                    return matched && !any_carries;
                }
                _ => return false,
            }
        }
        false
    }

    /// Extends `bound` so that `formal`, with `bound` applied, is `actual`,
    /// where `free` are the parameters a call instantiates. Only regions are
    /// compared here: whether the carriers and domains agree is the call's
    /// own argument check, made once every region is bound. A parameter
    /// `bound` already gives another region is refused by name.
    pub(in crate::read) fn unify(
        &mut self,
        id: MachineId,
        argument_site: Option<CallRegionSite<'_>>,
        free: &[LifetimeParameterIdentity],
        formal: ValueType,
        actual: ValueType,
        bound: &mut Substitution,
    ) -> Checked<()> {
        let (ValueType::Record(formal_row, _, formal), ValueType::Record(actual_row, _, actual)) =
            (formal, actual)
        else {
            return Ok(());
        };
        // Two applications of one data declaration lay out their region
        // tuples alike even when a const argument still differs, such as
        // `Holder<Choice<'storage, N>>` read for a callee's `N` against the
        // caller's: the regions bind here and the arguments are compared
        // by the call's nominal check.
        if formal_row != actual_row
            && !matches!(
                (self.record_sources.get(formal_row), self.record_sources.get(actual_row)),
                (Some(formal), Some(actual))
                    if formal.declaration.is_valid() && formal.declaration == actual.declaration
            )
        {
            return Ok(());
        }
        self.unify_regions(id, argument_site, free, formal, actual, bound)
    }

    pub(in crate::read) fn unify_regions(
        &mut self,
        id: MachineId,
        argument_site: Option<CallRegionSite<'_>>,
        free: &[LifetimeParameterIdentity],
        formal: Regions,
        actual: Regions,
        bound: &mut Substitution,
    ) -> Checked<()> {
        let formal = self.region_tuple(formal).to_vec();
        let actual = self.region_tuple(actual).to_vec();
        if formal.len() != actual.len() {
            return Ok(());
        }
        for (formal, actual) in formal.iter().zip(&actual) {
            let Region::Parameter(parameter) = formal else {
                continue;
            };
            if !free.contains(parameter) {
                continue;
            }
            if argument_site.is_some_and(|site| site.intersect.contains(parameter)) {
                // Only the call's chosen region gets narrower. The source
                // loans (including undecided loans of caller storage) keep
                // their identity and their own upper bounds.
                if let Some((_, region)) = bound.iter().find(|(known, _)| known == parameter) {
                    if let Region::Variable(variable) = self.resolved(*region) {
                        let ceiling = self.resolved(*actual);
                        if !self.has_region_ceiling(*region, |known| known == ceiling) {
                            self.bound_variable_within(variable, ceiling);
                        }
                        continue;
                    }
                } else {
                    let chosen = self.loan_region(*actual);
                    bound.push((*parameter, chosen));
                    continue;
                }
            }
            match bound
                .iter()
                .find(|(known, _)| known == parameter)
                .map(|(_, region)| *region)
            {
                // Two regions for one parameter agree only if a region
                // variable can be decided as the other (`agrees`).
                Some(region) if !self.same_region(region, *actual) => {
                    if let Some(site) = argument_site
                        && site.fixed.contains(parameter)
                        && let Some(rejection) = self.fixed_call_lifetime_rejection(
                            id,
                            site.origin,
                            *parameter,
                            region,
                            *actual,
                        )
                    {
                        return Err(rejection);
                    }
                    if let Some(site) = argument_site
                        && let Some(rejection) = self.local_lifetime_rejection(
                            id,
                            site.origin,
                            region,
                            *actual,
                            crate::read::rejections::Destination::Parameter,
                            false,
                        )
                    {
                        return Err(rejection);
                    }
                    return Err(refuse_at(
                        id,
                        Unserved::Typing("call that gives one lifetime two regions"),
                    ));
                }
                Some(_) => {}
                None => bound.push((*parameter, *actual)),
            }
        }
        Ok(())
    }

    pub(in crate::read) fn fixed_call_lifetime_rejection(
        &self,
        id: MachineId,
        at: crate::SourceOrigin,
        formal: LifetimeParameterIdentity,
        known: Region,
        actual: Region,
    ) -> Option<crate::Refusal> {
        // A reborrow can be shortened, but cannot outlive the input that backs it.
        // Keep the required side exact: two upper bounds alone can overlap.
        let required = self.resolved(known);
        let supplied = self.resolved(actual);
        let (Region::Parameter(known), Region::Parameter(actual)) =
            (required, self.named_ceiling(supplied))
        else {
            return None;
        };
        if known == actual {
            return None;
        }
        let name = |parameter| {
            crate::source_state::type_identity::lifetime_parameter_name(self.typed, parameter)
                .map(|name| name.as_str().trim_start_matches('\'').to_owned())
        };
        let callee = self.typed.symbols.display_path(formal.declaration, "::");
        let detail = match (name(formal), name(known), name(actual)) {
            (Some(formal), Some(known), Some(actual)) if known != actual => {
                if matches!(supplied, Region::Variable(_)) {
                    format!(
                        "this call needs `{callee}`'s lifetime `'{formal}` to last for `'{known}`. The supplied borrow is bounded by `'{actual}`, and these are distinct lifetimes"
                    )
                } else {
                    format!(
                        "this call needs `{callee}`'s lifetime `'{formal}` to be both `'{known}` and `'{actual}`, which are distinct lifetimes"
                    )
                }
            }
            _ => format!("this call to `{callee}` requires two distinct input lifetimes to agree"),
        };
        Some(crate::reject(id, at, detail))
    }

    /// Whether `value_type` still names one of `free`.
    pub(crate) fn names_any(
        &self,
        value_type: ValueType,
        free: &[LifetimeParameterIdentity],
    ) -> bool {
        self.regions_name_any(value_type.regions(), free)
    }

    pub(crate) fn regions_name_any(
        &self,
        regions: Regions,
        free: &[LifetimeParameterIdentity],
    ) -> bool {
        self.region_tuple(regions).iter().any(
            |region| matches!(region, Region::Parameter(parameter) if free.contains(parameter)),
        )
    }
}

/// What an elided lifetime stands for, by where the type is written.
/// lifetimes.md, "Returned views": "For an elided output, one unambiguous
/// reference input supplies the relation. ... Several unnamed carried
/// references do not become one source merely because they occupy one
/// parameter. Ambiguous elision requires an explicit relation, not a guess
/// by name or position."
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Elision {
    /// Outside any signature, local or data declaration: an elided
    /// application keeps the regions its own declaration names.
    Declaration,
    /// Inside a data declaration's fields and payloads. lifetimes.md gives
    /// elision to a signature ("For an elided output, one unambiguous
    /// reference input supplies the relation"), says "borrow-carrying data
    /// declares the lifetimes of its views", and says of a named data
    /// application that it must "match the declaration's lifetime arity" and
    /// "use binders declared in the lexical owner". So a field states the
    /// lifetime of every view it stores (`name: @'buffer [u8]`) and the
    /// lifetime arguments of every data it names, directly or behind a
    /// reference (`@'activation mutable Build<'storage>`). An elided one is
    /// refused (`elided_region`, `elided_regions`): it never takes the named
    /// declaration's own binders, which are not the field's owner's, nor one
    /// region shared by every declaration that elides it.
    Members,
    /// In a machine's or requirement's inputs: each elided position is a
    /// fresh lifetime parameter of that declaration, which a call
    /// instantiates like a named one.
    Inputs(SymbolHandle),
    /// In its result: the one lifetime its inputs carry. With several there
    /// is no unambiguous input and the result is refused; with none the
    /// result is a fresh lifetime no input relates, which each caller
    /// chooses (`call_of`) and the body knows nothing about.
    Result(SymbolHandle, InputLifetimes),
    /// On a local's type annotation: a region variable, which the first
    /// value that meets it decides (`agrees`).
    Variables,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum InputLifetimes {
    None,
    One(Region),
    Several,
    Unresolved,
}

impl Program<'_> {
    /// Only regions actually present in an input type or in the borrow of
    /// that input participate. Multiple occurrences of one region agree.
    pub(in crate::read) fn result_elision(
        &self,
        owner: SymbolHandle,
        formals: impl IntoIterator<Item = (ValueType, Regions)>,
    ) -> Elision {
        let mut inputs = InputLifetimes::None;
        for (value, outer) in formals {
            if matches!(value, ValueType::Rigid(_)) {
                return Elision::Result(owner, InputLifetimes::Unresolved);
            }
            for &region in self
                .region_tuple(value.regions())
                .iter()
                .chain(self.region_tuple(outer))
            {
                let region = self.resolved(region);
                if let InputLifetimes::One(previous) = inputs
                    && previous != region
                {
                    return Elision::Result(owner, InputLifetimes::Several);
                }
                inputs = InputLifetimes::One(region);
            }
        }
        Elision::Result(owner, inputs)
    }

    /// The region one elided position stands for here, or `None` where an
    /// elided lifetime keeps the region its own declaration names
    /// (`Elision::Declaration`).
    pub(crate) fn elided_region(&mut self, id: MachineId) -> Checked<Option<Region>> {
        match self.elision {
            Elision::Declaration => Ok(None),
            Elision::Members => Err(refuse_at(
                id,
                Unserved::Typing("data field that elides a view's lifetime"),
            )),
            Elision::Inputs(owner) => Ok(Some(self.mint_lifetime(owner))),
            Elision::Result(_, InputLifetimes::One(region)) => Ok(Some(region)),
            Elision::Result(owner, InputLifetimes::None) => {
                let region = self.mint_lifetime(owner);
                self.elision = Elision::Result(owner, InputLifetimes::One(region));
                Ok(Some(region))
            }
            Elision::Result(
                owner,
                inputs @ (InputLifetimes::Several | InputLifetimes::Unresolved),
            ) => {
                let reason = if inputs == InputLifetimes::Several {
                    "the elided result lifetime is ambiguous because the inputs carry distinct lifetimes. Name the source lifetime in the input and the result"
                } else {
                    "the result lifetime cannot be elided when the reference lifetimes of an input type are unknown. Write the result lifetime explicitly"
                };
                let at = self.typed.symbols.symbol_source_span(owner).map_or(
                    crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    crate::SourceOrigin::of,
                );
                Err(crate::reject(id, at, reason))
            }
            Elision::Variables => Ok(Some(self.fresh_region())),
        }
    }

    /// A fresh lifetime parameter of `owner`, after the ones it declares and
    /// the ones already minted for it.
    fn mint_lifetime(&mut self, owner: SymbolHandle) -> Region {
        let declared = self.declared_lifetimes(owner).len();
        let entry = self
            .elided_lifetimes
            .entry(owner.arena_index() as usize)
            .or_insert(0);
        *entry += 1;
        let minted = *entry;
        Region::Parameter(LifetimeParameterIdentity {
            declaration: owner,
            ordinal: declared + minted - 1,
        })
    }

    /// The regions an elided application of `data` stands for here: one
    /// elided position per lifetime the declaration binds.
    pub(crate) fn elided_regions(
        &mut self,
        id: MachineId,
        data: SymbolHandle,
    ) -> Checked<Vec<Region>> {
        let own = self.own_regions(data);
        if self.elision == Elision::Members && !own.is_empty() {
            return Err(refuse_at(
                id,
                Unserved::Typing("data field that elides a lifetime argument"),
            ));
        }
        let mut regions = Vec::with_capacity(own.len());
        for declared in own {
            regions.push(self.elided_region(id)?.unwrap_or(declared));
        }
        Ok(regions)
    }

    /// Every lifetime parameter of `machine`: the ones it declares, then
    /// the ones its signature's elided positions were given, plus any lifetime
    /// parameters declared by its owning conformance or trait.
    pub(crate) fn machine_lifetimes(
        &self,
        machine: SymbolHandle,
    ) -> Vec<LifetimeParameterIdentity> {
        let declared = self.declared_lifetimes(machine);
        let declared_count = declared.len();
        let elided = if !machine.is_valid() || self.elided_lifetimes.is_empty() {
            0
        } else {
            self.elided_lifetimes
                .get(&(machine.arena_index() as usize))
                .copied()
                .unwrap_or(0)
        };
        // Elided inputs belong to this signature, not its template. Moving
        // them to another owner would join independent input positions.
        let mut lifetimes: Vec<LifetimeParameterIdentity> = declared
            .chain((declared_count..declared_count + elided).map(|ordinal| {
                LifetimeParameterIdentity {
                    declaration: machine,
                    ordinal,
                }
            }))
            .collect();
        if machine.is_valid() {
            let authored = self.typed.lifetime_declaration_owner(machine);
            if let Some((conformance, _)) = self.typed.owned_conformance_realization(authored) {
                for ordinal in 0..conformance.lifetime_parameters.len() {
                    let identity = LifetimeParameterIdentity {
                        declaration: conformance.symbol,
                        ordinal,
                    };
                    if !lifetimes.contains(&identity) {
                        lifetimes.push(identity);
                    }
                }
            } else if let Some((trait_def, _)) = self.typed.trait_machine_signature(authored) {
                for ordinal in 0..trait_def.lifetime_parameters.len() {
                    let identity = LifetimeParameterIdentity {
                        declaration: trait_def.symbol,
                        ordinal,
                    };
                    if !lifetimes.contains(&identity) {
                        lifetimes.push(identity);
                    }
                }
            }
        }
        lifetimes
    }

    /// `region` with every decided variable followed to what it was decided
    /// as.
    pub(in crate::read) fn resolved(&self, mut region: Region) -> Region {
        while let Region::Variable(variable) = region {
            match self
                .region_variables
                .get(variable as usize)
                .and_then(|row| row.decided)
            {
                Some(decided) => region = decided,
                None => break,
            }
        }
        region
    }

    /// An empty result fits any destination, including Unit (`None`), because
    /// evaluation produces no value. Otherwise carriers and domains must match;
    /// deciding region variables can make their lifetimes agree. An annotated
    /// local with an elided lifetime thus retains its initializer's region.
    pub(crate) fn agrees(
        &mut self,
        actual: Option<ValueType>,
        expected: Option<ValueType>,
    ) -> bool {
        if let Some(actual) = actual
            && self.type_excludes_values(actual)
        {
            return true;
        }
        match expected {
            Some(expected) => self.same_type(actual, expected),
            None => actual.is_none(),
        }
    }

    /// Storage correspondence still requires the exact carrier, domains
    /// and regions. An empty value supplies no right to reinterpret a place.
    pub(crate) fn same_type(&mut self, actual: Option<ValueType>, expected: ValueType) -> bool {
        let Some(actual) = actual else {
            return false;
        };
        if actual.erased() != expected.erased() {
            return false;
        }
        if actual.regions() == expected.regions() {
            return true;
        }
        let left = self.region_tuple(actual.regions()).to_vec();
        let right = self.region_tuple(expected.regions()).to_vec();
        if left.len() != right.len() {
            return false;
        }
        let saved = self.region_variables.clone();
        for (left, right) in left.into_iter().zip(right) {
            let (left, right) = (self.resolved(left), self.resolved(right));
            if left == right {
                continue;
            }
            let decided = match (left, right) {
                (Region::Variable(variable), other) | (other, Region::Variable(variable)) => {
                    self.decide(variable, other)
                }
                _ => false,
            };
            if !decided {
                self.region_variables = saved;
                return false;
            }
        }
        true
    }

    pub(in crate::read) fn type_excludes_values(&mut self, actual: ValueType) -> bool {
        if !matches!(actual, ValueType::Record(..)) {
            return false;
        }
        let contracts = crate::body::inhabitation::SourceContracts(&self.records);
        if self.inhabitation.extend(&contracts).is_err() {
            // Missing type metadata supplies no coercion. Ordinary typing
            // will retain its exact-type rule and refuse a mismatch.
            return false;
        }
        crate::body::inhabitation::excludes_result(&self.inhabitation, Some(actual))
    }
}

impl Program<'_> {
    /// A local's declared type: an elided lifetime in it is a region
    /// variable, decided by what the local is first given.
    pub(crate) fn local_type(
        &mut self,
        id: MachineId,
        reference: crate::source_state::types::TypeReferenceHandle,
    ) -> Checked<ValueType> {
        let elision = std::mem::replace(&mut self.elision, Elision::Variables);
        let read = self.value_type(id, reference);
        self.elision = elision;
        read
    }
}

impl Program<'_> {
    /// Whether two regions are one, deciding a region variable if that
    /// makes them so.
    pub(in crate::read) fn same_region(&mut self, left: Region, right: Region) -> bool {
        let (left, right) = (self.resolved(left), self.resolved(right));
        match (left, right) {
            _ if left == right => true,
            (Region::Variable(variable), other) | (other, Region::Variable(variable)) => {
                let saved = self.region_variables.clone();
                let decided = self.decide(variable, other);
                if !decided {
                    self.region_variables = saved;
                }
                decided
            }
            _ => false,
        }
    }

    /// Constrains an undecided region variable to live within `ceiling`
    /// (`variable <= ceiling`) without mutating `ceiling` itself.
    fn bound_variable_within(&mut self, variable: u32, ceiling: Region) {
        let Region::Variable(variable) = self.resolved(Region::Variable(variable)) else {
            return;
        };
        let ceiling = self.resolved(ceiling);
        if ceiling == Region::Variable(variable) {
            return;
        }
        let Region::Variable(bound) = self.loan_region(ceiling) else {
            unreachable!("loan_region always allocates a region variable");
        };
        let linked = self.decide(bound, Region::Variable(variable));
        debug_assert!(linked, "joining two variables never fails");
    }

    /// A region within both `left` and `right`, leaving both inputs untouched.
    fn join_covariant_regions(&mut self, left: Region, right: Region) -> Region {
        let (left, right) = (self.resolved(left), self.resolved(right));
        if left == right {
            return left;
        }
        let joined = self.fresh_region();
        let Region::Variable(variable) = joined else {
            unreachable!("fresh_region always allocates a region variable");
        };
        self.bound_variable_within(variable, left);
        self.bound_variable_within(variable, right);
        joined
    }

    /// Select repeated input binders whose occurrences all admit shared
    /// shortening. Inspect the whole signature before reading any argument:
    /// a later writable referent can make an earlier shared input exact.
    pub(in crate::read) fn intersecting_call_parameters(
        &self,
        id: MachineId,
        signature: &crate::body::Signature,
        free: &[LifetimeParameterIdentity],
        fixed: &[LifetimeParameterIdentity],
    ) -> Vec<LifetimeParameterIdentity> {
        if free.is_empty() {
            return Vec::new();
        }
        let mut counts = vec![0; free.len()];
        let mut invariant = fixed.to_vec();
        // Static callbacks are absent from the runtime parameter vector.
        // A callback that consumes an enclosing lifetime keeps it exact.
        if let Some(parameter) = free.first()
            && let Some(machine) = self.typed.machine_by_symbol(parameter.declaration)
        {
            for operand in self.typed.machine_type_parameters(machine) {
                if let Some(contract) = self.typed.retained_static_machine_contract(operand.symbol)
                {
                    invariant.extend(self.typed.callback_input_lifetimes(contract.signature()));
                }
            }
        }
        for (position, formal) in signature.parameters.iter().enumerate() {
            let borrowed = signature.borrowed(position);
            if let Some(semantic_vocabulary::ScalarType::Callable(contract)) = formal.scalar()
                && let Some(contract) = self.callables.contracts.get(contract)
            {
                // The callback consumes these lifetimes. Its caller cannot
                // replace a parameter by a shorter lifetime of its choice.
                let inputs = contract.signature.parameters.iter().map(|ty| ty.regions());
                let loans = contract.signature.borrowed.iter().map(|loan| loan.regions);
                for regions in inputs.chain(loans) {
                    for &region in self.region_tuple(regions) {
                        if let Region::Parameter(parameter) = region {
                            invariant.push(parameter);
                        }
                    }
                }
            }
            let mut observe = |region: Region, covariant: bool| {
                if let Region::Parameter(parameter) = region
                    && let Some(slot) = free.iter().position(|known| *known == parameter)
                {
                    counts[slot] += 1;
                    if !covariant && !invariant.contains(&parameter) {
                        invariant.push(parameter);
                    }
                }
            };
            if let Some(loan) = borrowed {
                for &region in self.region_tuple(loan.regions) {
                    observe(
                        region,
                        loan.access == language_core::ReferenceAccess::Shared,
                    );
                }
            }
            if let ValueType::Record(row, _, regions) = *formal {
                let tuple = self.region_tuple(regions);
                let covariance = self.covariant_region_positions(id, row, tuple.len());
                // A borrowed slice represents its outer loan a second time
                // in its descriptor. The remaining positions are its elements.
                let skip = usize::from(
                    borrowed
                        .is_some_and(|loan| loan.referent == crate::body::BorrowedReferent::Slice),
                );
                let shared = borrowed
                    .is_none_or(|loan| loan.access == language_core::ReferenceAccess::Shared);
                for (&region, covariant) in tuple.iter().zip(covariance).skip(skip) {
                    observe(region, shared && covariant);
                }
            }
        }
        free.iter()
            .copied()
            .zip(counts)
            .filter_map(|(parameter, count)| {
                (count > 1 && !invariant.contains(&parameter)).then_some(parameter)
            })
            .collect()
    }

    /// A call may present an argument at the shorter region already inferred
    /// from it. Every other position still undergoes ordinary type equality.
    pub(in crate::read) fn call_argument_at_intersection(
        &mut self,
        declared: ValueType,
        formal: ValueType,
        actual: Option<ValueType>,
        intersect: &[LifetimeParameterIdentity],
    ) -> ValueType {
        let Some(actual) = actual else { return formal };
        if intersect.is_empty() || actual.erased() != formal.erased() {
            return formal;
        }
        let ValueType::Record(row, qualification, regions) = formal else {
            return formal;
        };
        let mut expected = self.region_tuple(regions).to_vec();
        let source = self.region_tuple(actual.regions());
        let declared = self.region_tuple(declared.regions());
        if expected.len() != source.len() || declared.len() != expected.len() {
            return formal;
        }
        for ((region, &actual), &parameter) in expected.iter_mut().zip(source).zip(declared) {
            if let Region::Parameter(parameter) = parameter
                && intersect.contains(&parameter)
                && self.has_region_ceiling(*region, |known| known == self.resolved(actual))
            {
                *region = actual;
            }
        }
        ValueType::Record(row, qualification, self.intern_regions(expected))
    }

    /// Which region positions of `row` may be shortened when joining values
    /// from different control-flow arms. Outer reference and view lifetimes
    /// are covariant; regions reached behind `@mutable`, `@write`, or opaque
    /// carriers remain invariant.
    fn covariant_region_positions(
        &self,
        id: MachineId,
        row: semantic_vocabulary::StructuralTypeId,
        arity: usize,
    ) -> Vec<bool> {
        let mut active = Vec::new();
        self.record_region_covariance(id, row, arity, &mut active)
    }

    fn record_region_covariance(
        &self,
        id: MachineId,
        row: semantic_vocabulary::StructuralTypeId,
        arity: usize,
        active: &mut Vec<semantic_vocabulary::StructuralTypeId>,
    ) -> Vec<bool> {
        use crate::body::StorageShape;
        use terminal_psi::{ByteSequenceCarrier, StructuralAccess};

        if arity == 0 {
            return Vec::new();
        }
        if active.contains(&row) {
            return vec![false; arity];
        }
        let Some(record) = self.records.get(row) else {
            return vec![false; arity];
        };
        active.push(row);
        let result = match &record.shape {
            StorageShape::ByteSequence(
                ByteSequenceCarrier::BorrowedView { .. } | ByteSequenceCarrier::BoundedView { .. },
            ) => {
                let mut out = vec![false; arity];
                out[0] = true;
                out
            }
            StorageShape::Reference { referent, access } => {
                let mut out = vec![false; arity];
                out[0] = true;
                if *access == StructuralAccess::SharedBorrow && arity > 1 {
                    let inner = self.record_region_covariance(id, *referent, arity - 1, active);
                    out[1..].copy_from_slice(&inner);
                }
                out
            }
            StorageShape::ElementView {
                element, access, ..
            } => {
                let mut out = vec![false; arity];
                out[0] = true;
                if *access == Some(StructuralAccess::SharedBorrow) && arity > 1 {
                    let inner = self.record_region_covariance(id, *element, arity - 1, active);
                    out[1..].copy_from_slice(&inner);
                }
                out
            }
            StorageShape::FixedArray { element, .. } => {
                self.record_region_covariance(id, *element, arity, active)
            }
            StorageShape::Record(fields) => {
                self.aggregate_region_covariance(id, row, arity, fields.iter(), active)
            }
            StorageShape::Sum(cases) => self.aggregate_region_covariance(
                id,
                row,
                arity,
                cases.iter().flat_map(|case| case.fields.iter()),
                active,
            ),
            StorageShape::Opaque
            | StorageShape::BorrowingOpaque { .. }
            | StorageShape::TypeParameter(_)
            | StorageShape::ByteSequence(_)
            | StorageShape::AtomicCell(..)
            | StorageShape::PrimitiveScalar { .. } => vec![false; arity],
        };
        active.pop();
        result
    }

    fn aggregate_region_covariance<'f>(
        &self,
        id: MachineId,
        row: semantic_vocabulary::StructuralTypeId,
        arity: usize,
        fields: impl Iterator<Item = &'f crate::body::RecordField>,
        active: &mut Vec<semantic_vocabulary::StructuralTypeId>,
    ) -> Vec<bool> {
        let Ok(own) = self.record_region_parameters(id, row) else {
            return vec![false; arity];
        };
        if own.len() != arity {
            return vec![false; arity];
        }
        let mut out = vec![true; arity];
        for field in fields {
            let ValueType::Record(field_row, _, field_regions) = field.value_type else {
                continue;
            };
            let tuple = self.region_tuple(field_regions);
            if tuple.is_empty() {
                continue;
            }
            let field_cov = self.record_region_covariance(id, field_row, tuple.len(), active);
            for (&region, &covariant) in tuple.iter().zip(&field_cov) {
                if !covariant {
                    for (slot, &parameter) in out.iter_mut().zip(&own) {
                        if parameter == region {
                            *slot = false;
                        }
                    }
                }
            }
        }
        out
    }

    /// The expected type handed to one arm of a `match`. Covariant region
    /// positions that are open variables (or inferred from an earlier arm)
    /// receive fresh arm-local variables so one arm's typing cannot pin the
    /// match's shared region before the other arms join.
    pub(in crate::read) fn match_arm_expected(
        &mut self,
        id: MachineId,
        expected: ValueType,
        inferred: bool,
    ) -> ValueType {
        let ValueType::Record(row, qualification, regions) = expected else {
            return expected;
        };
        if regions == Regions::NONE {
            return expected;
        }
        let tuple = self.region_tuple(regions).to_vec();
        let covariant = self.covariant_region_positions(id, row, tuple.len());
        let mut changed = false;
        let mut arm_tuple = Vec::with_capacity(tuple.len());
        for (region, is_covariant) in tuple.into_iter().zip(covariant) {
            let resolved = self.resolved(region);
            if is_covariant && (inferred || matches!(resolved, Region::Variable(_))) {
                arm_tuple.push(self.fresh_region());
                changed = true;
            } else {
                arm_tuple.push(resolved);
            }
        }
        if !changed {
            return expected;
        }
        ValueType::Record(row, qualification, self.intern_regions(arm_tuple))
    }

    /// Joins `arm` into a `match` result type `earlier`. Carriers, access, and
    /// domains must match exactly. Invariant regions require equality;
    /// covariant regions meet at a region variable bounded by every arm,
    /// while explicit outer regions remain rigid.
    pub(in crate::read) fn join_match_arm_type(
        &mut self,
        id: MachineId,
        earlier: ValueType,
        arm: ValueType,
        inferred: bool,
    ) -> Option<ValueType> {
        if earlier.erased() != arm.erased() {
            return None;
        }
        let ValueType::Record(row, qualification, earlier_regions) = earlier else {
            return Some(earlier);
        };
        if earlier_regions == arm.regions() {
            return Some(earlier);
        }
        let left = self.region_tuple(earlier_regions).to_vec();
        let right = self.region_tuple(arm.regions()).to_vec();
        if left.len() != right.len() {
            return None;
        }
        let covariant = self.covariant_region_positions(id, row, left.len());
        let saved = self.region_variables.clone();
        let mut joined = Vec::with_capacity(left.len());
        for ((left, right), is_covariant) in left.into_iter().zip(right).zip(covariant) {
            let (left, right) = (self.resolved(left), self.resolved(right));
            if left == right {
                joined.push(left);
                continue;
            }
            if !is_covariant {
                let decided = match (left, right) {
                    (Region::Variable(variable), other) | (other, Region::Variable(variable)) => {
                        self.decide(variable, other)
                    }
                    _ => false,
                };
                if !decided {
                    self.region_variables = saved;
                    return None;
                }
                joined.push(self.resolved(left));
                continue;
            }
            if inferred {
                joined.push(self.join_covariant_regions(left, right));
            } else {
                match (left, right) {
                    (Region::Variable(variable), ceiling) => {
                        self.bound_variable_within(variable, ceiling);
                        joined.push(Region::Variable(variable));
                    }
                    (required, Region::Variable(variable)) => {
                        if !self.decide(variable, required) {
                            self.region_variables = saved;
                            return None;
                        }
                        joined.push(required);
                    }
                    _ => {
                        self.region_variables = saved;
                        return None;
                    }
                }
            }
        }
        Some(ValueType::Record(
            row,
            qualification,
            self.intern_regions(joined),
        ))
    }

    /// Widens an inferred `mutable` local's covariant regions into fresh
    /// region variables bounded within the initializer's regions, so later
    /// reassignments intersect with the initializer's lifetime instead of
    /// pinning the local to the first assigned lifetime (`lifetimes.md`,
    /// "Carried-loan transport").
    pub(in crate::read) fn open_mutable_local_type(
        &mut self,
        id: MachineId,
        value_type: ValueType,
    ) -> ValueType {
        let ValueType::Record(row, qualification, regions) = value_type else {
            return value_type;
        };
        if regions == Regions::NONE {
            return value_type;
        }
        let tuple = self.region_tuple(regions).to_vec();
        let covariant = self.covariant_region_positions(id, row, tuple.len());
        let mut changed = false;
        let mut opened = Vec::with_capacity(tuple.len());
        for (region, is_covariant) in tuple.into_iter().zip(covariant) {
            let resolved = self.resolved(region);
            if is_covariant {
                let variable = self.fresh_region();
                let Region::Variable(index) = variable else {
                    unreachable!("fresh_region always allocates a region variable");
                };
                self.bound_variable_within(index, resolved);
                opened.push(variable);
                changed = true;
            } else {
                opened.push(resolved);
            }
        }
        if !changed {
            return value_type;
        }
        ValueType::Record(row, qualification, self.intern_regions(opened))
    }

    /// Checks whether `actual` may initialize or overwrite an owned `mutable`
    /// local of type `destination`. An elided covariant lifetime on
    /// `destination` (an undecided `Region::Variable`) records `actual`'s
    /// region as a ceiling via `bound_variable_within`, taking the common
    /// intersection of every assigned lifetime while keeping explicitly
    /// annotated lifetimes rigid (`lifetimes.md`, "Carried-loan transport").
    pub(in crate::read) fn assigns_to_mutable_local(
        &mut self,
        id: MachineId,
        actual: Option<ValueType>,
        destination: ValueType,
    ) -> bool {
        let Some(actual) = actual else {
            return false;
        };
        if self.type_excludes_values(actual) {
            return true;
        }
        if actual.erased() != destination.erased() {
            return false;
        }
        let ValueType::Record(row, _, dest_regions) = destination else {
            return true;
        };
        if actual.regions() == dest_regions {
            return true;
        }
        let left = self.region_tuple(actual.regions()).to_vec();
        let right = self.region_tuple(dest_regions).to_vec();
        if left.len() != right.len() {
            return false;
        }
        let covariant = self.covariant_region_positions(id, row, left.len());
        let saved = self.region_variables.clone();
        for ((actual_region, dest_region), is_covariant) in
            left.into_iter().zip(right).zip(covariant)
        {
            let (actual_region, dest_region) =
                (self.resolved(actual_region), self.resolved(dest_region));
            if actual_region == dest_region {
                continue;
            }
            if is_covariant {
                match (actual_region, dest_region) {
                    (ceiling, Region::Variable(variable)) => {
                        self.bound_variable_within(variable, ceiling);
                    }
                    (Region::Variable(variable), required) => {
                        if !self.decide(variable, required) {
                            self.region_variables = saved;
                            return false;
                        }
                    }
                    _ => {
                        self.region_variables = saved;
                        return false;
                    }
                }
            } else {
                let decided = match (actual_region, dest_region) {
                    (Region::Variable(variable), other) | (other, Region::Variable(variable)) => {
                        self.decide(variable, other)
                    }
                    _ => false,
                };
                if !decided {
                    self.region_variables = saved;
                    return false;
                }
            }
        }
        true
    }
}

impl Program<'_> {
    /// Whether the signature of `supplied` (formals, then result) is the
    /// signature of `required` once `supplied`'s own lifetimes are
    /// instantiated with `required`'s regions, as a call of it from
    /// `required`'s body would instantiate them (`call_of`). Two
    /// declarations name their lifetimes under different owners, so equal
    /// signatures are never equal value for value.
    pub(crate) fn closed_requirement_lifetimes(
        &self,
        symbol: SymbolHandle,
    ) -> Vec<LifetimeParameterIdentity> {
        let mut lifetimes = self.machine_lifetimes(symbol);
        if symbol.is_valid()
            && let Some(closed) = self.typed.closed_requirement_application(symbol)
            && let Some(scope) = closed.trait_scope.scope(self.typed)
        {
            scope.with_identity_scopes(self.typed, |frames| {
                for owner in std::iter::once(scope.argument_owner)
                    .chain(frames.iter().map(|frame| frame.argument_owner))
                {
                    if owner.is_valid() {
                        for identity in self.machine_lifetimes(owner) {
                            if !lifetimes.contains(&identity) {
                                lifetimes.push(identity);
                            }
                        }
                    }
                }
            });
        }
        lifetimes
    }

    /// Every `Region::Parameter` carried in this signature's parameters, result
    /// or borrowed regions (excluding concrete fixed or local storage regions).
    pub(crate) fn signature_parameter_lifetimes(
        &self,
        signature: &crate::body::Signature,
    ) -> Vec<LifetimeParameterIdentity> {
        let mut lifetimes = Vec::new();
        let mut push = |regions: crate::body::Regions| {
            for &region in self.region_tuple(regions) {
                if let Region::Parameter(identity) = self.resolved(region)
                    && !lifetimes.contains(&identity)
                {
                    lifetimes.push(identity);
                }
            }
        };
        for parameter in &signature.parameters {
            push(parameter.regions());
        }
        if let Some(result) = signature.result {
            push(result.regions());
        }
        for borrowed in &signature.borrowed {
            push(borrowed.regions);
        }
        lifetimes
    }

    pub(crate) fn same_signature(
        &mut self,
        id: MachineId,
        required: &crate::body::Signature,
        supplied: &crate::body::Signature,
        supplied_machine: SymbolHandle,
    ) -> Checked<bool> {
        let free = self.machine_lifetimes(supplied_machine);
        self.same_signature_with_free(id, required, supplied, &free)
    }

    pub(crate) fn same_signature_with_free(
        &mut self,
        id: MachineId,
        required: &crate::body::Signature,
        supplied: &crate::body::Signature,
        free: &[LifetimeParameterIdentity],
    ) -> Checked<bool> {
        if required.parameters.len() != supplied.parameters.len()
            || required.result.is_some() != supplied.result.is_some()
            || required.borrowed.len() != supplied.borrowed.len()
            || required
                .borrowed
                .iter()
                .zip(&supplied.borrowed)
                .any(|(required, supplied)| {
                    required.position != supplied.position
                        || required.access != supplied.access
                        || required.home != supplied.home
                })
        {
            return Ok(false);
        }
        let pairs: Vec<(ValueType, ValueType)> = supplied
            .parameters
            .iter()
            .copied()
            .zip(required.parameters.iter().copied())
            .chain(supplied.result.zip(required.result))
            .collect();
        let mut bound = Substitution::new();
        for (formal, actual) in &pairs {
            self.unify(id, None, free, *formal, *actual, &mut bound)?;
        }
        for (formal, actual) in supplied.borrowed.iter().zip(&required.borrowed) {
            self.unify_regions(id, None, free, formal.regions, actual.regions, &mut bound)?;
        }
        Ok(pairs
            .iter()
            .all(|(formal, actual)| self.substitute(*formal, &bound) == *actual)
            && supplied
                .borrowed
                .iter()
                .zip(&required.borrowed)
                .all(|(formal, actual)| {
                    self.substituted_regions(formal.regions, &bound) == actual.regions
                }))
    }
}

impl Program<'_> {
    /// Resolve an explicitly named outer borrow against its source occurrence.
    pub(in crate::read) fn named_reference_region(
        &self,
        machine: MachineId,
        reference: crate::source_state::types::TypeReferenceHandle,
        lexical_owner: SymbolHandle,
        tag: &str,
    ) -> Checked<Region> {
        let owner = match self
            .typed
            .type_reference_table
            .operand_lifetime_owner(reference)
        {
            retained if retained.is_valid() => retained,
            _ => lexical_owner,
        };
        crate::read::places::reference_lifetime_declared(self.typed, machine, reference, owner)?;
        let parameter = self
            .typed
            .type_reference_table
            .operand_lifetimes(reference)
            .first()
            .copied()
            .filter(|region| region.declaration.is_valid())
            .or_else(|| {
                crate::source_state::type_identity::lifetime_parameter_identity(
                    self.typed, owner, tag,
                )
            })
            .ok_or_else(|| {
                refuse_at(
                    machine,
                    Unserved::Type("borrowed view has no complete owned region identity"),
                )
            })?;
        Ok(Region::Parameter(parameter))
    }

    /// The outer region of a borrowed view, resolved from the same retained
    /// source occurrence as its type. Element regions remain separate tuple
    /// positions; a borrowed descriptor cannot erase what its elements carry.
    pub(in crate::read) fn borrowed_view_region(
        &mut self,
        machine: MachineId,
        reference: crate::source_state::types::TypeReferenceHandle,
        lexical_owner: SymbolHandle,
        identity: &str,
    ) -> Checked<Region> {
        use crate::source_state::types::TypeReferenceNode;
        Ok(
            match self.typed.type_reference_table.type_reference(reference) {
                TypeReferenceNode::Reference {
                    lifetime: Some(tag),
                    ..
                } => {
                    self.named_reference_region(machine, reference, lexical_owner, tag.as_str())?
                }
                // Elided: a synthetic parameter bound to a substituted type
                // argument while reading record members, else a fresh lifetime
                // of the signature, a region variable of a local, refused in a
                // field, or the one identity it has anywhere else.
                _ => {
                    if let Some(region) = self.elided_member_regions.iter().rev().find_map(
                        |(bound_handle, bound_slot, region)| {
                            (*bound_handle == reference && *bound_slot == 0).then_some(*region)
                        },
                    ) {
                        region
                    } else {
                        match self.elided_region(machine)? {
                            Some(region) => region,
                            None => self.fixed_region(identity.to_owned()),
                        }
                    }
                }
            },
        )
    }

    /// A slice formal keeps its outer lifetime on the binding. Bare slices
    /// use the same carrier and contribute only their elements' lifetimes.
    pub(in crate::read) fn direct_element_view_formal(
        &self,
        slots: &[crate::read::Slot],
        place: &crate::Expression,
    ) -> bool {
        let (crate::ExpressionKind::Slot(slot), Some(ValueType::Record(row, _, _))) =
            (&place.kind, place.result)
        else {
            return false;
        };
        slots.get(*slot).is_some_and(|slot| slot.borrowed.is_some())
            && self.records.get(row).is_some_and(|row| {
                matches!(
                    row.shape,
                    crate::StorageShape::ElementView { access: None, .. }
                )
            })
    }

    /// Collection values retain their elements' complete region tuple. A
    /// borrowed element view prefixes its own region; only that one position
    /// is removed when checking an element against the collection's type.
    pub(in crate::read) fn collection_element_regions(
        &mut self,
        id: MachineId,
        collection: semantic_vocabulary::StructuralTypeId,
        regions: Regions,
        direct_formal: bool,
    ) -> Checked<Regions> {
        let borrowed = direct_formal
            || matches!(
                self.data_type(id, collection)?.shape,
                crate::StorageShape::ElementView {
                    access: Some(_),
                    ..
                }
            );
        if !borrowed {
            return Ok(regions);
        }
        let (_, elements) = self.region_tuple(regions).split_first().ok_or_else(|| {
            refuse_at(
                id,
                Unserved::Typing("borrowed sequence without its outer region"),
            )
        })?;
        Ok(self.intern_regions(elements.to_vec()))
    }
}

impl Program<'_> {
    /// A nested argument expression may determine a callee lifetime that no
    /// earlier argument bound. Give that expectation an existing region
    /// variable, not the callee's rigid parameter. The real argument is still
    /// unified with the original declared type by `call_of` afterward.
    pub(in crate::read) fn argument_context(
        &mut self,
        value_type: ValueType,
        free: &[LifetimeParameterIdentity],
        bound: &Substitution,
    ) -> ValueType {
        if value_type.regions() == Regions::NONE || free.is_empty() {
            return value_type;
        }
        let tuple = self.region_tuple(value_type.regions()).to_vec();
        let mut contextual = Substitution::new();
        for region in tuple {
            let Region::Parameter(parameter) = region else {
                continue;
            };
            if !free.contains(&parameter)
                || bound.iter().any(|(known, _)| *known == parameter)
                || contextual.iter().any(|(known, _)| *known == parameter)
            {
                continue;
            }
            let variable = self.fresh_region();
            contextual.push((parameter, variable));
        }
        self.substitute(value_type, &contextual)
    }
}
