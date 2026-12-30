// Verifies existential package constructions, openings, projections,
// invocations, and field stores in a `TerminalModule`, recording the checked
// concrete types and contracts in `CheckedPackageSites`.
//
// A package hides one or more opaque witness types behind a record schema.
// `check_package_sites_indexed` validates the schema and opening tables,
// checks witness binder uniqueness and copy evidence (`witnesses.rs`), records
// every projected descriptor/reference/owner (`opening.rs`), and then walks
// every machine operation to verify constructions (`construction.rs`),
// invocations (`opening.rs`), dependent field stores (`store.rs`), and that no
// operation or terminator enters a witness-protected package field without its
// checked opening (`fields.rs`). The operational record and its descriptors
// keep the same runtime representation throughout.
//
// Scope boundary: this module checks witness substitution, opening scope,
// storage-version preservation, and package field boundaries. Ordinary affine
// and custody checking still validates live ownership, borrows, and
// restoration of concrete lenders.

use std::hash::{BuildHasher, Hash};

use semantic_vocabulary::{
    CallableContractId, MachineId, OperationId, ScalarType, StructuralFieldId, StructuralTypeId,
    ValueId,
};
use terminal_psi::{
    Operation, OperationKind, RecordFieldValue, StructuralAccess, StructuralArgument,
    StructuralFieldDeclaration, StructuralFieldType, StructuralParameterDeclaration,
    StructuralPathSegment, StructuralTypeShape, TerminalMachine, TerminalModule,
    TerminalPackageEvent, TerminalPackageOpening, TerminalPackageSchema,
};

use crate::descriptor_lifetimes::StructuralTypeIndex;

mod construction;
mod fields;
mod opening;
mod owned;
mod requirements;
mod restoration;
mod returned;
pub(crate) use returned::{ReturnedReferences, returned_referents};
mod store;
mod subjects;
#[path = "substitution/substitution.rs"]
mod substitution;
mod versions;
mod witnesses;

use construction::construction;
use fields::{check_field_accesses, enters_package};
use opening::{invocation, projection};
pub use restoration::local_call_write_origins;
pub(crate) use restoration::{local_mutable_field_homes, opened_call_homes};
use substitution::Substitution;

/// The hidden referent of the inline reference actually stored at this path.
/// Following the reference into its pointee no longer selects the stored loan.
pub fn hidden_reference_referent(
    module: &TerminalModule,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<StructuralTypeId> {
    fields::hidden_reference_field(module, root, path).map(|member| member.referent)
}

type Site = (MachineId, OperationId);

struct HashIndexMap<K, V> {
    slots: Vec<Option<(K, V)>>, // Power-of-two open-addressed table using linear probing; empty until first insert.
    len: usize,
}

impl<K, V> Default for HashIndexMap<K, V> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }
}

impl<K: std::fmt::Debug, V: std::fmt::Debug> std::fmt::Debug for HashIndexMap<K, V> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_map()
            .entries(self.slots.iter().flatten().map(|(key, value)| (key, value)))
            .finish()
    }
}

impl<K: Eq + Hash, V> HashIndexMap<K, V> {
    fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn with_capacity(cap: usize) -> Self {
        if cap == 0 {
            return Self::default();
        }
        let slots_len = ((cap * 10) / 7 + 1).next_power_of_two().max(8);
        let mut slots = Vec::with_capacity(slots_len);
        slots.resize_with(slots_len, || None);
        Self { slots, len: 0 }
    }

    fn hash_key(key: &K) -> usize {
        arena::BuildIndexHasher.hash_one(key) as usize
    }

    fn get(&self, key: &K) -> Option<&V> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_key(key) & mask;
        while let Some((existing, value)) = &self.slots[slot_index] {
            if existing == key {
                return Some(value);
            }
            slot_index = (slot_index + 1) & mask;
        }
        None
    }

    fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    fn insert(&mut self, key: K, value: V) -> Option<V> {
        // Grow at 70% load factor using integer multiply to avoid division.
        if self.slots.is_empty() || (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_key(&key) & mask;
        while let Some((existing, existing_value)) = &mut self.slots[slot_index] {
            if existing == &key {
                return Some(std::mem::replace(existing_value, value));
            }
            slot_index = (slot_index + 1) & mask;
        }
        self.slots[slot_index] = Some((key, value));
        self.len += 1;
        None
    }

    fn grow(&mut self) {
        let new_cap = (self.slots.len() * 2).max(8);
        let mut next: Vec<Option<(K, V)>> = Vec::with_capacity(new_cap);
        next.resize_with(new_cap, || None);
        let mask = new_cap - 1;
        for entry in self.slots.drain(..).flatten() {
            let mut slot_index = Self::hash_key(&entry.0) & mask;
            while next[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next[slot_index] = Some(entry);
        }
        self.slots = next;
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Projected {
    Descriptor(ValueId),
    Reference(semantic_vocabulary::PlaceId),
    Owner(semantic_vocabulary::PlaceId),
}
type ProjectedOrigins = HashIndexMap<(MachineId, Projected), (u32, OperationId)>;

#[derive(Default, Debug)]
pub struct CheckedPackageSites {
    fields: HashIndexMap<(MachineId, OperationId, StructuralFieldId), StructuralFieldType>, // Instantiated field type at Construct/Project sites.
    calls: HashIndexMap<Site, CallableContractId>, // Verified callable contract at Invoke sites.
    stored: HashIndexMap<Site, StructuralFieldType>, // Substituted destination field type at Store sites.
    repacked_fields: HashIndexMap<(MachineId, OperationId, StructuralFieldId), OperationId>, // Projection producer supplying each repacked field.
    projected_fields: HashIndexMap<Site, StructuralFieldId>, // Declared field ID read at each Project site.
    descriptors: HashIndexMap<Site, (u32, CallableContractId)>, // (opening_index, abstract_contract) for projected/invoked/stored descriptors.
    arguments: HashIndexMap<(MachineId, OperationId, usize), (StructuralTypeId, StructuralAccess)>, // Authenticated (type, access) per structural call arg.
}

impl CheckedPackageSites {
    pub fn field_type(
        &self,
        machine: MachineId,
        operation: OperationId,
        field: StructuralFieldId,
    ) -> Option<&StructuralFieldType> {
        self.fields.get(&(machine, operation, field))
    }

    /// A pack or a projection can rename the indices on its own field.
    /// Both sides retain the same field path and every domain's exact theory.
    pub fn field_memberships(
        &self,
        module: &TerminalModule,
        machine: MachineId,
        operation: &Operation,
        field: StructuralFieldId,
        public: &crate::structural_qualifications::Memberships,
        actual: &crate::structural_qualifications::Memberships,
    ) -> bool {
        if self
            .field_type(machine, operation.id, field)
            .and_then(StructuralFieldType::as_structural)
            .is_none()
        {
            return false;
        }
        let type_index = StructuralTypeIndex::new(&module.types.structural_types);
        Self::field_substitution(module, &type_index, machine, operation, field)
            .is_some_and(|substitution| substitution.memberships(module, public, actual))
    }

    fn field_substitution<'a>(
        module: &'a TerminalModule,
        type_index: &'a StructuralTypeIndex<'a>,
        machine: MachineId,
        operation: &Operation,
        field: StructuralFieldId,
    ) -> Option<Substitution<'a>> {
        let sites = &module.execution.packages.sites;
        let index = find_package_site_index(sites, (machine, operation.id))?;
        let (record, witnesses) = match &sites[index].event {
            TerminalPackageEvent::Construct { witnesses } => (
                operation.result.structural()?.structural_type,
                witnesses.as_slice(),
            ),
            TerminalPackageEvent::Project {
                opening: index,
                field: selected,
            } if *selected == field => {
                let row = opening(module, machine, *index).ok()?;
                (row.record, row.witnesses.as_slice())
            }
            _ => return None,
        };
        Some(Substitution {
            type_index,
            public: &schema(module, record).ok()?.witnesses,
            actual: witnesses,
        })
    }

    /// The destination field after substituting this package's live witness.
    pub fn stored_field_type(
        &self,
        machine: MachineId,
        operation: OperationId,
    ) -> Option<&StructuralFieldType> {
        self.stored.get(&(machine, operation))
    }

    pub fn stored_type(
        &self,
        machine: MachineId,
        operation: OperationId,
    ) -> Option<StructuralTypeId> {
        self.stored_field_type(machine, operation)?.as_structural()
    }

    /// The projection that supplied a dependent operand for this repacking.
    /// Both operations belong to the same machine and checked storage version.
    pub fn repacked_field(
        &self,
        machine: MachineId,
        operation: OperationId,
        field: StructuralFieldId,
    ) -> Option<OperationId> {
        self.repacked_fields
            .get(&(machine, operation, field))
            .copied()
    }

    pub fn projected_field(
        &self,
        machine: MachineId,
        operation: OperationId,
    ) -> Option<StructuralFieldId> {
        self.projected_fields.get(&(machine, operation)).copied()
    }

    /// Structural type produced by an independently checked projection of
    /// this operation's exact package field.
    pub fn projected_structural_type(
        &self,
        machine: MachineId,
        operation: OperationId,
    ) -> Option<StructuralTypeId> {
        let field = self.projected_field(machine, operation)?;
        self.field_type(machine, operation, field)?.as_structural()
    }

    /// Check the complete membership set before a declared owner field is
    /// moved into its opening. Only this operation's checked field can rename
    /// a carrier, and every live domain must follow that same substitution.
    pub fn moved_owner_carries(
        &self,
        module: &TerminalModule,
        machine: &TerminalMachine,
        operation: &Operation,
        public_type: StructuralTypeId,
        public: &crate::structural_qualifications::Memberships,
    ) -> bool {
        self.moved_owner_carries_indexed(module, None, machine, operation, public_type, public)
    }

    pub fn moved_owner_carries_indexed(
        &self,
        module: &TerminalModule,
        type_index: Option<&StructuralTypeIndex<'_>>,
        machine: &TerminalMachine,
        operation: &Operation,
        public_type: StructuralTypeId,
        public: &crate::structural_qualifications::Memberships,
    ) -> bool {
        use crate::structural::primitive_place::static_projection_tip;

        let OperationKind::MoveStructuralValue { source } = &operation.kind else {
            return false;
        };
        let Some(result) = operation.result.structural() else {
            return false;
        };
        let Some(field) = self.projected_field(machine.id, operation.id) else {
            return false;
        };
        if self
            .field_type(machine.id, operation.id, field)
            .and_then(StructuralFieldType::as_structural)
            != Some(result.structural_type)
        {
            return false;
        }
        let Some(root) = machine.structural_place_type(source.place) else {
            return false;
        };
        // Transfer replay already owns this index. Standalone callers only
        // build one after confirming the operation has a checked projection.
        let local_index;
        let types = match type_index {
            Some(index) => index,
            None => {
                local_index = StructuralTypeIndex::new(&module.types.structural_types);
                &local_index
            }
        };
        if static_projection_tip(types, root, &source.path).map(|selected| selected.id)
            != Some(public_type)
        {
            return false;
        }
        Self::field_substitution(module, types, machine.id, operation, field).is_some_and(
            |substitution| {
                substitution.membership_slices(
                    module,
                    &public.whole,
                    &public.projected,
                    &result.qualifications,
                    &result.projected_qualifications,
                )
            },
        )
    }

    /// Contracts a selected descriptor may implement at this opened package call.
    /// This bounds the type of a descriptor already found by value flow.
    pub fn admitted_invocation_contracts(
        &self,
        module: &TerminalModule,
        machine: MachineId,
        operation: OperationId,
    ) -> Option<Vec<CallableContractId>> {
        let &(index, contract) = self.descriptors.get(&(machine, operation))?;
        let witnesses = &opening(module, machine, index).ok()?.witnesses;
        let type_index = StructuralTypeIndex::new(&module.types.structural_types);
        Some(
            module
                .execution
                .callables
                .contracts
                .iter()
                .filter(|candidate| {
                    candidate.id != contract
                        && opened_callable_admits_indexed(
                            module,
                            &type_index,
                            witnesses,
                            contract,
                            candidate.id,
                        )
                })
                .map(|candidate| candidate.id)
                .collect(),
        )
    }

    /// Check the concrete contract on the descriptor actually read. Repeated
    /// occurrences of one witness must denote one type. The call also checks
    /// the separately stored argument against the concrete machine parameter.
    pub fn admits_descriptor(
        &self,
        module: &TerminalModule,
        machine: MachineId,
        operation: OperationId,
        actual: CallableContractId,
    ) -> bool {
        let Some(&(index, abstract_contract)) = self.descriptors.get(&(machine, operation)) else {
            return false;
        };
        let Ok(opened) = opening(module, machine, index) else {
            return false;
        };
        opened_callable_admits(module, &opened.witnesses, abstract_contract, actual)
    }

    /// At a checked call, the declared type of the field borrowed from the
    /// opened package. Ordinary custody checking still validates the path.
    pub fn borrowed_argument(
        &self,
        machine: MachineId,
        operation: OperationId,
        index: usize,
    ) -> Option<StructuralTypeId> {
        let &(ty, access) = self.arguments.get(&(machine, operation, index))?;
        (access != StructuralAccess::Owned).then_some(ty)
    }

    /// The argument authenticated by this opening. An owned argument has to
    /// be the complete projected owner of the same live package.
    pub fn invocation_argument(
        &self,
        machine: MachineId,
        operation: OperationId,
        index: usize,
    ) -> Option<StructuralTypeId> {
        self.arguments
            .get(&(machine, operation, index))
            .map(|row| row.0)
    }

    pub fn invocation_contract(
        &self,
        machine: MachineId,
        operation: OperationId,
    ) -> Option<CallableContractId> {
        self.calls.get(&(machine, operation)).copied()
    }
}

/// Does this scalar read transport the declared descriptor of its exact
/// package field into the opened callable type? It establishes no equation
/// between the descriptor and a proof term.
pub fn projects_stored_callable(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    stored: ScalarType,
) -> bool {
    if !matches!(stored, ScalarType::Callable(_)) {
        return false;
    }
    let sites = &module.execution.packages.sites;
    let Some(site_index) = find_package_site_index(sites, (machine.id, operation.id)) else {
        return false;
    };
    let TerminalPackageEvent::Project {
        opening: index,
        field,
    } = sites[site_index].event
    else {
        return false;
    };
    let Ok(opened) = opening(module, machine.id, index) else {
        return false;
    };
    let type_index = StructuralTypeIndex::new(&module.types.structural_types);
    fields_indexed(&type_index, opened.record).is_ok_and(|fields| {
        fields
            .iter()
            .any(|decl| decl.id == field && decl.field_type.scalar_type() == Some(stored))
    }) && matches!(
        projection(
            module,
            &type_index,
            machine,
            operation,
            index,
            field,
            &mut CheckedPackageSites::default()
        ),
        Ok(Projected::Descriptor(_))
    )
}

/// Determine whether the descriptor at an already checked opening preserves
/// its entire callable contract under the inferred witness substitution.
pub fn opened_callable_admits(
    module: &TerminalModule,
    opened_witnesses: &[StructuralTypeId],
    abstract_contract: CallableContractId,
    actual: CallableContractId,
) -> bool {
    let type_index = StructuralTypeIndex::new(&module.types.structural_types);
    opened_callable_admits_indexed(
        module,
        &type_index,
        opened_witnesses,
        abstract_contract,
        actual,
    )
}

fn opened_callable_admits_indexed(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    opened_witnesses: &[StructuralTypeId],
    abstract_contract: CallableContractId,
    actual: CallableContractId,
) -> bool {
    let catalog = &module.execution.callables;
    let (Some(required), Some(supplied)) = (
        catalog.contract(abstract_contract),
        catalog.contract(actual),
    ) else {
        return false;
    };
    let mut public = Vec::with_capacity(opened_witnesses.len());
    let mut actual_types = Vec::with_capacity(opened_witnesses.len());
    let mut formal_names: Option<Vec<&str>> = None;
    let arguments = required
        .structural_parameters
        .iter()
        .zip(&supplied.structural_parameters)
        .map(|(from, to)| (from.structural_type, to.structural_type));
    let result = required
        .result
        .structural()
        .zip(supplied.result.structural());
    for (from, to) in arguments.chain(result) {
        let mut bind = |formal, actual| match public.iter().position(|&id| id == formal) {
            Some(index) => actual_types[index] == actual,
            None => {
                public.push(formal);
                actual_types.push(actual);
                true
            }
        };
        if opened_witnesses.contains(&from) {
            if type_index.find(to).is_none() || !bind(from, to) {
                return false;
            }
        } else if opened_witnesses
            .iter()
            .any(|&witness| fields::nominal_uses(module, type_index, from, witness))
        {
            let name = |id| {
                type_index
                    .find(id)
                    .and_then(|ty| module.identities.text(ty.identity))
            };
            let formals = match formal_names.as_deref() {
                Some(names) => names,
                None => {
                    let Some(names) = opened_witnesses
                        .iter()
                        .map(|&id| name(id))
                        .collect::<Option<Vec<_>>>()
                    else {
                        return false;
                    };
                    formal_names.insert(names).as_slice()
                }
            };
            let Some(arguments) = name(from).zip(name(to)).and_then(|(public, actual)| {
                application_identity::type_identity::package_applications::supplied(
                    public, actual, formals,
                )
            }) else {
                return false;
            };
            for (formal, actual) in arguments {
                let Some(index) = formals.iter().position(|&name| name == formal) else {
                    return false;
                };
                let Some(identity) = module.identities.index_of(actual) else {
                    return false;
                };
                let mut candidates = module
                    .types
                    .structural_types
                    .iter()
                    .filter(|ty| ty.identity == identity);
                let Some(actual) = candidates.next() else {
                    return false;
                };
                if candidates.next().is_some() || !bind(opened_witnesses[index], actual.id) {
                    return false;
                }
            }
        }
    }
    Substitution {
        type_index,
        public: &public,
        actual: &actual_types,
    }
    .callable(module, abstract_contract, actual)
}

fn scalar_type(machine: &TerminalMachine, id: ValueId) -> Option<ScalarType> {
    let mut declarations = machine
        .parameters
        .iter()
        .chain(machine.block_parameters())
        .chain(
            machine
                .operations()
                .filter_map(|operation| operation.result.scalar_ref()),
        )
        .filter(|value| value.id == id);
    let value = declarations.next()?;
    declarations.next().is_none().then_some(value.scalar_type)
}

fn argument_type(
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    argument: &StructuralArgument,
) -> Option<StructuralTypeId> {
    let root = machine.structural_place_type(argument.place)?;
    crate::runtime_structural_path_tip(type_index, root, &argument.path).map(|ty| ty.id)
}

fn fields(
    module: &TerminalModule,
    record: StructuralTypeId,
) -> Result<&[StructuralFieldDeclaration], &'static str> {
    match &module
        .structural_type(record)
        .ok_or("package has an unknown record")?
        .shape
    {
        StructuralTypeShape::Record { fields, .. } => Ok(fields),
        _ => Err("package must have an ordinary record shape"),
    }
}

fn fields_indexed<'m>(
    type_index: &StructuralTypeIndex<'m>,
    record: StructuralTypeId,
) -> Result<&'m [StructuralFieldDeclaration], &'static str> {
    match &type_index
        .find(record)
        .ok_or("package has an unknown record")?
        .shape
    {
        StructuralTypeShape::Record { fields, .. } => Ok(fields),
        _ => Err("package must have an ordinary record shape"),
    }
}

fn find_package_site_index(
    sites: &[terminal_psi::TerminalPackageSite],
    target: (MachineId, OperationId),
) -> Option<usize> {
    let first = sites.first()?;
    let first_key = (first.machine, first.operation);
    if target <= first_key {
        return (target == first_key).then_some(0);
    }
    let last_index = sites.len() - 1;
    let last = &sites[last_index];
    let last_key = (last.machine, last.operation);
    if target >= last_key {
        return (target == last_key).then_some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    sites[1..last_index]
        .binary_search_by_key(&target, |site| (site.machine, site.operation))
        .ok()
        .map(|slot| 1 + slot)
}

// Probe endpoints and 1-based / first-relative direct slots before falling
// back to binary search, since dense type IDs usually land on the first probe.
pub(super) fn contains_type_id(sorted: &[StructuralTypeId], target: StructuralTypeId) -> bool {
    let Some(&first) = sorted.first() else {
        return false;
    };
    if target <= first {
        return target == first;
    }
    let last_index = sorted.len() - 1;
    let last = sorted[last_index];
    if target >= last {
        return target == last;
    }
    if last_index <= 1 {
        return false;
    }
    if let Some(slot) = target
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted.get(slot) == Some(&target)
    {
        return true;
    }
    if let Some(offset) = target
        .get()
        .checked_sub(first.get())
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted.get(offset) == Some(&target)
    {
        return true;
    }
    sorted[1..last_index].binary_search(&target).is_ok()
}

pub(crate) fn schema(
    module: &TerminalModule,
    record: StructuralTypeId,
) -> Result<&TerminalPackageSchema, &'static str> {
    let schemas = &module.execution.packages.schemas;
    let Some(first) = schemas.first() else {
        return Err("operation names an undeclared package");
    };
    if record <= first.record {
        return (record == first.record)
            .then_some(first)
            .ok_or("operation names an undeclared package");
    }
    let last_index = schemas.len() - 1;
    let last = &schemas[last_index];
    if record >= last.record {
        return (record == last.record)
            .then_some(last)
            .ok_or("operation names an undeclared package");
    }
    if last_index <= 1 {
        return Err("operation names an undeclared package");
    }
    if let Some(slot) = record
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && let Some(candidate) = schemas.get(slot)
        && candidate.record == record
    {
        return Ok(candidate);
    }
    if let Some(offset) = record
        .get()
        .checked_sub(first.record.get())
        .and_then(|slot| usize::try_from(slot).ok())
        && let Some(candidate) = schemas.get(offset)
        && candidate.record == record
    {
        return Ok(candidate);
    }
    schemas[1..last_index]
        .binary_search_by_key(&record, |row| row.record)
        .ok()
        .map(|offset| &schemas[1 + offset])
        .ok_or("operation names an undeclared package")
}

fn opening(
    module: &TerminalModule,
    machine: MachineId,
    index: u32,
) -> Result<&TerminalPackageOpening, &'static str> {
    module
        .execution
        .packages
        .openings
        .get(index as usize)
        .filter(|row| row.machine == machine)
        .ok_or("package operation names another machine's opening")
}

pub fn check_package_sites(module: &TerminalModule) -> Result<CheckedPackageSites, &'static str> {
    let catalog = &module.execution.packages;
    if catalog.schemas.is_empty() && catalog.openings.is_empty() && catalog.sites.is_empty() {
        return Ok(CheckedPackageSites::default());
    }
    let type_index = StructuralTypeIndex::new(&module.types.structural_types);
    check_package_sites_indexed(module, &type_index)
}

pub(crate) fn check_package_sites_indexed(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
) -> Result<CheckedPackageSites, &'static str> {
    let catalog = &module.execution.packages;
    let mut checked = CheckedPackageSites::default();
    if catalog.schemas.is_empty() && catalog.openings.is_empty() && catalog.sites.is_empty() {
        return Ok(checked);
    }
    if !catalog
        .schemas
        .windows(2)
        .all(|pair| pair[0].record < pair[1].record)
        || !catalog
            .sites
            .windows(2)
            .all(|pair| (pair[0].machine, pair[0].operation) < (pair[1].machine, pair[1].operation))
    {
        return Err("package tables have duplicated or unordered rows");
    }
    let opaque = |id: &StructuralTypeId| {
        type_index.find(*id).is_some_and(|ty| {
            matches!(ty.shape, StructuralTypeShape::Opaque)
                && ty.nominal_cleanup.is_none()
                && ty.requires.is_empty()
        })
    };
    for row in &catalog.schemas {
        if row.witnesses.is_empty() || !row.witnesses.iter().all(opaque) {
            return Err("package schema requires distinct abstract referents");
        }
        fields_indexed(type_index, row.record)?;
    }
    for row in &catalog.openings {
        let machine = module
            .machine(row.machine)
            .ok_or("package opening has an unknown owner")?;
        let declaration = schema(module, row.record)?;
        if argument_type(type_index, machine, &row.subject) != Some(row.record)
            || row.witnesses.len() != declaration.witnesses.len()
            || !row.witnesses.iter().all(opaque)
        {
            return Err("package opening lacks a typed subject and fresh witness identities");
        }
    }
    let mut binders = witnesses::WitnessBinders::from_catalog(catalog)?;
    let mut projected = ProjectedOrigins::with_capacity(catalog.sites.len());
    let mut events = HashIndexMap::with_capacity(catalog.sites.len());
    for site in &catalog.sites {
        let machine = module
            .machine(site.machine)
            .ok_or("package operation has an unknown owner")?;
        let operation = machine
            .operation(site.operation)
            .ok_or("package site names an absent operation")?;
        if let TerminalPackageEvent::Project { opening, .. }
        | TerminalPackageEvent::Invoke { opening }
        | TerminalPackageEvent::Store { opening, .. } = site.event
        {
            binders.check_use(module, machine, operation, opening)?;
        }
        events.insert((machine.id, operation.id), &site.event);
        let origin = match &site.event {
            TerminalPackageEvent::Project { opening, field } => Some((
                projection(
                    module,
                    type_index,
                    machine,
                    operation,
                    *opening,
                    *field,
                    &mut checked,
                )?,
                *opening,
            )),
            TerminalPackageEvent::Invoke { opening } => {
                opening::returned_owner(module, type_index, machine, operation, *opening)
                    .map(|owner| (owner, *opening))
            }
            TerminalPackageEvent::Construct { .. } | TerminalPackageEvent::Store { .. } => None,
        };
        if let Some((value, opening)) = origin
            && projected
                .insert((machine.id, value), (opening, operation.id))
                .is_some()
        {
            return Err("two package operations claim one opened result");
        }
    }
    binders.require_copy_evidence()?;
    let abstract_types = &binders.types;
    for machine in &module.machines {
        for block in &machine.blocks {
            let mut enters = false;
            block.terminator.visit_storage_uses_with_arguments(
                |_| true,
                |operand| enters = enters || enters_package(module, type_index, machine, operand),
            );
            if enters {
                return Err("terminator transports a package field outside its opening");
            }
        }
        for operation in machine.operations() {
            let event = events.get(&(machine.id, operation.id)).copied();
            match event {
                Some(TerminalPackageEvent::Construct { witnesses }) => {
                    construction(
                        module,
                        type_index,
                        machine,
                        operation,
                        witnesses,
                        abstract_types,
                        &projected,
                        &mut checked,
                    )?;
                }
                Some(TerminalPackageEvent::Invoke { opening }) => {
                    let contract = invocation(
                        module,
                        type_index,
                        machine,
                        operation,
                        *opening,
                        &projected,
                        &mut checked,
                    )?;
                    checked.calls.insert((machine.id, operation.id), contract);
                    checked
                        .descriptors
                        .insert((machine.id, operation.id), (*opening, contract));
                }
                Some(TerminalPackageEvent::Store { opening, field }) => {
                    let ty = store::checked_store(
                        module, type_index, machine, operation, *opening, *field, &projected,
                    )?;
                    let site = (machine.id, operation.id);
                    if let StructuralFieldType::Scalar(ScalarType::Callable(contract)) = &ty {
                        checked.descriptors.insert(site, (*opening, *contract));
                    }
                    checked.stored.insert(site, ty);
                }
                Some(TerminalPackageEvent::Project { .. }) | None => {}
            }
            check_field_accesses(module, type_index, machine, operation, event, &checked)?;
            if matches!(operation.kind, OperationKind::EstablishRecord { .. })
                && !matches!(event, Some(TerminalPackageEvent::Construct { .. }))
                && operation
                    .result
                    .structural()
                    .is_some_and(|result| schema(module, result.structural_type).is_ok())
            {
                return Err("package construction lacks its witness substitution");
            }
            if let OperationKind::CallMachine { callee, .. } = operation.kind
                && !matches!(event, Some(TerminalPackageEvent::Invoke { .. }))
                && (projected.contains_key(&(machine.id, Projected::Descriptor(callee)))
                    || scalar_type(machine, callee)
                        .and_then(|ty| match ty {
                            ScalarType::Callable(contract) => {
                                module.execution.callables.contract(contract)
                            }
                            _ => None,
                        })
                        .is_some_and(|contract| {
                            contract.structural_parameters.iter().any(|formal| {
                                contains_type_id(abstract_types, formal.structural_type)
                                    || abstract_types.iter().any(|&witness| {
                                        fields::nominal_uses(
                                            module,
                                            type_index,
                                            formal.structural_type,
                                            witness,
                                        )
                                    })
                            })
                        }))
            {
                return Err("projected descriptor invocation lacks its opening");
            }
        }
    }
    Ok(checked)
}
