//! Reads source inputs for logical invocation proofs. Scalar leaves are
//! mathematical snapshots (even for fields of linear data), never executable
//! storage. Restricted domains keep their nominal premises and full predicates;
//! unreadable domain rules reject the proof before search.
use crate::read::refuse_at;

use crate::qualifications::explain_policy_refusal;
use crate::source_state::data::DataMember;
use crate::source_state::domain::{ProofFact, ProofMembershipFact};
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::signature::{SignatureContractKind, StateParameter, StateSignature};
use crate::source_state::types::{
    DomainConstraint, TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode,
};
use crate::source_state::{
    TypedTrees,
    callable_signature_shapes::{CallableAddressModel, ParameterOccurrence},
};
use arena::IdTable;
use arena::{Arena, HandleSpan};
use semantic_vocabulary::{
    ContentPlaceVersion, MachineId, Proposition, PropositionId, ScalarType, ValueId,
};
use symbols::{SymbolHandle, SymbolPath};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};

use crate::body::{
    Body, CrashCeiling, Expression, ExpressionKind, Qualification, Signature, Termination,
    ValueType,
};
use crate::read::{
    Program,
    contracts::{ClauseScope, ResultTerm},
    span,
};
use crate::{
    CallableArrivalWitness, CallableInputOrigin, MachineNames, NominalPremiseOrigin, SourceOrigin,
    Unserved,
};

fn identity(machine: MachineId, detail: &str) -> Refusal {
    Refusal {
        reason: RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Machine),
        source_span: None,
        detail: detail.to_owned(),
        obligation: None,
    }
}

// Local slice ordering only (matching `crate::source_state::references`).
fn symbol_order(left: SymbolHandle, right: SymbolHandle) -> std::cmp::Ordering {
    (left.arena_index(), left.generation()).cmp(&(right.arena_index(), right.generation()))
}

fn field_order(left: &[SymbolHandle], right: &[SymbolHandle]) -> std::cmp::Ordering {
    left.iter()
        .map(|symbol| (symbol.arena_index(), symbol.generation()))
        .cmp(
            right
                .iter()
                .map(|symbol| (symbol.arena_index(), symbol.generation())),
        )
}

// Spans in `path.members` index this proof's local member arena, not `SymbolTable`.
fn symbol_members(arena: &Arena<SymbolHandle>, path: SymbolPath) -> &[SymbolHandle] {
    arena
        .span(path.members)
        .expect("constructed witness symbol members")
}

fn path_order(
    arena: &Arena<SymbolHandle>,
    left: SymbolPath,
    right: SymbolPath,
) -> std::cmp::Ordering {
    symbol_order(left.root, right.root)
        .then_with(|| field_order(symbol_members(arena, left), symbol_members(arena, right)))
}

struct Leaf {
    path: SymbolPath,
    scalar: ScalarType,
    origin: usize,
    /// True when any reference crossed along `path` is exclusive (`@mut`), so
    /// post-state reads cannot reuse the entry snapshot.
    mutable_reference: bool,
}

struct Theory {
    subject: SymbolPath,
    symbol: SymbolHandle,
    facts: HandleSpan<ProofFact>,
    generic_instance: Option<(SymbolHandle, TypeReferenceHandle)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct NominalKey {
    formal: usize,
    fields: Vec<SymbolHandle>,
    domain: SymbolHandle,
    application: semantic_vocabulary::SemanticDomainId,
}

impl NominalKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.formal
            .cmp(&other.formal)
            .then_with(|| field_order(&self.fields, &other.fields))
            .then_with(|| symbol_order(self.domain, other.domain))
            .then_with(|| self.application.0.cmp(&other.application.0))
    }
}

struct Membership {
    nominal: bool,
    key: NominalKey,
    domain: DomainConstraint,
    subject: SymbolPath,
    mutable_reference: bool,
}

#[derive(Default)]
struct Inputs {
    leaves: Vec<Leaf>,
    lookup: Vec<usize>,
    theory: Vec<Theory>,
    memberships: Vec<Membership>,
    membership_lookup: Vec<usize>,
    origins: Vec<CallableInputOrigin>,
    /// Whether each parameter's top-level input type crosses an exclusive (`@mut`) reference.
    parameter_mutable: Vec<bool>,
}

fn merge_reference_access(
    outer: Option<language_core::ReferenceAccess>,
    inner: language_core::ReferenceAccess,
) -> Option<language_core::ReferenceAccess> {
    use language_core::ReferenceAccess;
    match (outer, inner) {
        (Some(ReferenceAccess::Mutable), _) | (_, ReferenceAccess::Mutable) => {
            Some(ReferenceAccess::Mutable)
        }
        (_, access) => Some(access),
    }
}

fn is_mutable_reference(access: Option<language_core::ReferenceAccess>) -> bool {
    access.is_some_and(language_core::ReferenceAccess::is_exclusive)
}

/// Validates arithmetic policy constraints (`exact`, `wrapping`, `saturating`,
/// `trapping`) on a constrained logical type reference, matching ordinary
/// `value_types::type_qualification`: at most one non-exact policy, allowed
/// only on fixed-width integer carriers.
fn validate_arithmetic_policies(
    typed: &TypedTrees,
    machine: MachineId,
    base_type: TypeReferenceHandle,
    constraints: HandleSpan<TypeConstraintNode>,
) -> Checked<()> {
    use numerics::arithmetic::ArithmeticDomain;
    let no_span = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
    let mut non_exact = 0usize;
    for constraint in typed.type_reference_table.constraints(constraints) {
        match constraint {
            TypeConstraintNode::ArithmeticDomain(ArithmeticDomain::Exact) => {}
            TypeConstraintNode::ArithmeticDomain(_) => non_exact += 1,
            _ => {}
        }
    }
    if non_exact == 0 {
        return Ok(());
    }
    let mut current = base_type;
    let mut expanding = Vec::new();
    let carrier_atom = loop {
        if !typed.type_reference_table.contains_type_reference(current) {
            return Err(identity(
                machine,
                "logical input has an invalid type reference handle",
            ));
        }
        match typed.type_reference_table.type_reference(current) {
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                for constraint in typed.type_reference_table.constraints(*constraints) {
                    if matches!(
                        constraint,
                        TypeConstraintNode::ArithmeticDomain(policy)
                            if *policy != ArithmeticDomain::Exact
                    ) {
                        non_exact += 1;
                    }
                }
                current = *base_type;
            }
            TypeReferenceNode::Generic { .. }
                if typed.layout_storage_arguments(current).is_some() =>
            {
                current = typed
                    .layout_storage_arguments(current)
                    .expect("layout storage arguments checked above")
                    .semantic_type;
            }
            TypeReferenceNode::Named { symbol, .. } => {
                if !typed.symbols.symbols().nodes().is_valid(*symbol) {
                    return Err(identity(
                        machine,
                        "logical input names an unresolved declaration",
                    ));
                }
                if let Some(atom) = typed.symbols.builtin_type_atom(*symbol) {
                    break Some(atom);
                }
                if let Some(alias) = typed
                    .type_aliases()
                    .iter()
                    .find(|alias| alias.symbol == *symbol && alias.type_parameters.is_empty())
                {
                    if expanding.contains(symbol) {
                        return Err(crate::reject(
                            machine,
                            no_span,
                            format!("type alias cycle through `{}`", alias.name),
                        ));
                    }
                    expanding.push(*symbol);
                    current = alias.expansion;
                } else {
                    break None;
                }
            }
            _ => break None,
        }
    };
    if non_exact > 1 {
        return Err(crate::reject(
            machine,
            no_span,
            "this type names more than one arithmetic policy: a fixed-width \
             integer carries at most one arithmetic policy",
        ));
    }
    match carrier_atom {
        Some(symbols::BuiltinTypeAtom::Integer(_)) => Ok(()),
        Some(symbols::BuiltinTypeAtom::Int | symbols::BuiltinTypeAtom::UInt) => Err(crate::reject(
            machine,
            no_span,
            "this type attaches an arithmetic policy to an unbounded integer: \
             `i` and `u` are always exact and cannot carry a policy",
        )),
        _ => Err(crate::reject(
            machine,
            no_span,
            "this type attaches an arithmetic policy to a non-integer carrier: \
             arithmetic policies apply only to fixed-width integers",
        )),
    }
}

/// Address representation context: ordinary contracts use the program address
/// type; binding projections require their supplied model.
#[derive(Clone, Copy)]
pub(in crate::read) enum MathematicalAddressContext<'a> {
    Ordinary,
    Binding(Option<&'a CallableAddressModel>),
}

impl<'a> MathematicalAddressContext<'a> {
    pub(in crate::read) fn of(scope: &ClauseScope<'a>) -> Self {
        scope
            .logical
            .map_or(Self::Ordinary, |logical| logical.address)
    }

    pub(in crate::read) fn carrier(
        self,
        machine: MachineId,
    ) -> Checked<semantic_vocabulary::ClosedIntegerType> {
        match self {
            Self::Ordinary => {
                Ok(semantic_vocabulary::ClosedIntegerType::supported_address_representation())
            }
            Self::Binding(Some(model)) if model.is_mathematical() => Ok(model.carrier),
            Self::Binding(Some(_)) => Err(identity(
                machine,
                "address without its binding's mathematical model",
            )),
            Self::Binding(None) => Err(refuse_at(
                machine,
                Unserved::Type("address without its binding's mathematical model"),
            )),
        }
    }
}

/// The ordinary value carrier a mathematical type binder stands for: either a
/// concrete scalar type at an instantiation, or an uninstantiated type
/// parameter while checking the generic definition under its own formals.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::read) enum MathematicalCarrier {
    Scalar(ScalarType),
    Record(ValueType),
    Abstract(SymbolHandle),
}

pub(in crate::read) struct MathematicalInputs {
    type_arguments: Vec<(SymbolHandle, terminal_psi::MathematicalPredicateBody)>,
    carrier_arguments: Vec<(SymbolHandle, MathematicalCarrier)>,
    abstract_values: Vec<(SymbolHandle, SymbolHandle)>,
    inputs: Inputs,
    members: Arena<SymbolHandle>,
}

impl MathematicalInputs {
    #[cfg(test)]
    pub(in crate::read) fn new(
        typed: &TypedTrees,
        machine: MachineId,
        parameters: arena::RootRows<'_, crate::source_state::mathematical::MathematicalParameter>,
        address: MathematicalAddressContext<'_>,
    ) -> Checked<Self> {
        Self::with_binders(typed, machine, &[], parameters, &[], address)
    }

    /// Builds mathematical inputs for a definition with value/type binders
    /// (`let below<Limit: u64>(value: u64)`): binders come before ordinary
    /// parameters (mathematical_bindings.md, "Generic arguments are resolved
    /// first under their own binder rules").
    pub(in crate::read) fn with_binders(
        typed: &TypedTrees,
        machine: MachineId,
        binders: &[crate::read::mathematics::DefinitionBinder],
        parameters: arena::RootRows<'_, crate::source_state::mathematical::MathematicalParameter>,
        records: &[SymbolHandle],
        address: MathematicalAddressContext<'_>,
    ) -> Checked<Self> {
        let mut inputs = Inputs::default();
        let member_arena = Arena::new();
        let mut type_arguments = Vec::new();
        let mut carrier_arguments = Vec::new();
        let mut abstract_values = Vec::new();
        let mut level_binders = Vec::new();
        let mut next_ordinal = 0usize;
        for binder in binders {
            match *binder {
                crate::read::mathematics::DefinitionBinder::Level(symbol) => {
                    level_binders.push(symbol);
                }
                crate::read::mathematics::DefinitionBinder::Value(symbol, scalar) => {
                    inputs.leaves.push(Leaf {
                        path: SymbolPath {
                            root: symbol,
                            members: HandleSpan::empty(),
                        },
                        scalar,
                        origin: next_ordinal,
                        mutable_reference: false,
                    });
                    next_ordinal += 1;
                }
                crate::read::mathematics::DefinitionBinder::Type(symbol) => {
                    let slot = u32::try_from(next_ordinal)
                        .map_err(|_| identity(machine, "mathematical formal ordinal overflow"))?;
                    type_arguments.push((
                        symbol,
                        terminal_psi::MathematicalPredicateBody::TypeParameter(slot),
                    ));
                    carrier_arguments.push((symbol, MathematicalCarrier::Abstract(symbol)));
                    next_ordinal += 1;
                }
            }
        }
        for parameter in parameters.iter() {
            let ordinal = next_ordinal;
            next_ordinal += 1;
            if !typed.symbols.symbols().nodes().is_valid(parameter.symbol)
                || !typed.mathematical_types.is_valid(parameter.ty)
            {
                return Err(identity(
                    machine,
                    "mathematical formal has no exact declaration/type",
                ));
            }
            if crate::read::mathematics::mathematical_sort_with_levels(
                typed,
                parameter.ty,
                &level_binders,
            ) == Some(symbols::FixedCoreDeclaration::Type)
            {
                let slot = u32::try_from(ordinal)
                    .map_err(|_| identity(machine, "mathematical formal ordinal overflow"))?;
                type_arguments.push((
                    parameter.symbol,
                    terminal_psi::MathematicalPredicateBody::TypeParameter(slot),
                ));
                continue;
            }
            if parameter.relevance != language_core::BindingRelevance::Relevant {
                return Err(refuse_at(
                    machine,
                    Unserved::Parameter(
                        "erased mathematical formal without its evidence interpretation",
                    ),
                ));
            }
            let crate::source_state::mathematical::MathematicalType::Ordinary(reference) =
                typed.mathematical_type(parameter.ty)
            else {
                return Err(refuse_at(
                    machine,
                    Unserved::Contract("higher-order mathematical premise input"),
                ));
            };
            if typed
                .type_reference_table
                .contains_type_reference(*reference)
                && let TypeReferenceNode::Named { symbol, .. } =
                    typed.type_reference_table.type_reference(*reference)
                && let Some((_, MathematicalCarrier::Abstract(type_binder))) = carrier_arguments
                    .iter()
                    .find(|(formal, _)| *formal == *symbol)
            {
                abstract_values.push((parameter.symbol, *type_binder));
                continue;
            }
            if records.contains(&parameter.symbol) {
                continue;
            }
            inputs.leaves.push(Leaf {
                path: SymbolPath {
                    root: parameter.symbol,
                    members: HandleSpan::empty(),
                },
                scalar: scalar_type(typed, machine, *reference, address)?,
                origin: ordinal,
                mutable_reference: false,
            });
        }
        inputs.lookup = (0..inputs.leaves.len()).collect();
        inputs.lookup.sort_unstable_by(|left, right| {
            path_order(
                &member_arena,
                inputs.leaves[*left].path,
                inputs.leaves[*right].path,
            )
        });
        if type_arguments
            .iter()
            .enumerate()
            .any(|(index, (symbol, _))| {
                type_arguments[..index]
                    .iter()
                    .any(|(other, _)| other == symbol)
                    || inputs.leaves.iter().any(|leaf| leaf.path.root == *symbol)
                    || abstract_values.iter().any(|(other, _)| other == symbol)
            })
            || abstract_values
                .iter()
                .enumerate()
                .any(|(index, (symbol, _))| {
                    abstract_values[..index]
                        .iter()
                        .any(|(other, _)| other == symbol)
                        || inputs.leaves.iter().any(|leaf| leaf.path.root == *symbol)
                })
            || inputs.lookup.windows(2).any(|pair| {
                path_order(
                    &member_arena,
                    inputs.leaves[pair[0]].path,
                    inputs.leaves[pair[1]].path,
                )
                .is_eq()
            })
        {
            return Err(identity(
                machine,
                "mathematical declaration repeats a formal identity",
            ));
        }
        Ok(Self {
            type_arguments,
            carrier_arguments,
            abstract_values,
            inputs,
            members: member_arena,
        })
    }

    pub(in crate::read) fn bind_type(
        &mut self,
        symbol: SymbolHandle,
        body: terminal_psi::MathematicalPredicateBody,
    ) {
        self.type_arguments.push((symbol, body));
    }

    pub(in crate::read) fn bind_carrier(
        &mut self,
        symbol: SymbolHandle,
        carrier: MathematicalCarrier,
    ) {
        self.carrier_arguments.push((symbol, carrier));
    }

    pub(in crate::read) fn carrier_argument(
        &self,
        symbol: SymbolHandle,
    ) -> Option<MathematicalCarrier> {
        self.carrier_arguments
            .iter()
            .find(|(formal, _)| *formal == symbol)
            .map(|(_, carrier)| *carrier)
    }

    pub(in crate::read) fn bind_abstract_value(
        &mut self,
        symbol: SymbolHandle,
        type_binder: SymbolHandle,
    ) {
        self.abstract_values.push((symbol, type_binder));
    }

    pub(in crate::read) fn type_parameter_ordinals(&self) -> Vec<u32> {
        self.type_arguments
            .iter()
            .filter_map(|(_, body)| match body {
                terminal_psi::MathematicalPredicateBody::TypeParameter(slot) => Some(*slot),
                _ => None,
            })
            .collect()
    }

    pub(in crate::read) fn empty() -> Self {
        Self {
            type_arguments: Vec::new(),
            carrier_arguments: Vec::new(),
            abstract_values: Vec::new(),
            inputs: Inputs::default(),
            members: Arena::new(),
        }
    }

    pub(in crate::read) fn scope<'a>(
        &'a self,
        machine: MachineId,
        address: MathematicalAddressContext<'a>,
        expanding: &'a [SymbolHandle],
    ) -> LogicalScope<'a> {
        LogicalScope {
            type_arguments: &self.type_arguments,
            carrier_arguments: &self.carrier_arguments,
            abstract_values: &self.abstract_values,
            inputs: &self.inputs,
            members: &self.members,
            subject: None,
            address,
            expanding,
            machine,
            observation: ContentPlaceVersion::Entry,
            atoms: &[],
        }
    }

    pub(in crate::read) fn validate_body(
        &self,
        machine: MachineId,
        body: &terminal_psi::MathematicalPredicateBody,
    ) -> Checked<Vec<terminal_psi::ValueDeclaration>> {
        let parameters = self
            .inputs
            .leaves
            .iter()
            .enumerate()
            .map(|(position, leaf)| terminal_psi::ValueDeclaration {
                id: ValueId::new(position as u64 + 1).expect("allocated formal count"),
                scalar_type: leaf.scalar,
                qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
            })
            .collect::<Vec<_>>();
        let context = semantic_vocabulary::PropositionContext::from_value_types(
            parameters
                .iter()
                .map(|parameter| (parameter.id, parameter.scalar_type)),
        )
        .map_err(|error| identity(machine, &format!("mathematical formal context: {error:?}")))?;
        match body {
            terminal_psi::MathematicalPredicateBody::Proposition(body) => {
                context.validate(body).map_err(|error| {
                    identity(
                        machine,
                        &format!("mathematical predicate formation: {error:?}"),
                    )
                })?
            }
            terminal_psi::MathematicalPredicateBody::TypeParameter(slot) => {
                if !self.type_arguments.iter().any(|(_, body)| {
                    *body == terminal_psi::MathematicalPredicateBody::TypeParameter(*slot)
                }) {
                    return Err(identity(machine, "unknown mathematical type formal"));
                }
            }
        }
        Ok(parameters)
    }
}

#[derive(Clone, Copy)]
pub(in crate::read) struct LogicalScope<'a> {
    type_arguments: &'a [(SymbolHandle, terminal_psi::MathematicalPredicateBody)],
    carrier_arguments: &'a [(SymbolHandle, MathematicalCarrier)],
    abstract_values: &'a [(SymbolHandle, SymbolHandle)],
    inputs: &'a Inputs,
    members: &'a Arena<SymbolHandle>,
    subject: Option<(SymbolHandle, &'a SymbolPath)>,
    pub(in crate::read) address: MathematicalAddressContext<'a>,
    pub(in crate::read) expanding: &'a [SymbolHandle],
    machine: MachineId,
    observation: ContentPlaceVersion,
    atoms: &'a [NominalKey],
}

// Temporary AST field-path lookup; not a retained place key.
fn source_fields(
    typed: &TypedTrees,
    expression: ExpressionHandle,
    fields: &mut Vec<SymbolHandle>,
) -> Option<SymbolHandle> {
    if !typed.expression_table.expression_is_valid(expression) {
        return None;
    }
    match typed.expression_table.expression(expression) {
        ExpressionNode::Name(name)
            if name.symbol.is_valid()
                && !name.reserved_result_of.is_valid()
                && !name.static_application.is_valid() =>
        {
            Some(name.symbol)
        }
        ExpressionNode::Member(member) if member.selection.field_symbol().is_valid() => {
            let root = source_fields(typed, member.receiver, fields)?;
            fields.push(member.selection.field_symbol());
            Some(root)
        }
        _ => None,
    }
}

impl<'a> LogicalScope<'a> {
    pub(in crate::read) fn type_argument(
        self,
        symbol: SymbolHandle,
    ) -> Option<&'a terminal_psi::MathematicalPredicateBody> {
        self.type_arguments
            .iter()
            .find(|(formal, _)| *formal == symbol)
            .map(|(_, body)| body)
    }

    pub(in crate::read) fn carrier_argument(
        self,
        symbol: SymbolHandle,
    ) -> Option<MathematicalCarrier> {
        self.carrier_arguments
            .iter()
            .find(|(formal, _)| *formal == symbol)
            .map(|(_, carrier)| *carrier)
    }

    pub(in crate::read) fn abstract_value(self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        self.abstract_values
            .iter()
            .find(|(formal, _)| *formal == symbol)
            .map(|(_, type_binder)| *type_binder)
    }

    /// Resolves a bare formal symbol (such as a forwarded `const` binder) to
    /// its logical input value ID and scalar type.
    pub(in crate::read) fn symbol_input(
        &self,
        symbol: SymbolHandle,
    ) -> Checked<Option<(ValueId, ScalarType)>> {
        let root = self.subject_root(symbol);
        let prefix = span(
            |span| self.members.span(span),
            root.members,
            self.machine,
            "logical source subject members",
        )?;
        let Ok(found) = self.inputs.lookup.binary_search_by(|position| {
            let stored = self.inputs.leaves[*position].path;
            symbol_order(stored.root, root.root).then_with(|| {
                symbol_members(self.members, stored)
                    .iter()
                    .map(|s| (s.arena_index(), s.generation()))
                    .cmp(prefix.iter().map(|s| (s.arena_index(), s.generation())))
            })
        }) else {
            return Ok(None);
        };
        let position = self.inputs.lookup[found];
        let leaf = &self.inputs.leaves[position];
        let value = ValueId::new(position as u64 + 1).expect("allocated logical leaf count");
        Ok(Some((value, leaf.scalar)))
    }

    pub(in crate::read) fn normal_return(self) -> Self {
        Self {
            observation: ContentPlaceVersion::Current,
            ..self
        }
    }

    pub(in crate::read) fn membership_clause(
        &self,
        program: &mut Program<'_>,
        scope: &ClauseScope<'_>,
        fact: &ProofMembershipFact,
    ) -> Checked<(Proposition, crate::ClauseText)> {
        self.inputs
            .membership_clause(program, self.machine, *self, scope, fact, self.atoms)
    }

    fn subject_root(&self, root: SymbolHandle) -> SymbolPath {
        self.subject.filter(|(subject, _)| *subject == root).map_or(
            SymbolPath {
                root,
                members: HandleSpan::empty(),
            },
            |(_, actual)| *actual,
        )
    }

    /// Resolves `expression` to its logical input value ID and scalar type.
    pub(in crate::read) fn input(
        &self,
        typed: &TypedTrees,
        expression: ExpressionHandle,
        explicit_old: bool,
    ) -> Checked<Option<(ValueId, ScalarType)>> {
        let Some(position) = self.source_leaf(typed, expression)? else {
            return Ok(None);
        };
        if !explicit_old
            && self.observation == ContentPlaceVersion::Current
            && self.inputs.leaves[position].mutable_reference
        {
            // Post-state reads through an exclusive borrow need separate observation formation;
            // `old(...)` and shared borrows always observe the entry snapshot.
            return Err(refuse_at(
                self.machine,
                Unserved::Contract(
                    "logical guarantee needs its normal-return reference observation",
                ),
            ));
        }
        let leaf = &self.inputs.leaves[position];
        let value = ValueId::new(position as u64 + 1).expect("allocated logical leaf count");
        Ok(Some((value, leaf.scalar)))
    }

    fn source_leaf(
        &self,
        typed: &TypedTrees,
        expression: ExpressionHandle,
    ) -> Checked<Option<usize>> {
        let mut suffix = Vec::new();
        let Some(root) = source_fields(typed, expression, &mut suffix) else {
            return Ok(None);
        };
        let root = self.subject_root(root);
        let prefix = span(
            |span| self.members.span(span),
            root.members,
            self.machine,
            "logical source subject members",
        )?;
        let Ok(found) = self.inputs.lookup.binary_search_by(|position| {
            let stored = self.inputs.leaves[*position].path;
            symbol_order(stored.root, root.root).then_with(|| {
                symbol_members(self.members, stored)
                    .iter()
                    .map(|s| (s.arena_index(), s.generation()))
                    .cmp(
                        prefix
                            .iter()
                            .chain(&suffix)
                            .map(|s| (s.arena_index(), s.generation())),
                    )
            })
        }) else {
            return Ok(None);
        };
        Ok(Some(self.inputs.lookup[found]))
    }

    pub(in crate::read) fn signature(
        self,
        program: &mut Program<'_>,
        owner: SymbolHandle,
        contracts: &[&crate::source_state::signature::SignatureContract],
    ) -> Checked<(Signature, MachineNames)> {
        let logical = self;
        let atoms = logical.atoms;
        let inputs = logical.inputs;
        let machine = logical.machine;
        // Validate all stored member spans before reading clauses.
        for path in inputs
            .leaves
            .iter()
            .map(|leaf| leaf.path)
            .chain(inputs.theory.iter().map(|theory| theory.subject))
            .chain(
                inputs
                    .memberships
                    .iter()
                    .map(|membership| membership.subject),
            )
        {
            span(
                |span| logical.members.span(span),
                path.members,
                machine,
                "logical input source members",
            )?;
        }
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner,
            result: ResultTerm::Absent("result of a Unit logical callable"),
            subject: None,
            formal_fields: true,
            logical: Some(logical),
        };
        let mut requires = Vec::new();
        for membership in inputs
            .memberships
            .iter()
            .filter(|membership| membership.nominal)
        {
            let position = atoms
                .binary_search_by(|key| key.cmp(&membership.key))
                .map_err(|_| {
                    identity(
                        machine,
                        "logical membership lost its nominal correspondence",
                    )
                })?;
            let atom = PropositionId::new(position as u64 + 1)
                .expect("bounded by allocated membership rows");
            requires.push((
                Proposition::Atom(atom),
                crate::ClauseText::from(vec![crate::Piece::Text(format!(
                    "{} in {}",
                    program.typed.symbols.name(membership.subject.root),
                    membership.domain.name.as_str()
                ))]),
            ));
        }
        for theory in &inputs.theory {
            let facts = span(
                |span| program.typed.proof_facts.span(span),
                theory.facts,
                machine,
                "logical premise theory span",
            )?;
            let mut bound_values = Vec::new();
            if let Some((data_symbol, reference)) = theory.generic_instance
                && let Some(template) = program.typed.data_definition_by_symbol(data_symbol)
                && let TypeReferenceNode::Generic { arguments, .. } =
                    program.typed.type_reference_table.type_reference(reference)
            {
                let arg_handles = program
                    .typed
                    .type_reference_table
                    .type_reference_handles(*arguments);
                for (parameter, argument) in program
                    .typed
                    .data_type_parameters(template)
                    .iter()
                    .zip(arg_handles)
                {
                    if let crate::source_state::data::TypeParameterKind::Const { type_reference }
                    | crate::source_state::data::TypeParameterKind::Value { type_reference } =
                        parameter.kind
                    {
                        let scalar =
                            scalar_type(program.typed, machine, type_reference, logical.address)?;
                        let term = program.bound_scalar_value(machine, scalar, *argument, false)?;
                        bound_values.push((parameter.symbol, term));
                    }
                }
            }
            let scope = ClauseScope {
                bound: &bound_values,
                logical: Some(LogicalScope {
                    subject: Some((theory.symbol, &theory.subject)),
                    ..logical
                }),
                ..scope
            };
            for fact in facts {
                if let Some(clause) = program.contract_clause(machine, &scope, fact, true)? {
                    requires.push(clause);
                }
            }
        }
        let exit = ClauseScope {
            logical: Some(logical.normal_return()),
            ..scope
        };
        let mut authored = Vec::new();
        let mut ensures = Vec::new();
        for contract in contracts {
            let (scope, clauses) = match contract.kind {
                SignatureContractKind::Requires => (&scope, &mut authored),
                SignatureContractKind::Ensures => (&exit, &mut ensures),
                SignatureContractKind::EnsuresForResultCase { .. } => {
                    return Err(refuse_at(
                        machine,
                        Unserved::Contract("outcome-specific logical guarantee"),
                    ));
                }
                // Operational crash checks belong to the executable closure.
                SignatureContractKind::Crashes { .. } => continue,
            };
            if contract.binding.is_some() {
                return Err(identity(
                    machine,
                    "logical contract has an unexpected result binding",
                ));
            }
            for fact in span(
                |span| program.typed.proof_facts.span(span),
                contract.facts,
                machine,
                "logical contract fact span",
            )? {
                let requirement = contract.kind == SignatureContractKind::Requires;
                if let Some(clause) = program.contract_clause(machine, scope, fact, requirement)? {
                    clauses.push(clause);
                }
            }
        }
        requires.extend(crate::canonical::associated_clauses(
            authored,
            crate::canonical::Repeated::Refuse,
            machine,
        )?);
        let (requires, requires_text) = crate::canonical::associated_clauses(
            requires,
            crate::canonical::Repeated::Merge,
            machine,
        )?
        .into_iter()
        .unzip();
        let (ensures, ensures_text) = crate::canonical::associated_clauses(
            ensures,
            crate::canonical::Repeated::Refuse,
            machine,
        )?
        .into_iter()
        .unzip();
        let names = MachineNames {
            machine: program.typed.symbols.display_path(owner, "::"),
            formals: inputs
                .leaves
                .iter()
                .map(|leaf| program.typed.symbols.display_path(leaf.path.root, "::"))
                .collect(),
            requires: requires_text,
            ensures: ensures_text,
            ..MachineNames::default()
        };
        Ok((
            Signature {
                // Pure mathematical signature; operational checks stay on the executable closure.
                operational: crate::body::OperationalCeilings::default(),
                parameters: inputs
                    .leaves
                    .iter()
                    .map(|leaf| ValueType::Scalar(leaf.scalar, Qualification::NONE))
                    .collect(),
                erased: Vec::new(),
                borrowed: Vec::new(),
                result: None,
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                termination_premises: Vec::new(),
                content_ensures: Vec::new(),
                requires,
                ensures,
                crashes: CrashCeiling::Inferred,
                termination: Termination::Silent,
                ranking: None,
                reaches: crate::Ceiling::Inferred,
                invokes: crate::Ceiling::Inferred,
            },
            names,
        ))
    }
}

pub(in crate::read) fn scalar_type(
    typed: &TypedTrees,
    machine: MachineId,
    reference: TypeReferenceHandle,
    address: MathematicalAddressContext<'_>,
) -> Checked<ScalarType> {
    scalar_type_inner(typed, machine, reference, address, &mut Vec::new())
}

fn scalar_type_inner(
    typed: &TypedTrees,
    machine: MachineId,
    reference: TypeReferenceHandle,
    address: MathematicalAddressContext<'_>,
    expanding: &mut Vec<SymbolHandle>,
) -> Checked<ScalarType> {
    if !typed
        .type_reference_table
        .contains_type_reference(reference)
    {
        return Err(identity(
            machine,
            "logical input has an invalid type reference handle",
        ));
    }
    match typed.type_reference_table.type_reference(reference) {
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let declared = typed.type_reference_table.constraints(*constraints);
            if declared.len() != constraints.len() {
                return Err(identity(
                    machine,
                    "logical constraint span is out of bounds",
                ));
            }
            for constraint in declared {
                match constraint {
                    TypeConstraintNode::ArithmeticDomain(_) => {}
                    TypeConstraintNode::Named(_) => {
                        return Err(crate::reject(
                            machine,
                            SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                            "this type constraint names no visible domain declaration",
                        ));
                    }
                    TypeConstraintNode::Domain(_) => {
                        return Err(refuse_at(
                            machine,
                            Unserved::Type("non-scalar mathematical formal"),
                        ));
                    }
                }
            }
            validate_arithmetic_policies(typed, machine, *base_type, *constraints)?;
            scalar_type_inner(typed, machine, *base_type, address, expanding)
        }
        TypeReferenceNode::Named { symbol, .. } => {
            if !typed.symbols.symbols().nodes().is_valid(*symbol) {
                return Err(identity(
                    machine,
                    "mathematical input carrier has no exact declaration",
                ));
            }
            if let Some(atom) = typed.symbols.builtin_type_atom(*symbol) {
                if atom == symbols::BuiltinTypeAtom::Address {
                    return Ok(ScalarType::Integer(address.carrier(machine)?.as_checking()));
                }
                return crate::read::types::atom_type(atom, machine);
            }
            if let Some(alias) = typed
                .type_aliases()
                .iter()
                .find(|alias| alias.symbol == *symbol && alias.type_parameters.is_empty())
            {
                if expanding.contains(symbol) {
                    return Err(crate::reject(
                        machine,
                        SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                        format!("type alias cycle through `{}`", alias.name),
                    ));
                }
                expanding.push(*symbol);
                let result = scalar_type_inner(typed, machine, alias.expansion, address, expanding);
                expanding.pop();
                return result;
            }
            let no_span = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
            Err(match typed.symbols.get(*symbol).kind {
                symbols::SymbolKind::Data
                | symbols::SymbolKind::TypeAlias
                | symbols::SymbolKind::TypeParameter => {
                    refuse_at(machine, Unserved::Type("non-builtin mathematical formal"))
                }
                symbols::SymbolKind::Trait => crate::reject(
                    machine,
                    no_span,
                    "expected a scalar type, not a boundary or trait declaration",
                ),
                _ => identity(
                    machine,
                    "mathematical input carrier has no exact declaration",
                ),
            })
        }
        TypeReferenceNode::ConstExpression(_) => Err(crate::reject(
            machine,
            SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            "const expression cannot be used as a scalar type",
        )),
        _ => Err(refuse_at(
            machine,
            Unserved::Type("non-scalar mathematical formal"),
        )),
    }
}

impl Inputs {
    fn prepare(
        typed: &TypedTrees,
        machine: MachineId,
        parameters: arena::RootRows<'_, StateParameter>,
        origins: &[usize],
        model: Option<&CallableAddressModel>,
        member_arena: &mut Arena<SymbolHandle>,
    ) -> Checked<Self> {
        if parameters.len() != origins.len() {
            return Err(identity(
                machine,
                "logical input projection arity does not match parameter count",
            ));
        }
        let mut result = Self::default();
        for (ordinal, (parameter, origin)) in parameters.iter().zip(origins).enumerate() {
            if !typed.symbols.symbols().nodes().is_valid(parameter.symbol) {
                return Err(identity(
                    machine,
                    "logical parameter without an exact declaration",
                ));
            }
            if parameter.relevance != language_core::BindingRelevance::Relevant {
                return Err(refuse_at(
                    machine,
                    Unserved::Parameter("erased logical input without supplied evidence"),
                ));
            }
            result.origins.push(CallableInputOrigin {
                occurrence: ParameterOccurrence {
                    ordinal,
                    symbol: parameter.symbol,
                },
                projected_from: *origin,
            });
            let observed = result.input_type(
                typed,
                machine,
                parameter.type_reference,
                SymbolPath {
                    root: parameter.symbol,
                    members: HandleSpan::empty(),
                },
                *origin,
                None,
                model,
                member_arena,
                &mut Vec::new(),
            )?;
            result
                .parameter_mutable
                .push(is_mutable_reference(observed));
        }
        result.membership_lookup = (0..result.memberships.len()).collect();
        result.membership_lookup.sort_unstable_by(|left, right| {
            let left = &result.memberships[*left];
            let right = &result.memberships[*right];
            path_order(member_arena, left.subject, right.subject)
                .then_with(|| symbol_order(left.domain.symbol, right.domain.symbol))
                .then_with(|| left.domain.semantic_id.0.cmp(&right.domain.semantic_id.0))
        });
        result.lookup = (0..result.leaves.len()).collect();
        result.lookup.sort_unstable_by(|left, right| {
            path_order(
                member_arena,
                result.leaves[*left].path,
                result.leaves[*right].path,
            )
        });
        if result.lookup.windows(2).any(|pair| {
            path_order(
                member_arena,
                result.leaves[pair[0]].path,
                result.leaves[pair[1]].path,
            )
            .is_eq()
        }) {
            return Err(identity(machine, "duplicate logical input occurrence"));
        }
        Ok(result)
    }

    #[allow(clippy::too_many_arguments)]
    fn input_type(
        &mut self,
        typed: &TypedTrees,
        machine: MachineId,
        reference: TypeReferenceHandle,
        subject: SymbolPath,
        origin: usize,
        observed_through: Option<language_core::ReferenceAccess>,
        model: Option<&CallableAddressModel>,
        member_arena: &mut Arena<SymbolHandle>,
        expanding: &mut Vec<SymbolHandle>,
    ) -> Checked<Option<language_core::ReferenceAccess>> {
        if !typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            return Err(identity(
                machine,
                "logical input has an invalid type reference handle",
            ));
        }
        if let TypeReferenceNode::Named { symbol, .. } =
            typed.type_reference_table.type_reference(reference)
            && !typed.symbols.symbols().nodes().is_valid(*symbol)
        {
            return Err(identity(
                machine,
                "logical input names an unresolved declaration",
            ));
        }
        let observed_through = match typed.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let declared = typed.type_reference_table.constraints(*constraints);
                if declared.len() != constraints.len() {
                    return Err(identity(
                        machine,
                        "logical constraint span is out of bounds",
                    ));
                }
                validate_arithmetic_policies(typed, machine, *base_type, *constraints)?;
                let observed_through = self.input_type(
                    typed,
                    machine,
                    *base_type,
                    subject,
                    origin,
                    observed_through,
                    model,
                    member_arena,
                    expanding,
                )?;
                for constraint in declared {
                    let domain = match constraint {
                        TypeConstraintNode::Domain(domain) => domain,
                        TypeConstraintNode::Named(_) => {
                            return Err(crate::reject(
                                machine,
                                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                                "this type constraint names no visible domain declaration",
                            ));
                        }
                        TypeConstraintNode::ArithmeticDomain(_) => continue,
                    };
                    self.add_domain_constraint(
                        typed,
                        machine,
                        domain,
                        subject,
                        origin,
                        observed_through,
                        member_arena,
                        expanding,
                        &mut Vec::new(),
                    )?;
                }
                observed_through
            }
            TypeReferenceNode::Reference {
                access: language_core::ReferenceAccess::WriteOnly,
                ..
            } => {
                return Err(crate::reject(
                    machine,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    "write-only input has no readable entry snapshot",
                ));
            }
            TypeReferenceNode::Reference {
                referee, access, ..
            } => self.input_type(
                typed,
                machine,
                *referee,
                subject,
                origin,
                merge_reference_access(observed_through, *access),
                model,
                member_arena,
                expanding,
            )?,
            TypeReferenceNode::Slice { .. } => {
                if observed_through.is_none() {
                    return Err(crate::reject(
                        machine,
                        SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                        "a slice input must be borrowed behind a reference",
                    ));
                }
                // Formation checked the exact slice type. Keep its source occurrence
                // and mutability; an opaque slice contributes no scalar premise to
                // refinement, while mutable slices still block post-state reuse.
                observed_through
            }
            TypeReferenceNode::FixedArray { .. } => observed_through,
            TypeReferenceNode::Unit => observed_through,
            TypeReferenceNode::Named { symbol, .. }
                if typed.symbols.builtin_type_atom(*symbol).is_some() =>
            {
                self.leaves.push(Leaf {
                    path: subject,
                    scalar: scalar_type(
                        typed,
                        machine,
                        reference,
                        MathematicalAddressContext::Binding(model),
                    )?,
                    origin,
                    mutable_reference: is_mutable_reference(observed_through),
                });
                observed_through
            }
            TypeReferenceNode::Named { symbol, .. } => {
                if let Some(declaration) = typed.data_definition_by_symbol(*symbol) {
                    self.expand_data_fields(
                        typed,
                        machine,
                        declaration,
                        None,
                        subject,
                        origin,
                        observed_through,
                        model,
                        member_arena,
                        expanding,
                    )?;
                    observed_through
                } else if let Some(alias) = typed
                    .type_aliases()
                    .iter()
                    .find(|alias| alias.symbol == *symbol && alias.type_parameters.is_empty())
                {
                    if expanding.contains(symbol) {
                        return Err(crate::reject(
                            machine,
                            SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                            format!("type alias cycle through `{}`", alias.name),
                        ));
                    }
                    expanding.push(*symbol);
                    let result = self.input_type(
                        typed,
                        machine,
                        alias.expansion,
                        subject,
                        origin,
                        observed_through,
                        model,
                        member_arena,
                        expanding,
                    );
                    expanding.pop();
                    result?
                } else {
                    let no_span = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
                    return Err(match typed.symbols.get(*symbol).kind {
                        symbols::SymbolKind::TypeAlias | symbols::SymbolKind::TypeParameter => {
                            refuse_at(
                                machine,
                                Unserved::Type("logical input without a data declaration"),
                            )
                        }
                        symbols::SymbolKind::Trait => crate::reject(
                            machine,
                            no_span,
                            "expected a value type, not a boundary or trait declaration",
                        ),
                        _ => identity(machine, "logical input lost its data declaration"),
                    });
                }
            }
            TypeReferenceNode::Generic { .. }
                if typed.layout_storage_arguments(reference).is_some() =>
            {
                let storage = typed
                    .layout_storage_arguments(reference)
                    .expect("layout storage arguments checked above");
                self.input_type(
                    typed,
                    machine,
                    storage.semantic_type,
                    subject,
                    origin,
                    observed_through,
                    model,
                    member_arena,
                    expanding,
                )?
            }
            TypeReferenceNode::Generic { .. }
                if typed.data_application_is_closed(reference)
                    && typed.data_application_definition(reference).is_some() =>
            {
                let declaration = typed
                    .data_application_definition(reference)
                    .expect("closed generic data application checked above");
                if let Some(template) = typed.data_definition_by_symbol(declaration.symbol)
                    && typed
                        .data_type_parameters(template)
                        .iter()
                        .any(|parameter| {
                            !matches!(
                                parameter.kind,
                                crate::source_state::data::TypeParameterKind::Type
                                    | crate::source_state::data::TypeParameterKind::Const { .. }
                                    | crate::source_state::data::TypeParameterKind::Value { .. }
                            )
                        })
                {
                    return Err(refuse_at(
                        machine,
                        Unserved::Type("recursive, open or quotient logical input"),
                    ));
                }
                self.expand_data_fields(
                    typed,
                    machine,
                    declaration,
                    Some((declaration.symbol, reference)),
                    subject,
                    origin,
                    observed_through,
                    model,
                    member_arena,
                    expanding,
                )?;
                observed_through
            }
            TypeReferenceNode::ConstExpression(_) => {
                return Err(crate::reject(
                    machine,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    "const expression cannot be used as a value type",
                ));
            }
            _ => {
                return Err(refuse_at(machine, Unserved::Type("logical input shape")));
            }
        };
        Ok(observed_through)
    }

    #[allow(clippy::too_many_arguments)]
    fn expand_data_fields(
        &mut self,
        typed: &TypedTrees,
        machine: MachineId,
        declaration: &crate::source_state::data::DataDefinition,
        generic_instance: Option<(SymbolHandle, TypeReferenceHandle)>,
        subject: SymbolPath,
        origin: usize,
        observed_through: Option<language_core::ReferenceAccess>,
        model: Option<&CallableAddressModel>,
        member_arena: &mut Arena<SymbolHandle>,
        expanding: &mut Vec<SymbolHandle>,
    ) -> Checked<()> {
        if generic_instance.is_some() && !declaration.type_parameters.is_empty() {
            return Err(identity(
                machine,
                "prepared generic logical data application retains unapplied type parameters",
            ));
        }
        if expanding.contains(&declaration.symbol)
            || declaration.quotient.is_some()
            || !declaration.type_parameters.is_empty()
            || !declaration.conformance_bounds.is_empty()
            || declaration.supply_mode != language_core::DataSupplyMode::CheckedShape
        {
            return Err(refuse_at(
                machine,
                Unserved::Type("recursive, open or quotient logical input"),
            ));
        }
        let members = typed.data_members(declaration);
        if members.len() != declaration.members.len() {
            return Err(identity(
                machine,
                "logical data member span is out of bounds",
            ));
        }
        expanding.push(declaration.symbol);
        for member in members {
            let DataMember::Field(field) = member else {
                expanding.pop();
                return Err(refuse_at(machine, Unserved::Type("logical case input")));
            };
            if field.relevance != language_core::BindingRelevance::Relevant {
                expanding.pop();
                return Err(refuse_at(machine, Unserved::Type("erased logical field")));
            }
            if !typed.symbols.symbols().nodes().is_valid(field.symbol) {
                expanding.pop();
                return Err(identity(
                    machine,
                    "logical field without an exact declaration",
                ));
            }
            let mut fields = symbol_members(member_arena, subject).to_vec();
            fields.push(field.symbol);
            let path = SymbolPath {
                root: subject.root,
                members: member_arena.insert_many(fields),
            };
            if let Err(err) = self.input_type(
                typed,
                machine,
                field.type_reference,
                path,
                origin,
                observed_through,
                model,
                member_arena,
                expanding,
            ) {
                expanding.pop();
                return Err(err);
            }
        }
        expanding.pop();
        self.theory.push(Theory {
            subject,
            symbol: declaration.predicate_subject_symbol,
            facts: declaration.requires_facts,
            generic_instance,
        });
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn add_domain_constraint(
        &mut self,
        typed: &TypedTrees,
        machine: MachineId,
        domain: &DomainConstraint,
        subject: SymbolPath,
        origin: usize,
        observed_through: Option<language_core::ReferenceAccess>,
        member_arena: &mut Arena<SymbolHandle>,
        expanding: &mut Vec<SymbolHandle>,
        expanding_domains: &mut Vec<(SymbolHandle, semantic_vocabulary::SemanticDomainId)>,
    ) -> Checked<()> {
        if domain.subject != crate::source_state::types::DomainConstraintSubject::Declared {
            return Err(refuse_at(
                machine,
                Unserved::Contract(
                    "non-declaration input qualification needs its own logical theory",
                ),
            ));
        }
        if let Some(application) = typed.domain_application(domain.symbol, domain.semantic_id)
            && !application.is_closed
        {
            return Err(refuse_at(
                machine,
                Unserved::Contract("open applied logical domain theory"),
            ));
        }
        let definition =
            match typed.domain_definition_for_instance(domain.symbol, domain.semantic_id) {
                Some(definition) => definition,
                None => {
                    if let Some(application) =
                        typed.domain_application(domain.symbol, domain.semantic_id)
                        && let Some(Err(reason)) = &application.theory
                    {
                        return Err(identity(
                            machine,
                            &format!("domain application preparation: {reason}"),
                        ));
                    }
                    return Err(identity(
                        machine,
                        "logical domain is missing its prepared declaration",
                    ));
                }
            };
        let key = (domain.symbol, domain.semantic_id);
        if expanding_domains.contains(&key) {
            return Err(crate::reject(
                machine,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                format!("domain cycle through `{}`", definition.name),
            ));
        }
        if let Some(alias) = &definition.alias {
            if !definition.type_parameters.is_empty() {
                return Err(identity(
                    machine,
                    "prepared logical domain alias retains unapplied type parameters",
                ));
            }
            if alias.constituents.is_empty() {
                return Err(crate::reject(
                    machine,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    format!(
                        "domain alias `{}` must name at least one constituent",
                        definition.name
                    ),
                ));
            }
            if !definition.index_arguments.is_empty()
                || !definition.facts.is_empty()
                || definition.access_policy.is_some()
                || definition.classification.is_some()
                || !definition.semantic_roles.is_empty()
                || definition.cleanup_selection.is_some()
                || !definition.operators.is_empty()
            {
                return Err(refuse_at(
                    machine,
                    Unserved::Contract("applied or aliased logical domain theory"),
                ));
            }
            expanding_domains.push(key);
            for constituent in &alias.constituents {
                let Some(member_def) = typed.domain_definition(constituent.domain_symbol) else {
                    expanding_domains.pop();
                    return Err(identity(
                        machine,
                        "logical domain alias constituent lost its declaration",
                    ));
                };
                let semantic_id = if constituent.semantic_domain.is_valid() {
                    constituent.semantic_domain
                } else {
                    member_def.semantic_id
                };
                let member_domain = DomainConstraint {
                    subject: crate::source_state::types::DomainConstraintSubject::Declared,
                    symbol: constituent.domain_symbol,
                    name: member_def.name.clone(),
                    semantic_id,
                    ..Default::default()
                };
                if let Err(err) = self.add_domain_constraint(
                    typed,
                    machine,
                    &member_domain,
                    subject,
                    origin,
                    observed_through,
                    member_arena,
                    expanding,
                    expanding_domains,
                ) {
                    expanding_domains.pop();
                    return Err(err);
                }
            }
            expanding_domains.pop();
            return Ok(());
        }
        if !definition.type_parameters.is_empty() {
            return Err(identity(
                machine,
                "prepared logical domain theory retains unapplied type parameters",
            ));
        }
        if !definition.index_arguments.is_empty() {
            return Err(refuse_at(
                machine,
                Unserved::Contract("applied or aliased logical domain theory"),
            ));
        }
        if definition.semantic_id == semantic_vocabulary::SemanticDomainId::NULL
            || definition.semantic_id != domain.semantic_id
        {
            return Err(identity(
                machine,
                "logical domain application differs from its exact declaration",
            ));
        }
        let nominal = match definition.issuance() {
            crate::source_state::domain::DomainIssuance::Unrestricted => false,
            crate::source_state::domain::DomainIssuance::Only(_) => true,
            crate::source_state::domain::DomainIssuance::Planned(policy) => {
                let refusal = refuse_at(
                    machine,
                    Unserved::Contract("logical premise needs its complete domain access plan"),
                );
                return Err(explain_policy_refusal(policy, refusal));
            }
        };
        // Reject unrestricted domains with extra classification,
        // role, cleanup, or operator rules that predicates alone cannot capture.
        if !nominal
            && (definition.classification.is_some()
                || !definition.semantic_roles.is_empty()
                || definition.cleanup_selection.is_some()
                || !definition.operators.is_empty())
        {
            return Err(refuse_at(
                machine,
                Unserved::Contract(
                    "logical domain membership has unavailable non-predicate theory",
                ),
            ));
        }
        if self.memberships.iter().any(|existing| {
            path_order(member_arena, existing.subject, subject).is_eq()
                && existing.domain.symbol == domain.symbol
                && existing.domain.semantic_id == domain.semantic_id
        }) {
            return Ok(());
        }
        expanding_domains.push(key);
        let inherited_result = (|| -> Checked<()> {
            self.add_domain_carrier(
                typed,
                machine,
                definition.target_type,
                subject,
                origin,
                observed_through,
                member_arena,
                expanding,
                expanding_domains,
            )?;
            let facts = span(
                |span| typed.proof_facts.span(span),
                definition.facts,
                machine,
                "logical domain requires span",
            )?;
            for fact in facts {
                let crate::source_state::domain::ProofFact::Membership(member) = fact else {
                    continue;
                };
                let mut suffix = Vec::new();
                if source_fields(typed, member.value, &mut suffix)
                    != Some(definition.subject_symbol)
                {
                    continue;
                }
                let member_subject = if suffix.is_empty() {
                    subject
                } else {
                    let mut fields = symbol_members(member_arena, subject).to_vec();
                    fields.extend(suffix);
                    SymbolPath {
                        root: subject.root,
                        members: member_arena.insert_many(fields),
                    }
                };
                let member_def =
                    typed
                        .domain_definition(member.domain_symbol)
                        .ok_or_else(|| {
                            identity(
                                machine,
                                "logical domain parent membership lost its declaration",
                            )
                        })?;
                let semantic_id = if member.semantic_domain.is_valid() {
                    member.semantic_domain
                } else if typed.domain_type_parameters(member_def).is_empty() {
                    member_def.semantic_id
                } else {
                    return Err(identity(
                        machine,
                        "logical domain parent membership lost its applied domain identity",
                    ));
                };
                let parent_domain = DomainConstraint {
                    subject: crate::source_state::types::DomainConstraintSubject::Declared,
                    symbol: member.domain_symbol,
                    name: member_def.name.clone(),
                    semantic_id,
                    ..Default::default()
                };
                self.add_domain_constraint(
                    typed,
                    machine,
                    &parent_domain,
                    member_subject,
                    origin,
                    observed_through,
                    member_arena,
                    expanding,
                    expanding_domains,
                )?;
            }
            Ok(())
        })();
        expanding_domains.pop();
        inherited_result?;
        self.memberships.push(Membership {
            nominal,
            key: NominalKey {
                formal: origin,
                fields: symbol_members(member_arena, subject).to_vec(),
                domain: definition.symbol,
                application: domain.semantic_id,
            },
            domain: domain.clone(),
            subject,
            mutable_reference: is_mutable_reference(observed_through),
        });
        self.theory.push(Theory {
            subject,
            symbol: definition.subject_symbol,
            facts: definition.facts,
            generic_instance: None,
        });
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn add_domain_carrier(
        &mut self,
        typed: &TypedTrees,
        machine: MachineId,
        carrier: TypeReferenceHandle,
        subject: SymbolPath,
        origin: usize,
        observed_through: Option<language_core::ReferenceAccess>,
        member_arena: &mut Arena<SymbolHandle>,
        expanding: &mut Vec<SymbolHandle>,
        expanding_domains: &mut Vec<(SymbolHandle, semantic_vocabulary::SemanticDomainId)>,
    ) -> Checked<()> {
        if !typed.type_reference_table.contains_type_reference(carrier) {
            return Err(identity(
                machine,
                "logical domain carrier has an invalid type reference handle",
            ));
        }
        match typed.type_reference_table.type_reference(carrier) {
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let declared = typed.type_reference_table.constraints(*constraints);
                if declared.len() != constraints.len() {
                    return Err(identity(
                        machine,
                        "logical constraint span is out of bounds",
                    ));
                }
                validate_arithmetic_policies(typed, machine, *base_type, *constraints)?;
                self.add_domain_carrier(
                    typed,
                    machine,
                    *base_type,
                    subject,
                    origin,
                    observed_through,
                    member_arena,
                    expanding,
                    expanding_domains,
                )?;
                for constraint in declared {
                    match constraint {
                        TypeConstraintNode::Domain(ancestor) => {
                            self.add_domain_constraint(
                                typed,
                                machine,
                                ancestor,
                                subject,
                                origin,
                                observed_through,
                                member_arena,
                                expanding,
                                expanding_domains,
                            )?;
                        }
                        TypeConstraintNode::Named(_) => {
                            return Err(crate::reject(
                                machine,
                                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                                "this type constraint names no visible domain declaration",
                            ));
                        }
                        TypeConstraintNode::ArithmeticDomain(_) => {}
                    }
                }
                Ok(())
            }
            TypeReferenceNode::Named { symbol, .. } => {
                if !typed.symbols.symbols().nodes().is_valid(*symbol) {
                    return Err(identity(
                        machine,
                        "logical domain carrier names an unresolved declaration",
                    ));
                }
                if typed.symbols.builtin_type_atom(*symbol).is_some()
                    || typed.data_definition_by_symbol(*symbol).is_some()
                {
                    return Ok(());
                }
                if let Some(alias) = typed
                    .type_aliases()
                    .iter()
                    .find(|alias| alias.symbol == *symbol && alias.type_parameters.is_empty())
                {
                    if expanding.contains(symbol) {
                        return Err(crate::reject(
                            machine,
                            SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                            format!("type alias cycle through `{}`", alias.name),
                        ));
                    }
                    expanding.push(*symbol);
                    let result = self.add_domain_carrier(
                        typed,
                        machine,
                        alias.expansion,
                        subject,
                        origin,
                        observed_through,
                        member_arena,
                        expanding,
                        expanding_domains,
                    );
                    expanding.pop();
                    return result;
                }
                Err(
                    if typed.symbols.get(*symbol).kind == symbols::SymbolKind::TypeAlias {
                        refuse_at(
                            machine,
                            Unserved::Contract(
                                "logical domain carrier needs its alias constraints",
                            ),
                        )
                    } else {
                        identity(machine, "logical domain carrier lost its declaration")
                    },
                )
            }
            TypeReferenceNode::Unit | TypeReferenceNode::FixedArray { .. } => Ok(()),
            TypeReferenceNode::Slice { .. } => {
                if observed_through.is_none() {
                    return Err(crate::reject(
                        machine,
                        SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                        "a slice domain carrier must be borrowed behind a reference",
                    ));
                }
                Ok(())
            }
            TypeReferenceNode::ConstExpression(_) => Err(crate::reject(
                machine,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                "const expression cannot be used as a domain carrier",
            )),
            TypeReferenceNode::Generic { .. }
                if typed.data_application_is_closed(carrier)
                    && typed.data_application_definition(carrier).is_some() =>
            {
                Ok(())
            }
            TypeReferenceNode::Generic { .. }
                if typed.layout_storage_arguments(carrier).is_some() =>
            {
                let storage = typed
                    .layout_storage_arguments(carrier)
                    .expect("layout storage arguments checked above");
                self.add_domain_carrier(
                    typed,
                    machine,
                    storage.semantic_type,
                    subject,
                    origin,
                    observed_through,
                    member_arena,
                    expanding,
                    expanding_domains,
                )
            }
            TypeReferenceNode::Reference {
                access: language_core::ReferenceAccess::WriteOnly,
                ..
            } => Err(crate::reject(
                machine,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                "write-only input has no readable entry snapshot",
            )),
            TypeReferenceNode::Reference {
                access, referee, ..
            } => {
                let merged = merge_reference_access(observed_through, *access);
                if matches!(
                    typed.type_reference_table.type_reference(*referee),
                    TypeReferenceNode::Slice { .. }
                ) {
                    Ok(())
                } else {
                    self.add_domain_carrier(
                        typed,
                        machine,
                        *referee,
                        subject,
                        origin,
                        merged,
                        member_arena,
                        expanding,
                        expanding_domains,
                    )
                }
            }
            _ => Err(refuse_at(
                machine,
                Unserved::Contract("logical domain carrier has unavailable inherited constraints"),
            )),
        }
    }

    /// Resolves `(root, fields)` to an already-expanded input path, its
    /// projected formal ordinal, and whether it crosses an exclusive borrow.
    fn resolve_subject_path(
        &self,
        members: &Arena<SymbolHandle>,
        root: SymbolHandle,
        fields: &[SymbolHandle],
    ) -> Option<(SymbolPath, usize, bool)> {
        let origin_index = self
            .origins
            .iter()
            .position(|entry| entry.occurrence.symbol == root)?;
        let formal = self.origins[origin_index].projected_from;
        let param_mutable = self
            .parameter_mutable
            .get(origin_index)
            .copied()
            .unwrap_or(false);
        if fields.is_empty() {
            let leaf_mutable = self
                .leaves
                .iter()
                .filter(|leaf| leaf.path.root == root)
                .any(|leaf| leaf.mutable_reference);
            return Some((
                SymbolPath {
                    root,
                    members: HandleSpan::empty(),
                },
                formal,
                param_mutable || leaf_mutable,
            ));
        }
        let mut path = None;
        let mut leaf_mutable = false;
        let mut any_matching_leaf = false;
        for leaf in &self.leaves {
            if leaf.path.root != root {
                continue;
            }
            let stored = symbol_members(members, leaf.path);
            if stored == fields {
                path = Some(leaf.path);
                any_matching_leaf = true;
                leaf_mutable |= leaf.mutable_reference;
            } else if stored.starts_with(fields) {
                any_matching_leaf = true;
                leaf_mutable |= leaf.mutable_reference;
            }
        }
        if path.is_none() {
            path = self
                .theory
                .iter()
                .find(|theory| {
                    theory.subject.root == root && symbol_members(members, theory.subject) == fields
                })
                .map(|theory| theory.subject)
                .or_else(|| {
                    self.memberships
                        .iter()
                        .find(|membership| {
                            membership.subject.root == root
                                && symbol_members(members, membership.subject) == fields
                        })
                        .map(|membership| membership.subject)
                });
        }
        let subject = path?;
        let mutable_reference = if any_matching_leaf {
            leaf_mutable
        } else {
            param_mutable
        };
        Some((subject, formal, mutable_reference))
    }

    /// Resolves a domain membership fact on an input path: parameter
    /// qualifications use their stored membership row, while clause-level
    /// `requires x in D` expands unrestricted predicates and matches nominal
    /// atoms against `atoms`.
    fn membership_clause(
        &self,
        program: &mut Program<'_>,
        machine: MachineId,
        logical: LogicalScope<'_>,
        scope: &ClauseScope<'_>,
        fact: &ProofMembershipFact,
        atoms: &[NominalKey],
    ) -> Checked<(Proposition, crate::ClauseText)> {
        self.membership_clause_inner(
            program,
            machine,
            logical,
            scope,
            fact,
            atoms,
            &mut Vec::new(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn membership_clause_inner(
        &self,
        program: &mut Program<'_>,
        machine: MachineId,
        logical: LogicalScope<'_>,
        scope: &ClauseScope<'_>,
        fact: &ProofMembershipFact,
        atoms: &[NominalKey],
        expanding_domains: &mut Vec<(SymbolHandle, semantic_vocabulary::SemanticDomainId)>,
    ) -> Checked<(Proposition, crate::ClauseText)> {
        let unserved = |what| refuse_at(machine, Unserved::Contract(what));
        if !program
            .typed
            .expression_table
            .expression_is_valid(fact.value)
        {
            return Err(identity(
                machine,
                "logical membership has an invalid subject expression",
            ));
        }
        let mut suffix = Vec::new();
        let root = source_fields(program.typed, fact.value, &mut suffix)
            .ok_or_else(|| unserved("logical membership without an exact input path"))?;
        let root = logical.subject_root(root);
        let prefix = span(
            |span| logical.members.span(span),
            root.members,
            machine,
            "logical membership subject members",
        )?;
        let fact_identity = if fact.semantic_domain.is_valid() {
            fact.semantic_domain
        } else {
            program
                .typed
                .domain_definition(fact.domain_symbol)
                .filter(|definition| program.typed.domain_type_parameters(definition).is_empty())
                .map(|definition| definition.semantic_id)
                .ok_or_else(|| {
                    identity(
                        machine,
                        "logical membership lost its applied domain identity",
                    )
                })?
        };
        if let Some(application) = program
            .typed
            .domain_application(fact.domain_symbol, fact_identity)
            && !application.is_closed
        {
            return Err(unserved("open applied logical domain theory"));
        }
        let definition = match program
            .typed
            .domain_definition_for_instance(fact.domain_symbol, fact_identity)
        {
            Some(definition) => definition,
            None => {
                if let Some(application) = program
                    .typed
                    .domain_application(fact.domain_symbol, fact_identity)
                    && let Some(Err(reason)) = &application.theory
                {
                    return Err(identity(
                        machine,
                        &format!("domain application preparation: {reason}"),
                    ));
                }
                return Err(identity(
                    machine,
                    "logical membership lost its source domain",
                ));
            }
        };
        let key = (fact.domain_symbol, fact_identity);
        if expanding_domains.contains(&key) {
            return Err(crate::reject(
                machine,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                format!("domain cycle through `{}`", definition.name),
            ));
        }
        if let Some(alias) = &definition.alias {
            if !definition.type_parameters.is_empty() {
                return Err(identity(
                    machine,
                    "prepared logical domain alias retains unapplied type parameters",
                ));
            }
            if alias.constituents.is_empty() {
                return Err(crate::reject(
                    machine,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    format!(
                        "domain alias `{}` must name at least one constituent",
                        definition.name
                    ),
                ));
            }
            expanding_domains.push(key);
            let mut clauses = Vec::new();
            for constituent in &alias.constituents {
                let mut member_fact = *fact;
                member_fact.domain_symbol = constituent.domain_symbol;
                member_fact.semantic_domain = constituent.semantic_domain;
                let (clause, _) = match self.membership_clause_inner(
                    program,
                    machine,
                    logical,
                    scope,
                    &member_fact,
                    atoms,
                    expanding_domains,
                ) {
                    Ok(result) => result,
                    Err(err) => {
                        expanding_domains.pop();
                        return Err(err);
                    }
                };
                clauses.push(clause);
            }
            expanding_domains.pop();
            let proposition = match clauses.len() {
                0 => Proposition::Truth,
                1 => clauses.pop().expect("one clause"),
                _ => Proposition::Conjunction(clauses),
            };
            return Ok((
                proposition,
                crate::ClauseText::from(vec![crate::Piece::Text(format!(
                    "{} in {}",
                    program.typed.symbols.name(root.root),
                    definition.name.as_str()
                ))]),
            ));
        }
        let fields: Vec<_> = prefix.iter().chain(&suffix).copied().collect();
        let (path, mutable_reference, nominal, nominal_key, domain_name) = if let Ok(position) =
            self.membership_lookup.binary_search_by(|index| {
                let membership = &self.memberships[*index];
                symbol_order(membership.subject.root, root.root)
                    .then_with(|| {
                        symbol_members(logical.members, membership.subject)
                            .iter()
                            .map(|s| (s.arena_index(), s.generation()))
                            .cmp(fields.iter().map(|s| (s.arena_index(), s.generation())))
                    })
                    .then_with(|| symbol_order(membership.domain.symbol, fact.domain_symbol))
                    .then_with(|| membership.domain.semantic_id.0.cmp(&fact_identity.0))
            }) {
            let membership = &self.memberships[self.membership_lookup[position]];
            // Indexed domain uses must match their exact semantic domain ID.
            if membership.domain.semantic_id != fact_identity {
                return Err(identity(
                    machine,
                    "logical membership differs from its exact input domain",
                ));
            }
            (
                membership.subject,
                membership.mutable_reference,
                membership.nominal,
                membership.key.clone(),
                membership.domain.name.as_str(),
            )
        } else {
            if !definition.type_parameters.is_empty() {
                return Err(identity(
                    machine,
                    "prepared logical domain theory retains unapplied type parameters",
                ));
            }
            if !definition.index_arguments.is_empty() {
                return Err(unserved("applied or aliased logical domain theory"));
            }
            if definition.semantic_id == semantic_vocabulary::SemanticDomainId::NULL
                || definition.semantic_id != fact_identity
            {
                return Err(identity(
                    machine,
                    "logical domain application differs from its exact declaration",
                ));
            }
            let nominal = match definition.issuance() {
                crate::source_state::domain::DomainIssuance::Unrestricted => false,
                crate::source_state::domain::DomainIssuance::Only(_) => true,
                crate::source_state::domain::DomainIssuance::Planned(policy) => {
                    let refusal = unserved("logical premise needs its complete domain access plan");
                    return Err(explain_policy_refusal(policy, refusal));
                }
            };
            if !nominal
                && (definition.classification.is_some()
                    || !definition.semantic_roles.is_empty()
                    || definition.cleanup_selection.is_some()
                    || !definition.operators.is_empty())
            {
                return Err(unserved(
                    "logical domain membership has unavailable non-predicate theory",
                ));
            }
            let Some((subject, formal, mutable_reference)) =
                self.resolve_subject_path(logical.members, root.root, &fields)
            else {
                return Err(unserved("logical membership without an exact input path"));
            };
            (
                subject,
                mutable_reference,
                nominal,
                NominalKey {
                    formal,
                    fields,
                    domain: definition.symbol,
                    application: fact_identity,
                },
                definition.name.as_str(),
            )
        };
        if logical.observation == ContentPlaceVersion::Current && mutable_reference {
            return Err(unserved(
                "logical guarantee needs its normal-return reference qualification",
            ));
        }
        let mut clauses = Vec::new();
        if nominal {
            let position = atoms
                .binary_search_by(|key| key.cmp(&nominal_key))
                .map_err(|_| {
                    identity(
                        machine,
                        "logical membership lost its nominal correspondence",
                    )
                })?;
            clauses.push(Proposition::Atom(
                PropositionId::new(position as u64 + 1)
                    .expect("bounded by allocated membership rows"),
            ));
        }
        expanding_domains.push(key);
        let expand_result = (|| -> Checked<()> {
            self.expand_carrier_membership_clauses(
                program,
                machine,
                logical,
                scope,
                fact,
                definition.target_type,
                atoms,
                expanding_domains,
                &mut clauses,
            )?;
            let scope = ClauseScope {
                logical: Some(LogicalScope {
                    subject: Some((definition.subject_symbol, &path)),
                    ..logical
                }),
                ..*scope
            };
            for fact in span(
                |span| program.typed.proof_facts.span(span),
                definition.facts,
                machine,
                "logical membership theory span",
            )? {
                if let Some((clause, _)) = program.contract_clause(machine, &scope, fact, true)? {
                    clauses.push(clause);
                }
            }
            Ok(())
        })();
        expanding_domains.pop();
        expand_result?;
        let proposition = match clauses.len() {
            0 => Proposition::Truth,
            1 => clauses.pop().expect("one clause"),
            _ => Proposition::Conjunction(clauses),
        };
        Ok((
            proposition,
            crate::ClauseText::from(vec![crate::Piece::Text(format!(
                "{} in {}",
                program.typed.symbols.name(path.root),
                domain_name
            ))]),
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn expand_carrier_membership_clauses(
        &self,
        program: &mut Program<'_>,
        machine: MachineId,
        logical: LogicalScope<'_>,
        scope: &ClauseScope<'_>,
        base_fact: &ProofMembershipFact,
        carrier: TypeReferenceHandle,
        atoms: &[NominalKey],
        expanding_domains: &mut Vec<(SymbolHandle, semantic_vocabulary::SemanticDomainId)>,
        clauses: &mut Vec<Proposition>,
    ) -> Checked<()> {
        if !program
            .typed
            .type_reference_table
            .contains_type_reference(carrier)
        {
            return Err(identity(
                machine,
                "logical domain carrier has an invalid type reference handle",
            ));
        }
        match program.typed.type_reference_table.type_reference(carrier) {
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let declared = program.typed.type_reference_table.constraints(*constraints);
                if declared.len() != constraints.len() {
                    return Err(identity(
                        machine,
                        "logical constraint span is out of bounds",
                    ));
                }
                validate_arithmetic_policies(program.typed, machine, *base_type, *constraints)?;
                self.expand_carrier_membership_clauses(
                    program,
                    machine,
                    logical,
                    scope,
                    base_fact,
                    *base_type,
                    atoms,
                    expanding_domains,
                    clauses,
                )?;
                for constraint in declared {
                    if let TypeConstraintNode::Domain(ancestor) = constraint {
                        let mut ancestor_fact = *base_fact;
                        ancestor_fact.domain_symbol = ancestor.symbol;
                        ancestor_fact.semantic_domain = ancestor.semantic_id;
                        let (clause, _) = self.membership_clause_inner(
                            program,
                            machine,
                            logical,
                            scope,
                            &ancestor_fact,
                            atoms,
                            expanding_domains,
                        )?;
                        clauses.push(clause);
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
}

/// Collects nominal domain keys referenced by clause-level `x in D` facts in
/// contracts and input theories so `projected_arrival` assigns each nominal
/// premise a shared atom across `required` and `supplied` signatures.
#[allow(clippy::too_many_arguments)]
fn collect_nominal_contract_keys(
    typed: &TypedTrees,
    inputs: &Inputs,
    members: &Arena<SymbolHandle>,
    contracts: &[&crate::source_state::signature::SignatureContract],
    out: &mut Vec<NominalKey>,
) {
    for contract in contracts {
        let Some(facts) = typed.proof_facts.span(contract.facts) else {
            continue;
        };
        for fact in facts {
            if let ProofFact::Membership(member) = fact {
                collect_nominal_fact_keys(typed, inputs, members, None, member, out);
            }
        }
    }
    for theory in &inputs.theory {
        let Some(facts) = typed.proof_facts.span(theory.facts) else {
            continue;
        };
        for fact in facts {
            if let ProofFact::Membership(member) = fact {
                collect_nominal_fact_keys(
                    typed,
                    inputs,
                    members,
                    Some((theory.symbol, theory.subject)),
                    member,
                    out,
                );
            }
        }
    }
}

fn collect_nominal_fact_keys(
    typed: &TypedTrees,
    inputs: &Inputs,
    members: &Arena<SymbolHandle>,
    subject: Option<(SymbolHandle, SymbolPath)>,
    fact: &ProofMembershipFact,
    out: &mut Vec<NominalKey>,
) {
    let mut suffix = Vec::new();
    let Some(root_sym) = source_fields(typed, fact.value, &mut suffix) else {
        return;
    };
    let root_path = subject.filter(|(sym, _)| *sym == root_sym).map_or(
        SymbolPath {
            root: root_sym,
            members: HandleSpan::empty(),
        },
        |(_, actual)| actual,
    );
    let Some(prefix) = members.span(root_path.members) else {
        return;
    };
    let fields: Vec<_> = prefix.iter().chain(&suffix).copied().collect();
    let Some((_, formal, _)) = inputs.resolve_subject_path(members, root_path.root, &fields) else {
        return;
    };
    let identity = if fact.semantic_domain.is_valid() {
        fact.semantic_domain
    } else if let Some(definition) = typed
        .domain_definition(fact.domain_symbol)
        .filter(|def| typed.domain_type_parameters(def).is_empty())
    {
        definition.semantic_id
    } else {
        return;
    };
    collect_nominal_domain_keys(
        typed,
        fact.domain_symbol,
        identity,
        formal,
        &fields,
        &mut Vec::new(),
        out,
    );
}

#[allow(clippy::too_many_arguments)]
fn collect_nominal_domain_keys(
    typed: &TypedTrees,
    symbol: SymbolHandle,
    identity: semantic_vocabulary::SemanticDomainId,
    formal: usize,
    fields: &[SymbolHandle],
    seen: &mut Vec<(SymbolHandle, semantic_vocabulary::SemanticDomainId)>,
    out: &mut Vec<NominalKey>,
) {
    let key = (symbol, identity);
    if seen.contains(&key) {
        return;
    }
    let Some(definition) = typed.domain_definition_for_instance(symbol, identity) else {
        return;
    };
    seen.push(key);
    if let Some(alias) = &definition.alias {
        for constituent in &alias.constituents {
            let member_id = if constituent.semantic_domain.is_valid() {
                constituent.semantic_domain
            } else if let Some(member_def) = typed.domain_definition(constituent.domain_symbol) {
                member_def.semantic_id
            } else {
                continue;
            };
            collect_nominal_domain_keys(
                typed,
                constituent.domain_symbol,
                member_id,
                formal,
                fields,
                seen,
                out,
            );
        }
        seen.pop();
        return;
    }
    if matches!(
        definition.issuance(),
        crate::source_state::domain::DomainIssuance::Only(_)
    ) {
        out.push(NominalKey {
            formal,
            fields: fields.to_vec(),
            domain: definition.symbol,
            application: identity,
        });
    }
    // Walk constrained carrier ancestors and parent membership facts.
    let mut carrier = definition.target_type;
    while typed.type_reference_table.contains_type_reference(carrier) {
        let TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } = typed.type_reference_table.type_reference(carrier)
        else {
            break;
        };
        for constraint in typed.type_reference_table.constraints(*constraints) {
            if let TypeConstraintNode::Domain(ancestor) = constraint {
                collect_nominal_domain_keys(
                    typed,
                    ancestor.symbol,
                    ancestor.semantic_id,
                    formal,
                    fields,
                    seen,
                    out,
                );
            }
        }
        carrier = *base_type;
    }
    if let Some(facts) = typed.proof_facts.span(definition.facts) {
        for fact in facts {
            let ProofFact::Membership(member) = fact else {
                continue;
            };
            let mut sub_suffix = Vec::new();
            if source_fields(typed, member.value, &mut sub_suffix)
                != Some(definition.subject_symbol)
            {
                continue;
            }
            let mut sub_fields = fields.to_vec();
            sub_fields.extend(sub_suffix);
            let member_id = if member.semantic_domain.is_valid() {
                member.semantic_domain
            } else if let Some(member_def) = typed
                .domain_definition(member.domain_symbol)
                .filter(|def| typed.domain_type_parameters(def).is_empty())
            {
                member_def.semantic_id
            } else {
                continue;
            };
            collect_nominal_domain_keys(
                typed,
                member.domain_symbol,
                member_id,
                formal,
                &sub_fields,
                seen,
                out,
            );
        }
    }
    seen.pop();
}

pub(crate) fn projected_arrival(
    typed: &TypedTrees,
    purpose: source_provenance::DependencyScope,
    required: &StateSignature,
    supplied: SymbolHandle,
    projection: &[ParameterOccurrence],
    model: Option<&CallableAddressModel>,
    source: SourceOrigin,
    captures: crate::SharedReading,
) -> Checked<CallableArrivalWitness> {
    let entry = MachineId::new(1).expect("nonzero identity");
    let callee = MachineId::new(2).expect("nonzero identity");
    let required_parameters = typed.state_signature_parameters(required);
    if required_parameters.len() != required.parameters.len() {
        return Err(identity(
            entry,
            "incomplete source logical parameter inventory",
        ));
    }
    let mut previous = None;
    for occurrence in projection {
        if required_parameters
            .get(occurrence.ordinal)
            .is_none_or(|parameter| parameter.symbol != occurrence.symbol)
            || previous.is_some_and(|previous| occurrence.ordinal <= previous)
        {
            return Err(identity(
                entry,
                "logical projection lost its exact source occurrence",
            ));
        }
        previous = Some(occurrence.ordinal);
    }
    let mut member_arena = Arena::new();
    let required_inputs = Inputs::prepare(
        typed,
        entry,
        required_parameters,
        &(0..required_parameters.len()).collect::<Vec<_>>(),
        model,
        &mut member_arena,
    )?;
    let machine = typed
        .machine(supplied)
        .ok_or_else(|| identity(entry, "logical callee without a declaration"))?;
    let state = typed
        .machine_states(machine)
        .first()
        .ok_or_else(|| identity(entry, "logical callee without an entry"))?;
    let actual_parameters = typed.state_parameters(state);
    if actual_parameters.len() != state.parameters.len()
        || typed.machine_contracts(machine).len() != machine.contracts.len()
        || typed.state_contracts(state).len() != state.contracts.len()
        || typed.state_signature_contracts(required).len() != required.contracts.len()
    {
        return Err(identity(entry, "incomplete logical callable inventory"));
    }
    let mut program = Program::with_captures(typed, false, purpose, captures);
    let required_result = program.result_type(entry, required.return_type)?;
    let actual_result = program.result_type(callee, state.return_type)?;
    if required_result != actual_result
        || (required_result.is_some()
            && typed.normalized_type_identity(required.return_type)
                != typed.normalized_type_identity(state.return_type))
    {
        return Err(identity(
            entry,
            "projected refinement needs its complete result correspondence",
        ));
    }
    // Use the caller-facing requirement contract for a conformer; the
    // executable closure checks member refinement separately.
    let interface = program.conformer_requirement(callee, machine)?;
    let (parameters, supplied_contracts, supplied_owner, callee_requirement) = match interface {
        Some((_, signature)) => {
            let parameters = typed.state_signature_parameters(signature);
            let contracts = typed.state_signature_contracts(signature);
            if parameters.len() != signature.parameters.len()
                || contracts.len() != signature.contracts.len()
            {
                return Err(identity(
                    callee,
                    "logical interface lost its source inventory",
                ));
            }
            if !signature.type_parameters.is_empty()
                || !signature.lifetime_parameters.is_empty()
                || !signature.conformance_bounds.is_empty()
                || !signature.native_callback_parameters.is_empty()
            {
                return Err(refuse_at(
                    callee,
                    Unserved::Contract("logical interface needs its complete invocation telescope"),
                ));
            }
            let interface_result = program.result_type(callee, signature.return_type)?;
            if interface_result != required_result
                || (interface_result.is_some()
                    && typed.normalized_type_identity(signature.return_type)
                        != typed.normalized_type_identity(required.return_type))
            {
                return Err(identity(
                    callee,
                    "projected interface needs its complete result correspondence",
                ));
            }
            // The closed header holds the substituted contract; its template
            // holds the authored declaration symbol.
            let declaration = typed
                .closed_requirement_application(signature.symbol)
                .map_or(signature.symbol, |closed| closed.template);
            (
                parameters,
                contracts.iter().collect::<Vec<_>>(),
                signature.symbol,
                Some(
                    crate::source_symbols::retain_declaration(&typed.symbols, declaration)
                        .map_err(|detail| identity(callee, detail))?,
                ),
            )
        }
        None => (
            actual_parameters,
            typed
                .machine_contracts(machine)
                .iter()
                .chain(typed.state_contracts(state))
                .collect(),
            state.symbol,
            None,
        ),
    };
    if parameters.iter().any(|parameter| {
        typed
            .access_view_plan_for_input_type_reference(parameter.type_reference)
            .is_some()
    }) {
        return Err(refuse_at(
            entry,
            Unserved::Parameter("logical arrival without installed access-view establishment"),
        ));
    }
    let supplied_inputs = Inputs::prepare(
        typed,
        callee,
        parameters,
        &projection
            .iter()
            .map(|occurrence| occurrence.ordinal)
            .collect::<Vec<_>>(),
        model,
        &mut member_arena,
    )?;
    let required_contracts: Vec<_> = typed.state_signature_contracts(required).iter().collect();
    let mut atoms: Vec<_> = required_inputs
        .memberships
        .iter()
        .chain(&supplied_inputs.memberships)
        .filter(|membership| membership.nominal)
        .map(|membership| membership.key.clone())
        .collect();
    collect_nominal_contract_keys(
        typed,
        &required_inputs,
        &member_arena,
        &required_contracts,
        &mut atoms,
    );
    collect_nominal_contract_keys(
        typed,
        &supplied_inputs,
        &member_arena,
        &supplied_contracts,
        &mut atoms,
    );
    atoms.sort_unstable_by(NominalKey::cmp);
    atoms.dedup();
    let mut nominal = Vec::with_capacity(atoms.len());
    for (position, key) in atoms.iter().enumerate() {
        let occurrence = required_parameters
            .get(key.formal)
            .expect("membership formal validated against required_parameters above");
        let domain = crate::source_symbols::retain_declaration(&typed.symbols, key.domain)
            .map_err(|detail| {
                identity(
                    entry,
                    &format!("logical nominal domain without source custody: {detail}"),
                )
            })?;
        nominal.push(NominalPremiseOrigin {
            atom: PropositionId::new(position as u64 + 1).expect("bounded by allocated rows"),
            occurrence: ParameterOccurrence {
                ordinal: key.formal,
                symbol: occurrence.symbol,
            },
            path: SymbolPath {
                root: occurrence.symbol,
                members: member_arena.insert_many(key.fields.iter().copied()),
            },
            domain,
        });
    }
    let (entry_signature, mut entry_names) = LogicalScope {
        type_arguments: &[],
        carrier_arguments: &[],
        abstract_values: &[],
        inputs: &required_inputs,
        members: &member_arena,
        subject: None,
        address: MathematicalAddressContext::Binding(model),
        expanding: &[],
        machine: entry,
        observation: ContentPlaceVersion::Entry,
        atoms: &atoms,
    }
    .signature(&mut program, required.symbol, &required_contracts)?;
    let (callee_signature, mut callee_names) = LogicalScope {
        type_arguments: &[],
        carrier_arguments: &[],
        abstract_values: &[],
        inputs: &supplied_inputs,
        members: &member_arena,
        subject: None,
        address: MathematicalAddressContext::Binding(model),
        expanding: &[],
        machine: callee,
        observation: ContentPlaceVersion::Entry,
        atoms: &atoms,
    }
    .signature(&mut program, supplied_owner, &supplied_contracts)?;
    entry_names.machine = required.name.as_str().to_owned();
    entry_names.state = required.name.as_str().to_owned();
    callee_names.machine = machine.name.as_str().to_owned();
    callee_names.state = state.name.as_str().to_owned();
    let mut arguments = Vec::with_capacity(supplied_inputs.leaves.len());
    for leaf in &supplied_inputs.leaves {
        let root = required_parameters[leaf.origin].symbol;
        let path = SymbolPath {
            root,
            members: leaf.path.members,
        };
        let position = required_inputs
            .lookup
            .binary_search_by(|position| {
                path_order(&member_arena, required_inputs.leaves[*position].path, path)
            })
            .map_err(|_| identity(entry, "logical argument lost its exact source leaf"))?;
        let position = required_inputs.lookup[position];
        if required_inputs.leaves[position].scalar != leaf.scalar {
            return Err(identity(entry, "logical argument carrier differs"));
        }
        arguments.push(Expression {
            call_context: None,
            kind: ExpressionKind::Slot(position),
            result: Some(ValueType::Scalar(leaf.scalar, Qualification::NONE)),
            source,
        });
    }
    let mut signatures = IdTable::default();
    signatures.push(entry_signature.clone());
    signatures.push(callee_signature.clone());
    let mut bodies = IdTable::default();
    bodies.push(crate::callable_refinement_body(
        &entry_signature,
        Expression {
            call_context: None,
            kind: ExpressionKind::Call {
                callee: callee.into(),
                // The abstract callee already carries the public requirement contract.
                required_contract: None,
                static_reach_binding: None,
                static_reach_arguments: Vec::new(),
                forwarded_binders: Vec::new(),
                proof_arguments: Vec::new(),
                arguments,
                designated: None,
            },
            result: None,
            source,
        },
    ));
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: callee_signature.parameters,
        statements: Vec::new(),
    });
    let mut elaboration =
        crate::lower_generic(entry, &bodies, &signatures, &IdTable::default(), &[callee])?;
    elaboration.names.push(entry_names);
    elaboration.names.push(callee_names);
    elaboration.machines.push(required.symbol);
    elaboration.machines.push(supplied);
    let (schema, _) = typed
        .trait_machine_signature(required.symbol)
        .ok_or_else(|| identity(entry, "logical requirement lost its exact declaring schema"))?;
    // Walk specializations back to the authored declaration for source anchoring.
    let mut declaration = supplied;
    let mut copies = Vec::new();
    while let Some(template) = typed
        .executable_application_template(declaration)
        .map_err(|detail| identity(callee, detail))?
    {
        if copies.contains(&declaration) {
            return Err(identity(callee, "cyclic callable specialization"));
        }
        copies.push(declaration);
        declaration = template;
    }
    Ok(CallableArrivalWitness {
        slot: String::new(),
        semantic_schema: crate::source_symbols::retain_declaration(&typed.symbols, schema.symbol)
            .map_err(|detail| identity(entry, detail))?,
        requirement: crate::source_symbols::retain_declaration(&typed.symbols, required.symbol)
            .map_err(|detail| identity(entry, detail))?,
        implementation: crate::source_symbols::retain_declaration(&typed.symbols, declaration)
            .map_err(|detail| identity(entry, detail))?,
        callee_requirement,
        elaboration,
        required_inputs: required_inputs.origins,
        supplied_inputs: supplied_inputs.origins,
        nominal_premises: nominal,
        address_model: model.cloned(),
        members: member_arena,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::name::Identifier;
    use crate::source_state::types::DomainConstraintSubject;
    use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
    use numerics::arithmetic::ArithmeticDomain;
    use numerics::integer_carrier::FixedInteger;
    use semantic_vocabulary::{IntegerSign, IntegerType, SemanticDomainId};
    use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported, Violation};

    #[test]
    fn logical_scalar_type_and_inputs_classify_handoff_errors_and_violations() {
        let machine = MachineId::new(1).unwrap();
        let mut builder = SymbolTableBuilder::default();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Parameter, SymbolNameRef::Static("x")),
                (SymbolKind::Domain, SymbolNameRef::Static("MissingDomain")),
            ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let param_x = handles[symbols::BUILTIN_TYPE_COUNT];
        let missing_domain = handles[symbols::BUILTIN_TYPE_COUNT + 1];
        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let u32_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
            .unwrap();
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_symbol,
            name: Identifier::generated("u32"),
        });
        let unit_ref = typed.type_reference_table.insert(TypeReferenceNode::Unit);

        let mut named_constraint_span = HandleSpan::empty();
        typed.type_reference_table.push_constraint(
            &mut named_constraint_span,
            TypeConstraintNode::Named(Identifier::generated("Unknown")),
        );
        let unknown_named_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: u32_ref,
                constraints: named_constraint_span,
            });

        let mut wrapping_span = HandleSpan::empty();
        typed.type_reference_table.push_constraint(
            &mut wrapping_span,
            TypeConstraintNode::ArithmeticDomain(ArithmeticDomain::Wrapping),
        );
        let wrapping_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: u32_ref,
                constraints: wrapping_span,
            });

        let mut missing_domain_span = HandleSpan::empty();
        let missing_domain_id = typed.semantic_domains.intern("MissingDomain");
        typed.type_reference_table.push_constraint(
            &mut missing_domain_span,
            TypeConstraintNode::Domain(DomainConstraint {
                subject: DomainConstraintSubject::Declared,
                symbol: missing_domain,
                name: Identifier::generated("MissingDomain"),
                semantic_id: missing_domain_id,
                ..Default::default()
            }),
        );
        let missing_domain_ref =
            typed
                .type_reference_table
                .insert(TypeReferenceNode::Constrained {
                    base_type: u32_ref,
                    constraints: missing_domain_span,
                });

        // scalar_type: positive twin, invalid handle (ForeignIdentity), non-scalar (Unsupported).
        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        assert_eq!(
            scalar_type(
                &typed,
                machine,
                u32_ref,
                MathematicalAddressContext::Ordinary
            ),
            Ok(u32_scalar)
        );
        assert_eq!(
            scalar_type(
                &typed,
                machine,
                TypeReferenceHandle::invalid(),
                MathematicalAddressContext::Ordinary,
            )
            .unwrap_err()
            .reason,
            ForeignIdentity
        );
        assert_eq!(
            scalar_type(
                &typed,
                machine,
                unit_ref,
                MathematicalAddressContext::Ordinary
            )
            .unwrap_err()
            .reason,
            Unsupported
        );

        let make_param = |symbol, type_reference| StateParameter {
            symbol,
            name: Identifier::generated("x"),
            type_reference,
            is_const: false,
            is_mutable: false,
            relevance: language_core::BindingRelevance::Relevant,
        };

        // Inputs::prepare: positive twin, arity mismatch (ForeignIdentity), duplicate formal (ForeignIdentity).
        let valid_params = [make_param(param_x, u32_ref)];
        let dup_params = [make_param(param_x, u32_ref), make_param(param_x, u32_ref)];
        let mut member_arena = Arena::new();
        let prepared = Inputs::prepare(
            &typed,
            machine,
            arena::RootRows::from_slice(&valid_params),
            &[0],
            None,
            &mut member_arena,
        )
        .ok()
        .unwrap();
        let scope = LogicalScope {
            type_arguments: &[],
            carrier_arguments: &[],
            abstract_values: &[],
            inputs: &prepared,
            members: &member_arena,
            subject: None,
            address: MathematicalAddressContext::Ordinary,
            expanding: &[],
            machine,
            observation: ContentPlaceVersion::Entry,
            atoms: &[],
        };
        assert_eq!(
            scope.symbol_input(param_x),
            Ok(Some((ValueId::new(1).unwrap(), u32_scalar)))
        );

        assert_eq!(
            Inputs::prepare(
                &typed,
                machine,
                arena::RootRows::from_slice(&valid_params),
                &[],
                None,
                &mut member_arena,
            )
            .err()
            .unwrap()
            .reason,
            ForeignIdentity
        );
        assert_eq!(
            Inputs::prepare(
                &typed,
                machine,
                arena::RootRows::from_slice(&dup_params),
                &[0, 1],
                None,
                &mut member_arena,
            )
            .err()
            .unwrap()
            .reason,
            ForeignIdentity
        );

        // Inputs::input_type: valid wrapping policy on fixed-width u32 succeeds, while
        // invalid handle (ForeignIdentity), unknown named constraint (Violation), and
        // missing prepared domain declaration (ForeignIdentity) fail with their exact reasons.
        let subject = SymbolPath {
            root: param_x,
            members: HandleSpan::empty(),
        };
        let mut wrap_inputs = Inputs::default();
        assert_eq!(
            wrap_inputs.input_type(
                &typed,
                machine,
                wrapping_ref,
                subject,
                0,
                None,
                None,
                &mut member_arena,
                &mut Vec::new(),
            ),
            Ok(None)
        );
        assert_eq!(wrap_inputs.leaves.len(), 1);
        assert_eq!(wrap_inputs.leaves[0].scalar, u32_scalar);
        for (reference, expected) in [
            (TypeReferenceHandle::invalid(), ForeignIdentity),
            (unknown_named_ref, Violation),
            (missing_domain_ref, ForeignIdentity),
        ] {
            let mut inputs = Inputs::default();
            let refusal = inputs
                .input_type(
                    &typed,
                    machine,
                    reference,
                    subject,
                    0,
                    None,
                    None,
                    &mut member_arena,
                    &mut Vec::new(),
                )
                .unwrap_err();
            assert_eq!(refusal.reason, expected);
        }

        // LogicalScope::signature: missing nominal atom correspondence reports ForeignIdentity.
        let mut with_nominal = Inputs::default();
        with_nominal.memberships.push(Membership {
            nominal: true,
            key: NominalKey {
                formal: 0,
                fields: Vec::new(),
                domain: missing_domain,
                application: SemanticDomainId::NULL,
            },
            domain: DomainConstraint {
                subject: DomainConstraintSubject::Declared,
                symbol: missing_domain,
                name: Identifier::generated("MissingDomain"),
                semantic_id: SemanticDomainId::NULL,
                ..Default::default()
            },
            subject,
            mutable_reference: false,
        });
        let mut program = Program::new(&typed, false);
        let missing_atom = LogicalScope {
            type_arguments: &[],
            carrier_arguments: &[],
            abstract_values: &[],
            inputs: &with_nominal,
            members: &member_arena,
            subject: None,
            address: MathematicalAddressContext::Ordinary,
            expanding: &[],
            machine,
            observation: ContentPlaceVersion::Entry,
            atoms: &[],
        }
        .signature(&mut program, root, &[])
        .err()
        .unwrap();
        assert_eq!(missing_atom.reason, ForeignIdentity);
    }

    #[test]
    fn logical_address_model_and_carrier_handoffs_classify_foreign_identity_vs_unsupported() {
        let machine = MachineId::new(1).unwrap();
        let valid_model = CallableAddressModel {
            target: "test".to_owned(),
            carrier: semantic_vocabulary::ClosedIntegerType::address(64).unwrap(),
            semantics_version: 1,
            commitment: [1; 32],
        };
        let malformed_model = CallableAddressModel {
            semantics_version: 0,
            ..valid_model.clone()
        };
        assert_eq!(
            MathematicalAddressContext::Binding(Some(&valid_model)).carrier(machine),
            Ok(valid_model.carrier)
        );
        assert_eq!(
            MathematicalAddressContext::Binding(Some(&malformed_model))
                .carrier(machine)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            MathematicalAddressContext::Binding(None)
                .carrier(machine)
                .unwrap_err()
                .reason,
            Unsupported
        );

        let mut builder = SymbolTableBuilder::default();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let mut children = builder
            .insert_children(
                root,
                [
                    (SymbolKind::Data, SymbolNameRef::Static("MissingData")),
                    (SymbolKind::TypeAlias, SymbolNameRef::Static("Alias")),
                    (SymbolKind::Machine, SymbolNameRef::Static("NotAType")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("p")),
                ],
            )
            .handles();
        let missing_data = children.next().unwrap();
        let alias_sym = children.next().unwrap();
        let machine_sym = children.next().unwrap();
        let param_p = children.next().unwrap();

        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let data_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: missing_data,
            name: Identifier::generated("MissingData"),
        });
        let alias_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: alias_sym,
            name: Identifier::generated("Alias"),
        });
        let machine_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: machine_sym,
            name: Identifier::generated("NotAType"),
        });

        // `scalar_type`: non-builtin Data stays Unsupported; non-type Machine reports ForeignIdentity.
        assert_eq!(
            scalar_type(
                &typed,
                machine,
                data_ref,
                MathematicalAddressContext::Ordinary
            )
            .unwrap_err()
            .reason,
            Unsupported
        );
        assert_eq!(
            scalar_type(
                &typed,
                machine,
                machine_ref,
                MathematicalAddressContext::Ordinary
            )
            .unwrap_err()
            .reason,
            ForeignIdentity
        );

        // `Inputs::input_type`: TypeAlias stays Unsupported; Data missing its DataDefinition reports ForeignIdentity.
        let subject = SymbolPath {
            root: param_p,
            members: HandleSpan::empty(),
        };
        let mut member_arena = Arena::new();
        for (reference, expected) in [(alias_ref, Unsupported), (data_ref, ForeignIdentity)] {
            let mut inputs = Inputs::default();
            let refusal = inputs
                .input_type(
                    &typed,
                    machine,
                    reference,
                    subject,
                    0,
                    None,
                    None,
                    &mut member_arena,
                    &mut Vec::new(),
                )
                .unwrap_err();
            assert_eq!(refusal.reason, expected);
        }

        // `Inputs::membership_clause`: invalid expression handle reports ForeignIdentity.
        let inputs = Inputs::default();
        let logical = LogicalScope {
            type_arguments: &[],
            carrier_arguments: &[],
            abstract_values: &[],
            inputs: &inputs,
            members: &member_arena,
            subject: None,
            address: MathematicalAddressContext::Ordinary,
            expanding: &[],
            machine,
            observation: ContentPlaceVersion::Entry,
            atoms: &[],
        };
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner: root,
            result: ResultTerm::Absent("unused"),
            subject: None,
            formal_fields: false,
            logical: Some(logical),
        };
        let mut program = Program::new(&typed, false);
        let bad_fact = ProofMembershipFact {
            value: ExpressionHandle::invalid(),
            ..ProofMembershipFact::default()
        };
        assert_eq!(
            logical
                .membership_clause(&mut program, &scope, &bad_fact)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // Write-only logical inputs have no readable entry snapshot and report Violation.
        let write_only_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: data_ref,
                access: language_core::ReferenceAccess::WriteOnly,
                lifetime: None,
            });
        let mut write_inputs = Inputs::default();
        assert_eq!(
            write_inputs
                .input_type(
                    &typed,
                    machine,
                    write_only_ref,
                    subject,
                    0,
                    None,
                    None,
                    &mut member_arena,
                    &mut Vec::new(),
                )
                .unwrap_err()
                .reason,
            terminal_check_tables::RefusalReason::Violation
        );
    }

    #[test]
    fn logical_arithmetic_policies_and_type_aliases_accept_valid_and_reject_invalid() {
        let machine = MachineId::new(1).unwrap();
        let mut builder = SymbolTableBuilder::default();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Parameter, SymbolNameRef::Static("x")),
                (SymbolKind::TypeAlias, SymbolNameRef::Static("Count")),
                (SymbolKind::TypeAlias, SymbolNameRef::Static("Loop")),
            ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let param_x = handles[symbols::BUILTIN_TYPE_COUNT];
        let count_alias = handles[symbols::BUILTIN_TYPE_COUNT + 1];
        let loop_alias = handles[symbols::BUILTIN_TYPE_COUNT + 2];
        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let u32_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
            .unwrap();
        let bool_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Bool)
            .unwrap();
        let uint_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::UInt)
            .unwrap();
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_symbol,
            name: Identifier::generated("u32"),
        });
        let bool_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: bool_symbol,
            name: Identifier::generated("bool"),
        });
        let uint_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: uint_symbol,
            name: Identifier::generated("u"),
        });
        let count_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: count_alias,
            name: Identifier::generated("Count"),
        });
        let loop_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: loop_alias,
            name: Identifier::generated("Loop"),
        });
        typed.push_type_alias_definition(crate::source_state::type_aliases::TypeAliasDefinition {
            symbol: count_alias,
            name: Identifier::generated("Count"),
            expansion: u32_ref,
            ..Default::default()
        });
        typed.push_type_alias_definition(crate::source_state::type_aliases::TypeAliasDefinition {
            symbol: loop_alias,
            name: Identifier::generated("Loop"),
            expansion: loop_ref,
            ..Default::default()
        });

        let constrain =
            |typed: &mut TypedTrees, base: TypeReferenceHandle, policies: &[ArithmeticDomain]| {
                let mut span = HandleSpan::empty();
                for &policy in policies {
                    typed
                        .type_reference_table
                        .push_constraint(&mut span, TypeConstraintNode::ArithmeticDomain(policy));
                }
                typed
                    .type_reference_table
                    .insert(TypeReferenceNode::Constrained {
                        base_type: base,
                        constraints: span,
                    })
            };
        let wrap_u32 = constrain(&mut typed, u32_ref, &[ArithmeticDomain::Wrapping]);
        let wrap_count = constrain(&mut typed, count_ref, &[ArithmeticDomain::Saturating]);
        let exact_u32 = constrain(&mut typed, u32_ref, &[ArithmeticDomain::Exact]);
        let dup_policy = constrain(
            &mut typed,
            u32_ref,
            &[ArithmeticDomain::Wrapping, ArithmeticDomain::Saturating],
        );
        let wrap_bool = constrain(&mut typed, bool_ref, &[ArithmeticDomain::Wrapping]);
        let wrap_uint = constrain(&mut typed, uint_ref, &[ArithmeticDomain::Trapping]);

        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        // Positive twins: valid policies and non-parameterized alias expand cleanly in scalar_type,
        // input_type, and add_domain_carrier.
        for valid in [wrap_u32, wrap_count, exact_u32, count_ref] {
            assert_eq!(
                scalar_type(&typed, machine, valid, MathematicalAddressContext::Ordinary),
                Ok(u32_scalar)
            );
            let mut inputs = Inputs::default();
            let mut members = Arena::new();
            let subject = SymbolPath {
                root: param_x,
                members: HandleSpan::empty(),
            };
            assert_eq!(
                inputs.input_type(
                    &typed,
                    machine,
                    valid,
                    subject,
                    0,
                    None,
                    None,
                    &mut members,
                    &mut Vec::new(),
                ),
                Ok(None)
            );
            assert_eq!(inputs.leaves.len(), 1);
            assert_eq!(inputs.leaves[0].scalar, u32_scalar);
            assert_eq!(
                inputs.add_domain_carrier(
                    &typed,
                    machine,
                    valid,
                    subject,
                    0,
                    None,
                    &mut members,
                    &mut Vec::new(),
                    &mut Vec::new(),
                ),
                Ok(())
            );
        }

        // Negative twins: duplicate policy, non-integer policy, unbounded-integer policy, and
        // cyclic type alias all reject with Violation (not Unsupported).
        for invalid in [dup_policy, wrap_bool, wrap_uint, loop_ref] {
            assert_eq!(
                scalar_type(
                    &typed,
                    machine,
                    invalid,
                    MathematicalAddressContext::Ordinary
                )
                .unwrap_err()
                .reason,
                Violation
            );
            let mut inputs = Inputs::default();
            let mut members = Arena::new();
            let subject = SymbolPath {
                root: param_x,
                members: HandleSpan::empty(),
            };
            assert_eq!(
                inputs
                    .input_type(
                        &typed,
                        machine,
                        invalid,
                        subject,
                        0,
                        None,
                        None,
                        &mut members,
                        &mut Vec::new(),
                    )
                    .unwrap_err()
                    .reason,
                Violation
            );
            assert_eq!(
                inputs
                    .add_domain_carrier(
                        &typed,
                        machine,
                        invalid,
                        subject,
                        0,
                        None,
                        &mut members,
                        &mut Vec::new(),
                        &mut Vec::new(),
                    )
                    .unwrap_err()
                    .reason,
                Violation
            );
        }
    }

    #[test]
    fn logical_reference_observations_unit_and_lifetime_records_follow_mutability() {
        let machine = MachineId::new(1).unwrap();
        let mut builder = SymbolTableBuilder::default();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Parameter, SymbolNameRef::Static("shared")),
                (SymbolKind::Parameter, SymbolNameRef::Static("mutable")),
                (SymbolKind::Parameter, SymbolNameRef::Static("unit_arg")),
                (SymbolKind::Parameter, SymbolNameRef::Static("view_arg")),
                (SymbolKind::Data, SymbolNameRef::Static("BorrowedSlice")),
                (SymbolKind::Field, SymbolNameRef::Static("len")),
                (SymbolKind::Field, SymbolNameRef::Static("bytes")),
            ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let p_shared = handles[symbols::BUILTIN_TYPE_COUNT];
        let p_mutable = handles[symbols::BUILTIN_TYPE_COUNT + 1];
        let p_unit = handles[symbols::BUILTIN_TYPE_COUNT + 2];
        let p_view = handles[symbols::BUILTIN_TYPE_COUNT + 3];
        let data_sym = handles[symbols::BUILTIN_TYPE_COUNT + 4];
        let field_len = handles[symbols::BUILTIN_TYPE_COUNT + 5];
        let field_bytes = handles[symbols::BUILTIN_TYPE_COUNT + 6];
        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let u32_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
            .unwrap();
        let u8_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(8)))
            .unwrap();
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_symbol,
            name: Identifier::generated("u32"),
        });
        let u8_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u8_symbol,
            name: Identifier::generated("u8"),
        });
        let shared_u32 = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: u32_ref,
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            });
        let mut_u32 = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: u32_ref,
                access: language_core::ReferenceAccess::Mutable,
                lifetime: None,
            });
        let write_u32 = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: u32_ref,
                access: language_core::ReferenceAccess::WriteOnly,
                lifetime: None,
            });
        let unit_ref = typed.type_reference_table.insert(TypeReferenceNode::Unit);
        let byte_slice = typed.type_reference_table.insert(TypeReferenceNode::Slice {
            element_type: u8_ref,
        });
        let shared_slice = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: byte_slice,
                access: language_core::ReferenceAccess::Shared,
                lifetime: Some(Identifier::generated("a")),
            });
        let data_members = typed.data_members.insert_many([
            DataMember::Field(crate::source_state::data::DataField {
                symbol: field_len,
                name: Identifier::generated("len"),
                type_reference: u32_ref,
                relevance: language_core::BindingRelevance::Relevant,
                ..Default::default()
            }),
            DataMember::Field(crate::source_state::data::DataField {
                symbol: field_bytes,
                name: Identifier::generated("bytes"),
                type_reference: shared_slice,
                relevance: language_core::BindingRelevance::Relevant,
                ..Default::default()
            }),
        ]);
        typed.push_data_definition(crate::source_state::data::DataDefinition {
            symbol: data_sym,
            name: Identifier::generated("BorrowedSlice"),
            lifetime_parameters: vec![Identifier::generated("a")],
            members: data_members,
            supply_mode: language_core::DataSupplyMode::CheckedShape,
            ..Default::default()
        });
        let view_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: data_sym,
            name: Identifier::generated("BorrowedSlice"),
        });

        let make_param = |symbol, name, type_reference| StateParameter {
            symbol,
            name: Identifier::generated(name),
            type_reference,
            is_const: false,
            is_mutable: false,
            relevance: language_core::BindingRelevance::Relevant,
        };
        let params = [
            make_param(p_shared, "shared", shared_u32),
            make_param(p_mutable, "mutable", mut_u32),
            make_param(p_unit, "unit_arg", unit_ref),
            make_param(p_view, "view_arg", view_ref),
        ];
        let mut member_arena = Arena::new();
        let prepared = match Inputs::prepare(
            &typed,
            machine,
            arena::RootRows::from_slice(&params),
            &[0, 1, 2, 3],
            None,
            &mut member_arena,
        ) {
            Ok(prepared) => prepared,
            Err(err) => panic!(
                "shared, mutable, unit, and lifetime-parameterized record inputs prepare cleanly: {err:?}"
            ),
        };
        assert_eq!(prepared.leaves.len(), 3);

        let name_expr = |typed: &mut TypedTrees, symbol| {
            typed.expression_table.insert(ExpressionNode::Name(
                crate::source_state::expression::TableNamePath {
                    symbol,
                    ..Default::default()
                },
            ))
        };
        let shared_expr = name_expr(&mut typed, p_shared);
        let mutable_expr = name_expr(&mut typed, p_mutable);

        let entry_scope = LogicalScope {
            type_arguments: &[],
            carrier_arguments: &[],
            abstract_values: &[],
            inputs: &prepared,
            members: &member_arena,
            subject: None,
            address: MathematicalAddressContext::Ordinary,
            expanding: &[],
            machine,
            observation: ContentPlaceVersion::Entry,
            atoms: &[],
        };
        let exit_scope = entry_scope.normal_return();
        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());

        // Shared borrow: readable at entry, under `old(...)`, and at normal return.
        assert_eq!(
            entry_scope.input(&typed, shared_expr, false),
            Ok(Some((ValueId::new(1).unwrap(), u32_scalar)))
        );
        assert_eq!(
            exit_scope.input(&typed, shared_expr, true),
            Ok(Some((ValueId::new(1).unwrap(), u32_scalar)))
        );
        assert_eq!(
            exit_scope.input(&typed, shared_expr, false),
            Ok(Some((ValueId::new(1).unwrap(), u32_scalar)))
        );

        // Exclusive borrow: readable at entry and under `old(...)`, but normal-return post-state
        // still refuses as Unsupported rather than equating post-state with entry.
        assert_eq!(
            entry_scope.input(&typed, mutable_expr, false),
            Ok(Some((ValueId::new(2).unwrap(), u32_scalar)))
        );
        assert_eq!(
            exit_scope.input(&typed, mutable_expr, true),
            Ok(Some((ValueId::new(2).unwrap(), u32_scalar)))
        );
        assert_eq!(
            exit_scope
                .input(&typed, mutable_expr, false)
                .unwrap_err()
                .reason,
            Unsupported
        );

        // Domain carriers accept Unit and Exclusive references, and reject WriteOnly with Violation.
        let mut carrier_inputs = Inputs::default();
        let subject = SymbolPath {
            root: p_unit,
            members: HandleSpan::empty(),
        };
        assert_eq!(
            carrier_inputs.add_domain_carrier(
                &typed,
                machine,
                unit_ref,
                subject,
                0,
                None,
                &mut member_arena,
                &mut Vec::new(),
                &mut Vec::new(),
            ),
            Ok(())
        );
        assert_eq!(
            carrier_inputs.add_domain_carrier(
                &typed,
                machine,
                mut_u32,
                subject,
                0,
                None,
                &mut member_arena,
                &mut Vec::new(),
                &mut Vec::new(),
            ),
            Ok(())
        );
        assert_eq!(
            carrier_inputs
                .add_domain_carrier(
                    &typed,
                    machine,
                    write_u32,
                    subject,
                    0,
                    None,
                    &mut member_arena,
                    &mut Vec::new(),
                    &mut Vec::new(),
                )
                .unwrap_err()
                .reason,
            Violation
        );
    }

    #[test]
    fn logical_contract_binding_and_clause_level_memberships_judge_unrestricted_and_nominal() {
        let machine = MachineId::new(1).unwrap();
        let mut builder = SymbolTableBuilder::default();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Parameter, SymbolNameRef::Static("x")),
                (SymbolKind::Parameter, SymbolNameRef::Static("m")),
                (SymbolKind::Domain, SymbolNameRef::Static("NonEmpty")),
                (SymbolKind::Parameter, SymbolNameRef::Static("self")),
                (SymbolKind::Domain, SymbolNameRef::Static("Secret")),
                (SymbolKind::Parameter, SymbolNameRef::Static("self")),
            ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let param_x = handles[symbols::BUILTIN_TYPE_COUNT];
        let param_m = handles[symbols::BUILTIN_TYPE_COUNT + 1];
        let non_empty_domain = handles[symbols::BUILTIN_TYPE_COUNT + 2];
        let non_empty_self = handles[symbols::BUILTIN_TYPE_COUNT + 3];
        let secret_domain = handles[symbols::BUILTIN_TYPE_COUNT + 4];
        let secret_self = handles[symbols::BUILTIN_TYPE_COUNT + 5];
        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let u32_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
            .unwrap();
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_symbol,
            name: Identifier::generated("u32"),
        });
        let shared_u32 = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: u32_ref,
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            });
        let mut_u32 = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: u32_ref,
                access: language_core::ReferenceAccess::Mutable,
                lifetime: None,
            });

        // Unrestricted domain `NonEmpty` (no predicate facts -> expands cleanly to Truth)
        // and nominal domain `Secret` (`Issuance::Only` -> requires a matching nominal atom).
        let non_empty_id = typed.semantic_domains.intern("NonEmpty");
        typed.push_domain_definition(crate::source_state::domain::DomainDefinition {
            symbol: non_empty_domain,
            name: Identifier::generated("NonEmpty"),
            subject_name: Identifier::generated("self"),
            subject_symbol: non_empty_self,
            target_type: u32_ref,
            semantic_id: non_empty_id,
            ..Default::default()
        });
        let secret_id = typed.semantic_domains.intern("Secret");
        let secret_schema =
            crate::source_state::reflection::construction::construct_semantic_schema_graph_for_type(
                &typed,
                u32_ref,
                crate::source_state::reflection::construction::SchemaQuery::Closed(
                    schema_reflection::SchemaQueryAuthority::OwningScope {
                        requester_identity: "test".to_owned(),
                    },
                ),
            )
            .unwrap();
        typed.push_domain_definition(crate::source_state::domain::DomainDefinition {
            symbol: secret_domain,
            name: Identifier::generated("Secret"),
            subject_name: Identifier::generated("self"),
            subject_symbol: secret_self,
            target_type: u32_ref,
            semantic_id: secret_id,
            access_policy: Some(crate::source_state::domain::DomainAccessPolicy {
                selection: Default::default(),
                source_span: Default::default(),
                plan: crate::source_state::domain::AccessPlanJudgment::Checked(
                    crate::source_state::domain::CheckedDomainAccessPlan {
                        plan_machine: root,
                        normalized: access_admission::AccessPlan {
                            schema: secret_schema,
                            issuance: Some(Vec::new()),
                            readers: Vec::new(),
                            writers: Vec::new(),
                            observations: Vec::new(),
                            reach: Default::default(),
                        },
                        issuance: crate::source_state::domain::CheckedIssuance::Only(Vec::new()),
                    },
                ),
            }),
            ..Default::default()
        });

        let make_param = |symbol, name, type_reference| StateParameter {
            symbol,
            name: Identifier::generated(name),
            type_reference,
            is_const: false,
            is_mutable: false,
            relevance: language_core::BindingRelevance::Relevant,
        };
        let params = [
            make_param(param_x, "x", shared_u32),
            make_param(param_m, "m", mut_u32),
        ];
        let mut member_arena = Arena::new();
        let prepared = Inputs::prepare(
            &typed,
            machine,
            arena::RootRows::from_slice(&params),
            &[0, 1],
            None,
            &mut member_arena,
        )
        .ok()
        .unwrap();

        let name_expr = |typed: &mut TypedTrees, symbol| {
            typed.expression_table.insert(ExpressionNode::Name(
                crate::source_state::expression::TableNamePath {
                    symbol,
                    ..Default::default()
                },
            ))
        };
        let x_expr = name_expr(&mut typed, param_x);
        let m_expr = name_expr(&mut typed, param_m);
        let x_non_empty = ProofMembershipFact {
            value: x_expr,
            domain_symbol: non_empty_domain,
            semantic_domain: non_empty_id,
            ..Default::default()
        };
        let m_non_empty = ProofMembershipFact {
            value: m_expr,
            domain_symbol: non_empty_domain,
            semantic_domain: non_empty_id,
            ..Default::default()
        };
        let x_secret = ProofMembershipFact {
            value: x_expr,
            domain_symbol: secret_domain,
            semantic_domain: secret_id,
            ..Default::default()
        };
        let mut secret_facts = HandleSpan::empty();
        typed
            .proof_facts
            .append_to_span(&mut secret_facts, ProofFact::Membership(x_secret));
        let secret_contract = crate::source_state::signature::SignatureContract {
            kind: SignatureContractKind::Requires,
            keyword_source_span: Default::default(),
            binding: None,
            facts: secret_facts,
        };
        let unexpected_binding_contract = crate::source_state::signature::SignatureContract {
            kind: SignatureContractKind::Requires,
            keyword_source_span: Default::default(),
            binding: Some(Identifier::generated("r")),
            facts: HandleSpan::empty(),
        };

        // Unexpected contract result binding reports ForeignIdentity, not Unsupported.
        let mut program = Program::new(&typed, false);
        let logical_no_atoms = LogicalScope {
            type_arguments: &[],
            carrier_arguments: &[],
            abstract_values: &[],
            inputs: &prepared,
            members: &member_arena,
            subject: None,
            address: MathematicalAddressContext::Ordinary,
            expanding: &[],
            machine,
            observation: ContentPlaceVersion::Entry,
            atoms: &[],
        };
        assert_eq!(
            logical_no_atoms
                .signature(&mut program, root, &[&unexpected_binding_contract])
                .err()
                .unwrap()
                .reason,
            ForeignIdentity
        );

        // Clause-level unrestricted membership expands cleanly on entry and on shared-borrow exit,
        // while refusing on exclusive-borrow exit.
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner: root,
            result: ResultTerm::Absent("unused"),
            subject: None,
            formal_fields: false,
            logical: Some(logical_no_atoms),
        };
        assert_eq!(
            logical_no_atoms
                .membership_clause(&mut program, &scope, &x_non_empty)
                .unwrap()
                .0,
            Proposition::Truth
        );
        let exit_logical = logical_no_atoms.normal_return();
        let exit_scope = ClauseScope {
            logical: Some(exit_logical),
            ..scope
        };
        assert_eq!(
            exit_logical
                .membership_clause(&mut program, &exit_scope, &x_non_empty)
                .unwrap()
                .0,
            Proposition::Truth
        );
        assert_eq!(
            exit_logical
                .membership_clause(&mut program, &exit_scope, &m_non_empty)
                .unwrap_err()
                .reason,
            Unsupported
        );

        // Clause-level nominal membership collects its shared atom and resolves to Atom(1);
        // omitting it from `atoms` reports ForeignIdentity.
        let mut atoms = Vec::new();
        collect_nominal_contract_keys(
            &typed,
            &prepared,
            &member_arena,
            &[&secret_contract],
            &mut atoms,
        );
        assert_eq!(atoms.len(), 1);
        let logical_with_atoms = LogicalScope {
            atoms: &atoms,
            ..logical_no_atoms
        };
        let scope_with_atoms = ClauseScope {
            logical: Some(logical_with_atoms),
            ..scope
        };
        assert_eq!(
            logical_with_atoms
                .membership_clause(&mut program, &scope_with_atoms, &x_secret)
                .unwrap()
                .0,
            Proposition::Atom(PropositionId::new(1).unwrap())
        );
        assert_eq!(
            logical_no_atoms
                .membership_clause(&mut program, &scope, &x_secret)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
    }

    #[test]
    fn logical_inputs_support_mutable_slices_and_fixed_arrays_and_reject_invalid_shapes() {
        use crate::source_state::data::{TypeParameter, TypeParameterKind};
        use crate::source_state::domain::DomainDefinition;
        use crate::source_state::name::Identifier;
        use crate::source_state::types::DomainConstraintSubject;
        use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
        use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};

        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let builtins = builtin_type_symbols();
        let base = builtins.len();
        let children = builder.insert_children(
            root,
            builtins.into_iter().chain([
                (SymbolKind::Parameter, SymbolNameRef::Static("mut_slice")),
                (SymbolKind::Parameter, SymbolNameRef::Static("fixed_arr")),
                (SymbolKind::Parameter, SymbolNameRef::Static("mut_arr")),
                (SymbolKind::Parameter, SymbolNameRef::Static("bare_slice")),
                (SymbolKind::Parameter, SymbolNameRef::Static("bad_trait")),
                (SymbolKind::Parameter, SymbolNameRef::Static("bad_const")),
                (SymbolKind::Parameter, SymbolNameRef::Static("bad_applied")),
                (SymbolKind::Trait, SymbolNameRef::Static("ServiceBoundary")),
                (SymbolKind::Domain, SymbolNameRef::Static("ArrDomain")),
                (SymbolKind::Parameter, SymbolNameRef::Static("arr_self")),
                (SymbolKind::Domain, SymbolNameRef::Static("BareSliceDomain")),
                (SymbolKind::Parameter, SymbolNameRef::Static("slice_self")),
                (SymbolKind::Domain, SymbolNameRef::Static("UnappliedDomain")),
                (
                    SymbolKind::Parameter,
                    SymbolNameRef::Static("unapplied_self"),
                ),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
            ]),
        );
        let p_mut_slice = children.handle_at(base as u32);
        let p_fixed_arr = children.handle_at(base as u32 + 1);
        let p_mut_arr = children.handle_at(base as u32 + 2);
        let p_bare_slice = children.handle_at(base as u32 + 3);
        let p_bad_trait = children.handle_at(base as u32 + 4);
        let p_bad_const = children.handle_at(base as u32 + 5);
        let p_bad_applied = children.handle_at(base as u32 + 6);
        let trait_sym = children.handle_at(base as u32 + 7);
        let arr_domain_sym = children.handle_at(base as u32 + 8);
        let arr_self_sym = children.handle_at(base as u32 + 9);
        let bare_slice_domain_sym = children.handle_at(base as u32 + 10);
        let slice_self_sym = children.handle_at(base as u32 + 11);
        let unapplied_domain_sym = children.handle_at(base as u32 + 12);
        let unapplied_self_sym = children.handle_at(base as u32 + 13);
        let type_t_sym = children.handle_at(base as u32 + 14);

        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let u8_sym = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(
                numerics::integer_carrier::FixedInteger::unsigned(8),
            ))
            .unwrap();
        let u8_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u8_sym,
            name: Identifier::generated("u8"),
        });
        let slice_u8 = typed.type_reference_table.insert(TypeReferenceNode::Slice {
            element_type: u8_ref,
        });
        let mut_slice_u8 = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: slice_u8,
                access: language_core::ReferenceAccess::Mutable,
                lifetime: None,
            });
        let len_expr = typed.expression_table.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(4),
        ));
        let fixed_arr_u8 = typed
            .type_reference_table
            .insert(TypeReferenceNode::FixedArray {
                element_type: u8_ref,
                length: crate::source_state::types::FixedArrayLength::Literal(4),
            });
        let mut_arr_u8 = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: fixed_arr_u8,
                access: language_core::ReferenceAccess::Mutable,
                lifetime: None,
            });
        let trait_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: trait_sym,
            name: Identifier::generated("ServiceBoundary"),
        });
        let const_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::ConstExpression(len_expr));

        // Domain over a fixed array carrier (`[u8; 4]`) succeeds.
        let arr_domain_id = typed.semantic_domains.intern("ArrDomain");
        typed.push_domain_definition(DomainDefinition {
            symbol: arr_domain_sym,
            name: Identifier::generated("ArrDomain"),
            subject_name: Identifier::generated("self"),
            subject_symbol: arr_self_sym,
            target_type: fixed_arr_u8,
            semantic_id: arr_domain_id,
            ..Default::default()
        });
        let arr_constraint =
            typed
                .type_reference_table
                .insert_constraints([TypeConstraintNode::Domain(DomainConstraint {
                    subject: DomainConstraintSubject::Declared,
                    symbol: arr_domain_sym,
                    name: Identifier::generated("ArrDomain"),
                    semantic_id: arr_domain_id,
                    ..Default::default()
                })]);
        let constrained_fixed_arr =
            typed
                .type_reference_table
                .insert(TypeReferenceNode::Constrained {
                    base_type: fixed_arr_u8,
                    constraints: arr_constraint,
                });

        // Domain over a bare unborrowed slice rejects as Violation.
        let bare_slice_domain_id = typed.semantic_domains.intern("BareSliceDomain");
        typed.push_domain_definition(DomainDefinition {
            symbol: bare_slice_domain_sym,
            name: Identifier::generated("BareSliceDomain"),
            subject_name: Identifier::generated("self"),
            subject_symbol: slice_self_sym,
            target_type: slice_u8,
            semantic_id: bare_slice_domain_id,
            ..Default::default()
        });
        let bare_slice_constraint =
            typed
                .type_reference_table
                .insert_constraints([TypeConstraintNode::Domain(DomainConstraint {
                    subject: DomainConstraintSubject::Declared,
                    symbol: bare_slice_domain_sym,
                    name: Identifier::generated("BareSliceDomain"),
                    semantic_id: bare_slice_domain_id,
                    ..Default::default()
                })]);
        let constrained_mut_slice_bad_carrier =
            typed
                .type_reference_table
                .insert(TypeReferenceNode::Constrained {
                    base_type: u8_ref,
                    constraints: bare_slice_constraint,
                });

        // Prepared applied domain whose theory still holds unapplied type_parameters -> ForeignIdentity.
        let unapplied_domain_id = typed.semantic_domains.intern("UnappliedDomain");
        let type_t_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: type_t_sym,
            name: Identifier::generated("T"),
        });
        let type_params = typed.data_type_parameters.insert_many([TypeParameter {
            symbol: type_t_sym,
            name: Identifier::generated("T"),
            kind: TypeParameterKind::Type,
            bounds: Default::default(),
        }]);
        let unapplied_def = DomainDefinition {
            symbol: unapplied_domain_sym,
            name: Identifier::generated("UnappliedDomain"),
            subject_name: Identifier::generated("self"),
            subject_symbol: unapplied_self_sym,
            type_parameters: type_params,
            target_type: type_t_ref,
            semantic_id: unapplied_domain_id,
            ..Default::default()
        };
        typed.push_domain_definition(unapplied_def.clone());
        let applied_id = typed
            .retain_domain_application(unapplied_domain_sym, u8_ref, &[])
            .expect("closed domain application");
        typed.applied_domain_applications.set_theory(
            0,
            Ok(DomainDefinition {
                semantic_id: applied_id,
                ..unapplied_def
            }),
        );
        let unapplied_constraint =
            typed
                .type_reference_table
                .insert_constraints([TypeConstraintNode::Domain(DomainConstraint {
                    subject: DomainConstraintSubject::Declared,
                    symbol: unapplied_domain_sym,
                    name: Identifier::generated("UnappliedDomain"),
                    semantic_id: applied_id,
                    ..Default::default()
                })]);
        let constrained_unapplied =
            typed
                .type_reference_table
                .insert(TypeReferenceNode::Constrained {
                    base_type: u8_ref,
                    constraints: unapplied_constraint,
                });

        let machine = MachineId::new(1).unwrap();
        let make_param = |symbol, name, type_reference| StateParameter {
            symbol,
            name: Identifier::generated(name),
            type_reference,
            is_const: false,
            is_mutable: false,
            relevance: language_core::BindingRelevance::Relevant,
        };

        // Positive: `@mutable [u8]`, `[u8; 4] in ArrDomain`, and `@mutable [u8; 4]` prepare cleanly.
        let valid_params = [
            make_param(p_mut_slice, "mut_slice", mut_slice_u8),
            make_param(p_fixed_arr, "fixed_arr", constrained_fixed_arr),
            make_param(p_mut_arr, "mut_arr", mut_arr_u8),
        ];
        let mut member_arena = Arena::new();
        let Ok(prepared) = Inputs::prepare(
            &typed,
            machine,
            arena::RootRows::from_slice(&valid_params),
            &[0, 1, 2],
            None,
            &mut member_arena,
        ) else {
            panic!("@mutable slice and fixed-array inputs must prepare cleanly");
        };
        assert_eq!(prepared.parameter_mutable, vec![true, false, true]);

        // Negative: bare unborrowed slice input, trait symbol, const expression, and bare slice
        // domain carrier all reject with Violation.
        for (sym, name, ty_ref) in [
            (p_bare_slice, "bare_slice", slice_u8),
            (p_bad_trait, "bad_trait", trait_ref),
            (p_bad_const, "bad_const", const_ref),
            (
                p_mut_slice,
                "bad_carrier",
                constrained_mut_slice_bad_carrier,
            ),
        ] {
            let param = [make_param(sym, name, ty_ref)];
            let mut arena = Arena::new();
            let err = Inputs::prepare(
                &typed,
                machine,
                arena::RootRows::from_slice(&param),
                &[0],
                None,
                &mut arena,
            )
            .err()
            .expect("invalid logical input shape must reject");
            assert_eq!(err.reason, Violation, "case {name} expected Violation");
        }

        // Negative: trait symbol and const expression in `scalar_type` reject with Violation.
        for ty_ref in [trait_ref, const_ref] {
            assert_eq!(
                scalar_type(
                    &typed,
                    machine,
                    ty_ref,
                    MathematicalAddressContext::Ordinary
                )
                .unwrap_err()
                .reason,
                Violation
            );
        }

        // Negative: prepared applied domain retaining unapplied type parameters reports ForeignIdentity.
        let bad_applied_param = [make_param(
            p_bad_applied,
            "bad_applied",
            constrained_unapplied,
        )];
        let mut arena = Arena::new();
        assert_eq!(
            Inputs::prepare(
                &typed,
                machine,
                arena::RootRows::from_slice(&bad_applied_param),
                &[0],
                None,
                &mut arena,
            )
            .err()
            .unwrap()
            .reason,
            ForeignIdentity
        );
    }
}
