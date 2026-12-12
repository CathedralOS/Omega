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
    ClosedIntegerType, ContentPlaceVersion, MachineId, Proposition, PropositionId, ScalarType,
    ValueId,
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
                if let Some(storage) = typed.layout_storage_arguments(current) =>
            {
                current = storage.semantic_type;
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
    Target(ClosedIntegerType),
    Binding(Option<&'a CallableAddressModel>),
}

impl<'a> MathematicalAddressContext<'a> {
    pub(in crate::read) fn of(scope: &ClauseScope<'a>) -> Self {
        scope
            .logical
            .map_or(Self::Ordinary, |logical| logical.address)
    }

    pub(in crate::read) fn carrier(self, machine: MachineId) -> Checked<ClosedIntegerType> {
        match self {
            Self::Ordinary => Ok(ClosedIntegerType::supported_address_representation()),
            Self::Target(carrier) => Ok(carrier),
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
        inputs.leaves.reserve(binders.len() + parameters.len());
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
            if !carrier_arguments.is_empty()
                && typed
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
        if inputs.lookup.len() > 1 {
            inputs.lookup.sort_unstable_by(|left, right| {
                path_order(
                    &member_arena,
                    inputs.leaves[*left].path,
                    inputs.leaves[*right].path,
                )
            });
        }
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
        let mut bound_values = Vec::new();
        for theory in &inputs.theory {
            let facts = span(
                |span| program.typed.proof_facts.span(span),
                theory.facts,
                machine,
                "logical premise theory span",
            )?;
            bound_values.clear();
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
        if !authored.is_empty() {
            requires.extend(crate::canonical::associated_clauses(
                authored,
                crate::canonical::Repeated::Refuse,
                machine,
            )?);
        }
        let (requires, requires_text) = if requires.is_empty() {
            (Vec::new(), Vec::new())
        } else {
            crate::canonical::associated_clauses(
                requires,
                crate::canonical::Repeated::Merge,
                machine,
            )?
            .into_iter()
            .unzip()
        };
        let (ensures, ensures_text) = if ensures.is_empty() {
            (Vec::new(), Vec::new())
        } else {
            crate::canonical::associated_clauses(
                ensures,
                crate::canonical::Repeated::Refuse,
                machine,
            )?
            .into_iter()
            .unzip()
        };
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
            let mut has_non_exact = false;
            for constraint in declared {
                match constraint {
                    TypeConstraintNode::ArithmeticDomain(policy) => {
                        if *policy != numerics::arithmetic::ArithmeticDomain::Exact {
                            has_non_exact = true;
                        }
                    }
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
            if has_non_exact {
                validate_arithmetic_policies(typed, machine, *base_type, *constraints)?;
            }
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

mod inputs;
#[cfg(test)]
use inputs::collect_nominal_contract_keys;
pub(crate) use inputs::projected_arrival;
#[cfg(test)]
mod tests;
