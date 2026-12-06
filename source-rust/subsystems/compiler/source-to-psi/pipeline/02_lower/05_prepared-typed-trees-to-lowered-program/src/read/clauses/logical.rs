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
    /// First reference crossed along `path`, kept so contents are not treated as owned.
    reference: Option<TypeReferenceHandle>,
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
    reference: Option<TypeReferenceHandle>,
}

#[derive(Default)]
struct Inputs {
    leaves: Vec<Leaf>,
    lookup: Vec<usize>,
    theory: Vec<Theory>,
    memberships: Vec<Membership>,
    membership_lookup: Vec<usize>,
    origins: Vec<CallableInputOrigin>,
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
                        reference: None,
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
                reference: None,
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
        if self.inputs.leaves[position].reference.is_some() {
            // Reference poststate and `old` reads require separate observation formation.
            let reason = if explicit_old {
                Some("logical old needs ordinary reference observation formation")
            } else if self.observation == ContentPlaceVersion::Current {
                Some("logical guarantee needs its normal-return reference observation")
            } else {
                None
            };
            if let Some(reason) = reason {
                return Err(refuse_at(self.machine, Unserved::Contract(reason)));
            }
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
                return Err(refuse_at(
                    machine,
                    Unserved::Contract("unsupplied logical evidence"),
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
    if !typed
        .type_reference_table
        .contains_type_reference(reference)
    {
        return Err(identity(
            machine,
            "logical input has an invalid type reference handle",
        ));
    }
    let TypeReferenceNode::Named { symbol, .. } =
        typed.type_reference_table.type_reference(reference)
    else {
        return Err(refuse_at(
            machine,
            Unserved::Type("non-scalar mathematical formal"),
        ));
    };
    if !typed.symbols.symbols().nodes().is_valid(*symbol) {
        return Err(identity(
            machine,
            "mathematical input carrier has no exact declaration",
        ));
    }
    let Some(atom) = typed.symbols.builtin_type_atom(*symbol) else {
        return Err(
            if matches!(
                typed.symbols.get(*symbol).kind,
                symbols::SymbolKind::Data
                    | symbols::SymbolKind::TypeAlias
                    | symbols::SymbolKind::TypeParameter
                    | symbols::SymbolKind::Trait
            ) {
                refuse_at(machine, Unserved::Type("non-builtin mathematical formal"))
            } else {
                identity(
                    machine,
                    "mathematical input carrier has no exact declaration",
                )
            },
        );
    };
    if atom == symbols::BuiltinTypeAtom::Address {
        return Ok(ScalarType::Integer(address.carrier(machine)?.as_checking()));
    }
    crate::read::types::atom_type(atom, machine)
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
            let _ = result.input_type(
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
        observed_through: Option<TypeReferenceHandle>,
        model: Option<&CallableAddressModel>,
        member_arena: &mut Arena<SymbolHandle>,
        expanding: &mut Vec<SymbolHandle>,
    ) -> Checked<Option<TypeReferenceHandle>> {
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
                let declared = typed.type_reference_table.constraints(*constraints);
                if declared.len() != constraints.len() {
                    return Err(identity(
                        machine,
                        "logical constraint span is out of bounds",
                    ));
                }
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
                        TypeConstraintNode::ArithmeticDomain(_) => {
                            return Err(refuse_at(
                                machine,
                                Unserved::Type("logical constraint theory"),
                            ));
                        }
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
            TypeReferenceNode::Reference { referee, .. } => self.input_type(
                typed,
                machine,
                *referee,
                subject,
                origin,
                observed_through.or(Some(reference)),
                model,
                member_arena,
                expanding,
            )?,
            TypeReferenceNode::Slice { .. }
                if observed_through.is_some_and(|borrow| {
                    matches!(
                        typed.type_reference_table.type_reference(borrow),
                        TypeReferenceNode::Reference {
                            access: language_core::ReferenceAccess::Shared,
                            ..
                        }
                    )
                }) =>
            {
                // Formation checked the exact slice type. Keep its source occurrence;
                // an opaque shared slice contributes no scalar premise to refinement.
                observed_through
            }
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
                    reference: observed_through,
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
                        return Err(refuse_at(
                            machine,
                            Unserved::Type("recursive, open or quotient logical input"),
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
                    return Err(
                        if matches!(
                            typed.symbols.get(*symbol).kind,
                            symbols::SymbolKind::TypeAlias
                                | symbols::SymbolKind::TypeParameter
                                | symbols::SymbolKind::Trait
                        ) {
                            refuse_at(
                                machine,
                                Unserved::Type("logical input without a data declaration"),
                            )
                        } else {
                            identity(machine, "logical input lost its data declaration")
                        },
                    );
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
        observed_through: Option<TypeReferenceHandle>,
        model: Option<&CallableAddressModel>,
        member_arena: &mut Arena<SymbolHandle>,
        expanding: &mut Vec<SymbolHandle>,
    ) -> Checked<()> {
        if expanding.contains(&declaration.symbol)
            || declaration.quotient.is_some()
            || !declaration.type_parameters.is_empty()
            || !declaration.lifetime_parameters.is_empty()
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
        observed_through: Option<TypeReferenceHandle>,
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
            if !definition.type_parameters.is_empty()
                || !definition.index_arguments.is_empty()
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
        if !definition.type_parameters.is_empty() || !definition.index_arguments.is_empty() {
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
            reference: observed_through,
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
        observed_through: Option<TypeReferenceHandle>,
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
                let declared = typed.type_reference_table.constraints(*constraints);
                if declared.len() != constraints.len() {
                    return Err(identity(
                        machine,
                        "logical constraint span is out of bounds",
                    ));
                }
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
                        TypeConstraintNode::ArithmeticDomain(_) => {
                            return Err(refuse_at(
                                machine,
                                Unserved::Type("logical constraint theory"),
                            ));
                        }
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
                        return Err(refuse_at(
                            machine,
                            Unserved::Contract(
                                "logical domain carrier needs its alias constraints",
                            ),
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
                access: language_core::ReferenceAccess::Shared,
                referee,
                ..
            } => {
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
                        observed_through,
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

    /// Resolves a parameter-qualification membership fact back to the matching
    /// input domain instead of treating it as an independent premise.
    fn membership_clause(
        &self,
        program: &mut Program<'_>,
        machine: MachineId,
        logical: LogicalScope<'_>,
        scope: &ClauseScope<'_>,
        fact: &ProofMembershipFact,
        atoms: &[NominalKey],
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
        if let Some(definition) = program
            .typed
            .domain_definition_for_instance(fact.domain_symbol, fact_identity)
            && let Some(alias) = &definition.alias
        {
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
            let mut clauses = Vec::new();
            for constituent in &alias.constituents {
                let mut member_fact = *fact;
                member_fact.domain_symbol = constituent.domain_symbol;
                member_fact.semantic_domain = constituent.semantic_domain;
                let (clause, _) =
                    self.membership_clause(program, machine, logical, scope, &member_fact, atoms)?;
                clauses.push(clause);
            }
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
        let position = self
            .membership_lookup
            .binary_search_by(|index| {
                let membership = &self.memberships[*index];
                symbol_order(membership.subject.root, root.root)
                    .then_with(|| {
                        symbol_members(logical.members, membership.subject)
                            .iter()
                            .map(|s| (s.arena_index(), s.generation()))
                            .cmp(
                                prefix
                                    .iter()
                                    .chain(&suffix)
                                    .map(|s| (s.arena_index(), s.generation())),
                            )
                    })
                    .then_with(|| symbol_order(membership.domain.symbol, fact.domain_symbol))
                    .then_with(|| membership.domain.semantic_id.0.cmp(&fact_identity.0))
            })
            .map_err(|_| {
                unserved("logical membership not formed by an exact input qualification")
            })?;
        let membership = &self.memberships[self.membership_lookup[position]];
        if logical.observation == ContentPlaceVersion::Current && membership.reference.is_some() {
            return Err(unserved(
                "logical guarantee needs its normal-return reference qualification",
            ));
        }
        let path = membership.subject;
        // Indexed domain uses must match their exact semantic domain ID.
        if membership.domain.semantic_id != fact_identity {
            return Err(identity(
                machine,
                "logical membership differs from its exact input domain",
            ));
        }
        let mut clauses = Vec::new();
        if membership.nominal {
            let position = atoms
                .binary_search_by(|key| key.cmp(&membership.key))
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
        let definition = program
            .typed
            .domain_definition_for_instance(membership.domain.symbol, membership.domain.semantic_id)
            .ok_or_else(|| identity(machine, "logical membership lost its source domain"))?;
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
                membership.domain.name.as_str()
            ))]),
        ))
    }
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
    let mut memberships: Vec<_> = required_inputs
        .memberships
        .iter()
        .chain(&supplied_inputs.memberships)
        .filter(|membership| membership.nominal)
        .collect();
    memberships.sort_unstable_by(|left, right| left.key.cmp(&right.key));
    memberships.dedup_by(|left, right| left.key == right.key);
    let atoms: Vec<_> = memberships
        .iter()
        .map(|membership| membership.key.clone())
        .collect();
    let mut nominal = Vec::with_capacity(atoms.len());
    for (position, declaration) in memberships.iter().enumerate() {
        let key = &declaration.key;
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
    let required_contracts: Vec<_> = typed.state_signature_contracts(required).iter().collect();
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

        // Inputs::input_type: invalid handle (ForeignIdentity), unknown named constraint (Violation),
        // arithmetic policy (Unsupported), missing prepared domain declaration (ForeignIdentity).
        let subject = SymbolPath {
            root: param_x,
            members: HandleSpan::empty(),
        };
        for (reference, expected) in [
            (TypeReferenceHandle::invalid(), ForeignIdentity),
            (unknown_named_ref, Violation),
            (wrapping_ref, Unsupported),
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
            reference: None,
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
}
