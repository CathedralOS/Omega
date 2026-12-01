//! Compiler supply belongs to an exact bundled declaration and its entire
//! signature. Derive that signature from the ordinary machine owner: a token
//! view or a matching operand count cannot stand in for its contract.

use crate::source_state::TypedTrees;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::domain::ProofFact;
use crate::source_state::machine::Machine;
use crate::source_state::signature::{SignatureContract, SignatureContractKind};
use crate::source_state::type_identity::constraint_identity::{atom, compound};
use crate::source_state::type_identity::identity_context::{
    SignatureElision, TypeIdentityContext, TypeIdentityQualification, normalize_index_expression,
    normalize_type_reference,
};
use crate::source_state::type_identity::{LifetimeParameterIdentity, NormalizedTypeIdentity};
use application_identity::type_identity::vocabulary::Spelled;
use diagnostics::Diagnostic;
use language_core::sealed_intrinsics::{
    CompilerPrimitive, NativeBorrow, PackedIntegerPrimitive, SealedIntrinsic,
};
use std::cell::Cell;
use symbols::SymbolHandle;

impl TypedTrees {
    /// Source metadata only. This does not prove a requirement, select a
    /// provider, or authorize execution of an application. The caller must
    /// instantiate this declaration and check its whole contract at the use.
    pub fn compiler_primitive_schema(
        &self,
        symbol: SymbolHandle,
    ) -> Result<Option<(CompilerPrimitive, NormalizedTypeIdentity)>, Diagnostic> {
        let Some(machine) = self.machine_by_symbol(symbol) else {
            return Ok(None);
        };
        let custody = self
            .symbols
            .sealed_declaration(symbol, machine.name.as_str());
        let Some(SealedIntrinsic::CompilerPrimitive(operation)) = custody else {
            return if machine.supply_mode
                == source_declarations::MachineSupplyMode::CompilerProvided
            {
                Err(Diagnostic::error(
                    "compiler primitive has no exact sealed declaration custody",
                ))
            } else {
                Ok(None)
            };
        };
        if machine.supply_mode != source_declarations::MachineSupplyMode::CompilerProvided
            || machine.body_is_present
        {
            return Err(Diagnostic::error(
                "sealed compiler primitive has a different supply mode or an authored body",
            ));
        }
        if matches!(operation, CompilerPrimitive::ByteObservation(_))
            && !byte_observation_header(self, machine)
        {
            return Err(Diagnostic::error(
                "sealed byte observation differs from its complete pure shared-byte declaration",
            ));
        }
        if let CompilerPrimitive::PackedInteger(primitive) = operation
            && !packed_integer_header(self, machine, primitive)
        {
            return Err(Diagnostic::error(
                "sealed packed arithmetic differs from its array, immediate or effect contract",
            ));
        }
        if let CompilerPrimitive::NativeBorrow(borrow) = operation
            && !native_borrow_header(self, machine, borrow)
        {
            return Err(Diagnostic::error(
                "sealed native borrow differs from its generic reference or unsafe reach contract",
            ));
        }
        normalized_schema(
            self,
            machine,
            matches!(operation, CompilerPrimitive::NativeBorrow(_)),
        )
        .map(|schema| Some((operation, schema)))
        .ok_or_else(|| {
            Diagnostic::error("no product route yet: complete compiler primitive signature schema")
        })
    }
}

fn native_borrow_header(program: &TypedTrees, machine: &Machine, operation: NativeBorrow) -> bool {
    use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
    use language_core::ReferenceAccess;
    use language_core::core_vocabulary::{CoreVocabulary, UnsafeAtom};
    let Some(entry) = public_runtime_entry(program, machine) else {
        return false;
    };
    let Some([formal]) = schema_span(|s| program.state_parameters.span(s), entry.parameters)
        .and_then(|rows| rows.as_array())
    else {
        return false;
    };
    let Some([parameter]) = schema_span(
        |s| program.data_type_parameters.span(s),
        machine.type_parameters,
    )
    .and_then(|rows| rows.as_array()) else {
        return false;
    };
    if machine.termination_plan.interface
        != source_declarations::TerminationInterface::Published(
            source_declarations::TerminationGuarantee::NoGuarantee,
        )
        || !machine.lifetime_parameters.is_empty()
        || machine.contracts != arena::HandleSpan::empty()
        || entry.contracts != arena::HandleSpan::empty()
        || parameter.kind != TypeParameterKind::Type
        || parameter.bounds != Default::default()
        || formal.is_const
        || formal.is_mutable
        || formal.relevance != language_core::BindingRelevance::Relevant
    {
        return false;
    }
    let table = &program.type_reference_table;
    let reference_to_parameter = |reference: TypeReferenceHandle, expected| {
        table.contains_type_reference(reference)
            && matches!(table.type_reference(reference),
            TypeReferenceNode::Reference { access, referee, lifetime: None } if *access == expected
             && table.contains_type_reference(*referee)
             && matches!(table.type_reference(*referee), TypeReferenceNode::Named { symbol, .. } if *symbol == parameter.symbol))
    };
    let (access, reaches): (_, &[UnsafeAtom]) = match operation {
        NativeBorrow::SharedAt => (ReferenceAccess::Shared, &[UnsafeAtom::RawMemoryRead]),
        NativeBorrow::MutableAt => (
            ReferenceAccess::Mutable,
            &[UnsafeAtom::RawMemoryRead, UnsafeAtom::RawMemoryWrite],
        ),
        NativeBorrow::Upgrade => (
            ReferenceAccess::Mutable,
            &[UnsafeAtom::BorrowMutabilityUpgrade],
        ),
    };
    let services = program
        .service_reach_rows
        .services(machine.service_reach_row);
    let expected = std::iter::once(CoreVocabulary::UnsafeService)
        .chain(reaches.iter().copied().map(CoreVocabulary::UnsafeAtom));
    !program
        .service_reach_rows
        .is_abstract(machine.service_reach_row)
        && services.len() == reaches.len() + 1
        && expected.into_iter().all(|item| {
            services.iter().any(|id| {
                program.service_reach_scope(*id).is_some_and(|scope| {
                    program.core_vocabulary(scope.declaration.symbol) == Some(item)
                })
            })
        })
        && reference_to_parameter(entry.return_type, access)
        && match operation {
            NativeBorrow::Upgrade => {
                reference_to_parameter(formal.type_reference, ReferenceAccess::Shared)
            }
            NativeBorrow::SharedAt | NativeBorrow::MutableAt => {
                table.contains_type_reference(formal.type_reference)
                    && matches!(table.type_reference(formal.type_reference), TypeReferenceNode::Named { symbol, .. }
                    if program.symbols.builtin_type_atom(*symbol) == Some(symbols::BuiltinTypeAtom::Address))
            }
        }
}

// Domain facts and executable calls must use the same checked function.
// Each Core observation takes one shared byte slice with its own lifetime,
// returns bool, and always completes without effects. Check the complete typed
// declaration as well as its file.
fn byte_observation_header(program: &TypedTrees, machine: &Machine) -> bool {
    use crate::source_state::types::TypeReferenceNode;
    let Some(entry) = pure_runtime_entry(program, machine, 1, 0) else {
        return false;
    };
    let Some([formal]) = schema_span(|span| program.state_parameters.span(span), entry.parameters)
        .and_then(|rows| rows.as_array())
    else {
        return false;
    };
    if formal.is_const
        || formal.is_mutable
        || formal.relevance != language_core::BindingRelevance::Relevant
    {
        return false;
    }
    let table = &program.type_reference_table;
    if !table.contains_type_reference(formal.type_reference)
        || !table.contains_type_reference(entry.return_type)
    {
        return false;
    }
    let TypeReferenceNode::Reference {
        referee,
        access: language_core::ReferenceAccess::Shared,
        lifetime: Some(lifetime),
    } = table.type_reference(formal.type_reference)
    else {
        return false;
    };
    // A plain header owns its explicit lifetime through its declaration's
    // telescope. Applied signatures may also retain a resolved roster; that
    // roster must agree rather than overriding the declaration's binder.
    let expected_region = LifetimeParameterIdentity {
        declaration: machine.symbol,
        ordinal: 0,
    };
    let retained_owner = table.operand_lifetime_owner(formal.type_reference);
    if retained_owner.is_valid() && !program.symbols.symbols().nodes().is_valid(retained_owner) {
        return false;
    }
    let owner = if retained_owner.is_valid() {
        retained_owner
    } else {
        machine.symbol
    };
    let resolved = crate::source_state::type_identity::lifetime_parameter_identity(
        program,
        owner,
        lifetime.as_str(),
    );
    let supplied = table.operand_lifetimes(formal.type_reference);
    if lifetime.as_str() != machine.lifetime_parameters[0].as_str()
        || resolved != Some(expected_region)
        || (!supplied.is_empty() && supplied != [expected_region])
        || !table.contains_type_reference(*referee)
    {
        return false;
    }
    let TypeReferenceNode::Slice { element_type } = table.type_reference(*referee) else {
        return false;
    };
    if !table.contains_type_reference(*element_type) {
        return false;
    }
    matches!(table.type_reference(*element_type), TypeReferenceNode::Named { symbol, .. }
        if program.symbols.builtin_type_atom(*symbol) == Some(symbols::BuiltinTypeAtom::U8))
        && matches!(table.type_reference(entry.return_type), TypeReferenceNode::Named { symbol, .. }
        if program.symbols.builtin_type_atom(*symbol) == Some(symbols::BuiltinTypeAtom::Bool))
}

fn pure_runtime_entry<'p>(
    program: &'p TypedTrees,
    machine: &Machine,
    lifetime_count: usize,
    const_count: usize,
) -> Option<&'p crate::source_state::state::State> {
    let entry = public_runtime_entry(program, machine)?;
    if machine.type_parameters.len() != const_count
        || machine.lifetime_parameters.len() != lifetime_count
        || (const_count == 0
            && (machine.contracts != arena::HandleSpan::empty()
                || entry.contracts != arena::HandleSpan::empty()))
        || machine.service_reach_row != crate::source_tables::ServiceReachRowTable::EMPTY_ROW
        || !matches!(&machine.termination_plan.interface, source_declarations::TerminationInterface::Published(
            source_declarations::TerminationGuarantee::Terminates { premises }) if premises.is_empty())
    {
        return None;
    }
    Some(entry)
}

fn public_runtime_entry<'p>(
    program: &'p TypedTrees,
    machine: &Machine,
) -> Option<&'p crate::source_state::state::State> {
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
    if !program.symbols.symbols().nodes().is_valid(machine.symbol)
        || program.symbols.name(machine.symbol) != machine.name.as_str()
        || !machine.is_public
        || machine.interface_exposure != AuthoredDeclarationSelectionExposure::PublicInterface
        || machine.purpose != crate::source_state::machine::MachinePurpose::Runtime
        || machine.spelling.is_some()
        || machine.admitted_same_stack_bytes != 0
        || machine.assembly_target_requirement
            != language_core::inline_assembly::AsmTargetApplicability::Any
        || !machine.declares_no_crash_route
        || machine.suspends
        || machine.blocks
        || !machine.suspends_keyword_source_spans.is_empty()
        || !machine.blocks_keyword_source_spans.is_empty()
    {
        return None;
    }
    let [entry] =
        schema_span(|span| program.machine_states.span(span), machine.states)?.as_array()?;
    (entry.statement_nodes == arena::HandleSpan::empty()).then_some(entry)
}

fn packed_integer_header(
    program: &TypedTrees,
    machine: &Machine,
    primitive: PackedIntegerPrimitive,
) -> bool {
    use crate::source_state::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
    let Some(entry) =
        pure_runtime_entry(program, machine, primitive.inputs(), primitive.immediates())
    else {
        return false;
    };
    let table = &program.type_reference_table;
    let i16_atom =
        symbols::BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::signed(16));
    let u8_atom = symbols::BuiltinTypeAtom::U8;
    let u32_atom =
        symbols::BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::unsigned(32));
    let f32_atom = symbols::BuiltinTypeAtom::F32;
    let lane_array = |reference: TypeReferenceHandle, element_atom, expected_length: usize| {
        table.contains_type_reference(reference)
            && matches!(
            table.type_reference(reference),
            TypeReferenceNode::FixedArray { element_type, length: FixedArrayLength::Literal(length) }
                if *length == expected_length
                    && table.contains_type_reference(*element_type)
                    && matches!(table.type_reference(*element_type), TypeReferenceNode::Named { symbol, .. }
                        if program.symbols.builtin_type_atom(*symbol) == Some(element_atom)))
    };
    let Some(formals) = schema_span(|span| program.state_parameters.span(span), entry.parameters)
    else {
        return false;
    };
    let (input, input_lanes): (_, usize) = match primitive {
        PackedIntegerPrimitive::WrappingAddU8x16
        | PackedIntegerPrimitive::UdotU8x16ToU32x4
        | PackedIntegerPrimitive::BitXorU64x2
        | PackedIntegerPrimitive::ClmulStepU64x2 => (u8_atom, 16),
        PackedIntegerPrimitive::WrappingAddU32x4 => (u32_atom, 4),
        PackedIntegerPrimitive::AddF32x4
        | PackedIntegerPrimitive::SubF32x4
        | PackedIntegerPrimitive::MulF32x4
        | PackedIntegerPrimitive::FmaF32x4 => (f32_atom, 4),
        PackedIntegerPrimitive::WidenU8x8ToI16x8 => (u8_atom, 8),
        PackedIntegerPrimitive::WidenU8x4ToI16x8 => (u8_atom, 4),
        PackedIntegerPrimitive::LoadI16x4ZeroExtend => (i16_atom, 4),
        _ => (i16_atom, 8),
    };
    let (result, result_lanes): (_, usize) = match primitive {
        PackedIntegerPrimitive::WrappingAddU8x16
        | PackedIntegerPrimitive::BitXorU64x2
        | PackedIntegerPrimitive::ClmulStepU64x2 => (u8_atom, 16),
        PackedIntegerPrimitive::WrappingAddU32x4 | PackedIntegerPrimitive::UdotU8x16ToU32x4 => {
            (u32_atom, 4)
        }
        PackedIntegerPrimitive::AddF32x4
        | PackedIntegerPrimitive::SubF32x4
        | PackedIntegerPrimitive::MulF32x4
        | PackedIntegerPrimitive::FmaF32x4 => (f32_atom, 4),
        PackedIntegerPrimitive::NarrowI16x8ToU8x8Saturating => (u8_atom, 8),
        PackedIntegerPrimitive::NarrowI16x8ToU8x4Saturating => (u8_atom, 4),
        _ => (i16_atom, 8),
    };
    if !packed_immediate_contracts(program, machine, entry) {
        return false;
    }
    lane_array(entry.return_type, result, result_lanes)
        && formals.len() == primitive.inputs()
        && formals.iter().enumerate().all(|(ordinal, formal)| {
            if formal.is_const
                || formal.is_mutable
                || formal.relevance != language_core::BindingRelevance::Relevant
                || !table.contains_type_reference(formal.type_reference)
            {
                return false;
            }
            let TypeReferenceNode::Reference {
                access: language_core::ReferenceAccess::Shared,
                referee,
                lifetime: Some(lifetime),
            } = table.type_reference(formal.type_reference)
            else {
                return false;
            };
            let owner = table.operand_lifetime_owner(formal.type_reference);
            let expected = LifetimeParameterIdentity {
                declaration: machine.symbol,
                ordinal,
            };
            let retained = table.operand_lifetimes(formal.type_reference);
            lane_array(*referee, input, input_lanes)
                && (!owner.is_valid() || owner == machine.symbol)
                && (retained.is_empty() || retained == [expected])
                && crate::source_state::type_identity::lifetime_parameter_identity(
                    program,
                    machine.symbol,
                    lifetime.as_str(),
                ) == Some(expected)
        })
}

// An immediate is a u64 binder with exactly one declared upper bound. This
// authenticates each clause before lowering discharges it with the supplied value.
fn packed_immediate_contracts(
    program: &TypedTrees,
    machine: &Machine,
    entry: &crate::source_state::state::State,
) -> bool {
    use crate::source_state::expression::{BinaryOperator, ExpressionNode};
    use crate::source_state::types::TypeReferenceNode;
    let table = &program.expression_table;
    let mut clauses = program
        .machine_contracts(machine)
        .iter()
        .chain(program.state_contracts(entry));
    for parameter in program.machine_type_parameters(machine) {
        let TypeParameterKind::Const { type_reference } = parameter.kind else {
            return false;
        };
        if !program
            .type_reference_table
            .contains_type_reference(type_reference)
            || !matches!(program.type_reference_table.type_reference(type_reference), TypeReferenceNode::Named { symbol, .. }
                if program.symbols.builtin_type_atom(*symbol) == Some(symbols::BuiltinTypeAtom::U64))
        {
            return false;
        }
        let Some(clause) = clauses.next() else {
            return false;
        };
        if clause.kind != SignatureContractKind::Requires || clause.binding.is_some() {
            return false;
        }
        let Some([ProofFact::Expression(term)]) =
            schema_span(|span| program.proof_facts.span(span), clause.facts)
                .and_then(|rows| rows.as_array())
        else {
            return false;
        };
        if !table.expression_is_valid(*term) {
            return false;
        }
        let ExpressionNode::Binary(lt) = table.expression(*term) else {
            return false;
        };
        if lt.operator != BinaryOperator::Less
            || !table.expression_is_valid(lt.left)
            || !table.expression_is_valid(lt.right)
            || !matches!(table.expression(lt.left), ExpressionNode::Name(name) if name.symbol == parameter.symbol)
            || !matches!(table.expression(lt.right), ExpressionNode::Integer(limit) if limit.value_u64() == Some(16))
        {
            return false;
        }
    }
    clauses.next().is_none()
}

// Schema coordinates use the existing canonical identity interner. They are
// derived descriptions of the one Machine, never another declaration carrier.
#[derive(Clone, Copy)]
enum Tag {
    Schema,
    Binders,
    Binder,
    Kind,
    Bounds,
    Lifetimes,
    Parameters,
    Parameter,
    Mode,
    Type,
    Result,
    Contracts,
    Contract,
    Membership,
    Requires,
    Ensures,
    Crash,
    Envelope,
    Termination,
    Premises,
    Premise,
    Profile,
    Subject,
    Projection,
}

impl Spelled for Tag {
    fn spelling(self) -> &'static str {
        match self {
            Self::Schema => "machine-schema",
            Self::Binders => "binders",
            Self::Binder => "binder",
            Self::Kind => "kind",
            Self::Bounds => "bounds",
            Self::Lifetimes => "lifetimes",
            Self::Parameters => "parameters",
            Self::Parameter => "parameter",
            Self::Mode => "mode",
            Self::Type => "type",
            Self::Result => "result",
            Self::Contracts => "contracts",
            Self::Contract => "contract",
            Self::Membership => "membership",
            Self::Requires => "requires",
            Self::Ensures => "ensures",
            Self::Crash => "crash",
            Self::Envelope => "envelope",
            Self::Termination => "termination",
            Self::Premises => "premises",
            Self::Premise => "progress-premise",
            Self::Profile => "progress-profile",
            Self::Subject => "progress-subject",
            Self::Projection => "progress-projection",
        }
    }
}

// Complete signatures must not silently lose a malformed retained roster.
// Storage span lookups validate nonempty ownership; only the canonical empty handle
// represents a genuinely absent roster here.
fn schema_span<T, Rows>(
    read: impl FnOnce(arena::HandleSpan<T>) -> Option<Rows>,
    span: arena::HandleSpan<T>,
) -> Option<Rows> {
    if span.is_empty() && span != arena::HandleSpan::empty() {
        return None;
    }
    read(span)
}

fn normalized_schema(
    program: &TypedTrees,
    machine: &Machine,
    native_borrow: bool,
) -> Option<NormalizedTypeIdentity> {
    // Exhaust the header so a new Machine field requires a deliberate schema
    // decision. Source coordinates and body storage do not change a signature.
    let Machine {
        lexical_region_origin,
        assembly_target_requirement,
        symbol,
        name: _,
        attached_data,
        attached_data_symbol,
        attached_domain_symbol,
        attached_data_application,
        generic_data_template,
        spelling,
        is_public,
        interface_exposure,
        supply_mode: _,
        purpose,
        target,
        authored_target,
        target_family_interface,
        body_is_present: _,
        body_status: _,
        structural_type_equations_pending,
        termination_plan,
        service_reach_row,
        service_reach_is_installation_bound,
        admitted_same_stack_bytes,
        declares_no_crash_route,
        suspends_keyword_source_spans,
        blocks_keyword_source_spans,
        lifetime_parameters,
        type_parameters: _,
        declared_type_equations,
        owned_data,
        satisfies,
        conformance_bounds,
        invokes,
        suspends,
        blocks,
        contracts: _,
        states: _,
    } = machine;
    if purpose.is_active_case_visitor()
        || lexical_region_origin.is_some()
        || attached_data.is_some()
        || attached_data_symbol.is_valid()
        || attached_domain_symbol.is_valid()
        || attached_data_application.is_valid()
        || generic_data_template.is_valid()
        || target.is_some()
        || authored_target.is_some()
        || *target_family_interface
        || *structural_type_equations_pending
        || *declared_type_equations != arena::HandleSpan::empty()
        || *owned_data != arena::HandleSpan::empty()
        || *satisfies != arena::HandleSpan::empty()
        || !conformance_bounds.is_empty()
        || *invokes != arena::HandleSpan::empty()
        || *service_reach_is_installation_bound
        || !symbol.is_valid()
        || termination_plan.implementation_witness.is_some()
        || termination_plan.checked_summary
            != source_declarations::TerminationGuarantee::NoGuarantee
    {
        return None;
    }
    let reach = if *service_reach_row == semantic_vocabulary::ServiceReachRowId::NULL {
        String::from("inferred")
    } else if *service_reach_row == crate::source_tables::ServiceReachRowTable::EMPTY_ROW {
        String::from("none")
    } else {
        let services = program.service_reach_rows.services(*service_reach_row);
        if !native_borrow
            || services.is_empty()
            || program.service_reach_rows.is_abstract(*service_reach_row)
        {
            return None;
        }
        let mut applications = services
            .iter()
            .map(|id| {
                let scope = program.service_reach_scope(*id)?;
                program.type_identity_text(scope.portable_application_identity(program)?)
            })
            .collect::<Option<Vec<_>>>()?;
        applications.sort();
        compound(Tag::Envelope, applications)
    };
    let [entry] =
        schema_span(|span| program.machine_states.span(span), machine.states)?.as_array()?;
    if !entry.symbol.is_valid() {
        return None;
    }
    let types = schema_span(
        |span| program.data_type_parameters.span(span),
        machine.type_parameters,
    )?;
    let parameters = schema_span(|span| program.state_parameters.span(span), entry.parameters)?;
    let binders = types
        .iter()
        .enumerate()
        .map(|(ordinal, parameter)| (parameter.symbol, format!("$static{ordinal}")))
        .chain(
            parameters
                .iter()
                .enumerate()
                .map(|(ordinal, parameter)| (parameter.symbol, format!("$value{ordinal}"))),
        )
        .collect::<Vec<_>>();
    if binders.iter().any(|(symbol, _)| !symbol.is_valid()) {
        return None;
    }
    let lifetimes = lifetime_parameters
        .iter()
        .enumerate()
        .map(|(ordinal, _)| {
            (
                LifetimeParameterIdentity {
                    declaration: *symbol,
                    ordinal,
                },
                ordinal,
            )
        })
        .collect::<Vec<_>>();
    let invalid = Cell::new(false);
    let elision = native_borrow.then(|| SignatureElision::inputs(lifetimes.len()));
    let context = TypeIdentityContext {
        signature_elision: elision.as_ref(),
        binders: &binders,
        lifetime_binders: &lifetimes,
        application_owner: *symbol,
        application_argument_owner: *symbol,
        signature_owners: Some((*symbol, entry.symbol)),
        qualification: TypeIdentityQualification::PackageQualified,
        invalid_application: Some(&invalid),
        invalid_index_argument: Some(&invalid),
        encountered_elided_regions: Some(&invalid),
        ..Default::default()
    };
    let termination = termination_schema(program, &termination_plan.interface, &context)?;
    let type_identity = |reference| {
        program
            .contains_type_reference(reference)
            .then(|| normalize_type_reference(program, reference, &context))
    };
    let mut telescope = Vec::with_capacity(types.len());
    for parameter in types {
        let kind = match parameter.kind {
            TypeParameterKind::Type => atom(Tag::Kind, "type"),
            TypeParameterKind::Const { type_reference } => compound(
                Tag::Kind,
                [atom(Tag::Kind, "const"), type_identity(type_reference)?],
            ),
            // Refuse actual unserved binders; none is silently a type binder.
            _ => return None,
        };
        telescope.push(compound(
            Tag::Binder,
            [kind, atom(Tag::Bounds, &format!("{:?}", parameter.bounds))],
        ));
    }
    let parameters = parameters
        .iter()
        .map(|parameter| {
            Some(compound(
                Tag::Parameter,
                [
                    atom(
                        Tag::Mode,
                        &format!(
                            "const={};mutable={};relevance={:?}",
                            parameter.is_const, parameter.is_mutable, parameter.relevance
                        ),
                    ),
                    compound(Tag::Type, [type_identity(parameter.type_reference)?]),
                ],
            ))
        })
        .collect::<Option<Vec<_>>>()?;
    let contracts = contracts(
        program,
        entry,
        schema_span(
            |span| program.signature_contracts.span(span),
            machine.contracts,
        )?
        .iter()
        .chain(schema_span(
            |span| program.signature_contracts.span(span),
            entry.contracts,
        )?),
        &context,
    )?;
    if let Some(elision) = elision.as_ref() {
        elision.enter_result(lifetimes.len(), 0);
    }
    let result = type_identity(entry.return_type)?;
    let lifetime_count = lifetimes.len() + elision.as_ref().map_or(0, SignatureElision::minted);
    let identity = compound(
        Tag::Schema,
        [
            compound(Tag::Binders, telescope),
            atom(Tag::Lifetimes, &lifetime_count.to_string()),
            compound(Tag::Parameters, parameters),
            compound(Tag::Result, [result]),
            compound(Tag::Contracts, contracts),
            atom(
                Tag::Envelope,
                &format!(
                    "public={is_public};exposure={interface_exposure:?};purpose={purpose:?};token={spelling:?};assembly={assembly_target_requirement:?};reach={reach};suspends={suspends};suspends-written={};blocks={blocks};blocks-written={};crashes-none={declares_no_crash_route};termination={termination};stack={admitted_same_stack_bytes}",
                    !suspends_keyword_source_spans.is_empty(),
                    !blocks_keyword_source_spans.is_empty()
                ),
            ),
        ],
    );
    (!invalid.get()).then(|| program.type_identities.intern(&identity))
}

fn contracts<'a>(
    program: &TypedTrees,
    entry: &crate::source_state::state::State,
    contracts: impl Iterator<Item = &'a SignatureContract>,
    context: &TypeIdentityContext<'_>,
) -> Option<Vec<String>> {
    contracts
        .map(|contract| {
            if contract.binding.is_some() {
                return None;
            }
            let kind = match contract.kind {
                SignatureContractKind::Requires => atom(Tag::Requires, ""),
                SignatureContractKind::Ensures => atom(Tag::Ensures, ""),
                SignatureContractKind::Crashes { cause } => atom(Tag::Crash, &format!("{cause:?}")),
                SignatureContractKind::EnsuresForResultCase { .. } => return None,
            };
            let facts = schema_span(|span| program.proof_facts.span(span), contract.facts)?
                .iter()
                .map(|fact| match fact {
                    ProofFact::Expression(expression) => program
                        .expression_table
                        .expression_is_valid(*expression)
                        .then(|| normalize_index_expression(program, *expression, context)),
                    ProofFact::Membership(membership)
                        if contract.kind == SignatureContractKind::Requires
                            && contract.keyword_source_span.is_none()
                            && membership.authored_domain_selection.is_none()
                            && program.fact_restates_formal_domain(
                                program.state_parameters(entry),
                                fact,
                            ) =>
                    {
                        formal_membership_identity(program, membership, context)
                    }
                    ProofFact::Membership(_) => None,
                    ProofFact::Proposition(_) => None,
                })
                .collect::<Option<Vec<_>>>()?;
            Some(compound(Tag::Contract, std::iter::once(kind).chain(facts)))
        })
        .collect()
}

fn formal_membership_identity(
    program: &TypedTrees,
    membership: &crate::source_state::domain::ProofMembershipFact,
    context: &TypeIdentityContext<'_>,
) -> Option<String> {
    let family = program.domain_definition(membership.domain_symbol)?;
    let parameters = program.domain_type_parameters(family);
    let retained = program
        .domain_arguments_for_instance(membership.domain_symbol, membership.semantic_domain)?;
    if parameters.len() != retained.len() {
        return None;
    }
    let written = program
        .type_reference_table
        .type_reference_handles(membership.domain_arguments);
    let offset = usize::from(crate::source_state::domain::has_generic_carrier(
        program, family,
    ));
    if retained.len().checked_sub(offset)? != written.len() {
        return None;
    }
    let index = |parameter, argument| {
        crate::source_state::type_identity::normalized_domain_index(
            program, parameter, argument, context,
        )
    };
    let mut parts = vec![
        normalize_index_expression(program, membership.value, context),
        context.name(program, family.symbol, family.name.as_str()),
    ];
    for (position, (parameter, &expected)) in parameters.iter().zip(retained).enumerate() {
        let actual = index(parameter, expected);
        if position >= offset && index(parameter, written[position - offset]) != actual {
            return None;
        }
        parts.push(actual);
    }
    Some(compound(Tag::Membership, parts))
}

// This is an interface description, never termination evidence. The caller
// still refuses implementation witnesses and checked body summaries; neither
// may disappear from a source-only compiler primitive schema.
fn termination_schema(
    program: &TypedTrees,
    interface: &source_declarations::TerminationInterface,
    context: &TypeIdentityContext<'_>,
) -> Option<String> {
    use source_declarations::{TerminationGuarantee, TerminationInterface};
    match interface {
        TerminationInterface::InternalDerived => Some("inferred".to_owned()),
        TerminationInterface::Published(TerminationGuarantee::NoGuarantee) => {
            Some("no-guarantee".to_owned())
        }
        TerminationInterface::Published(TerminationGuarantee::Terminates { premises }) => {
            let premises = premises
                .iter()
                .map(|premise| {
                    let source_declarations::ProgressPremise { profile, subject } = premise;
                    let source_declarations::ProgressSubject { root, projections } = subject;
                    let profile = program.semantic_domains.name(*profile)?;
                    let mut roots = context.binders.iter().filter(|(symbol, _)| symbol == root);
                    let (_, root) = roots.next()?;
                    if roots.next().is_some() {
                        return None;
                    }
                    let projections = projections
                        .iter()
                        .map(|symbol| {
                            if !program.symbols.symbols().nodes().is_valid(*symbol)
                                || program.symbols.get(*symbol).kind != symbols::SymbolKind::Field
                            {
                                return None;
                            }
                            Some(atom(
                                Tag::Projection,
                                &context.name(program, *symbol, program.symbols.name(*symbol)),
                            ))
                        })
                        .collect::<Option<Vec<_>>>()?;
                    Some(compound(
                        Tag::Premise,
                        [
                            atom(Tag::Profile, profile),
                            compound(
                                Tag::Subject,
                                std::iter::once(atom(Tag::Subject, root)).chain(projections),
                            ),
                        ],
                    ))
                })
                .collect::<Option<Vec<_>>>()?;
            Some(compound(
                Tag::Termination,
                [
                    atom(Tag::Termination, "terminates"),
                    compound(Tag::Premises, premises),
                ],
            ))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::data::TypeParameter;
    use crate::source_state::expression::{
        BinaryOperator, CollectionMeasure, ExpressionHandle, ExpressionNode, MemberSelection,
        NamePath, TableBinaryExpression, TableMemberExpression, TableNamePath,
    };
    use crate::source_state::name::Identifier;
    use crate::source_state::signature::StateParameter;
    use crate::source_state::state::State;
    use crate::source_state::types::{FixedArrayLength, TypeReferenceNode};
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};

    struct Fixture {
        program: TypedTrees,
        element: arena::Handle<TypeParameter>,
        extent: arena::Handle<TypeParameter>,
        result: ExpressionHandle,
        measure: ExpressionHandle,
    }

    impl Fixture {
        // The typed header of an array view, including a const extent and a
        // result loan tied to the first of two distinct declared lifetimes.
        fn new(names: [&'static str; 5]) -> Self {
            let [element_name, extent_name, life, other_life, value] = names;
            let mut builder = SymbolTableBuilder::default();
            let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
            let roots = builder.insert_children(
                root,
                crate::source_symbols::builtin_type_symbols()
                    .into_iter()
                    .chain([(SymbolKind::Machine, SymbolNameRef::Static("view"))]),
            );
            let u64_symbol = roots.handle_at(BuiltinTypeAtom::U64.ordinal() as u32);
            let machine = roots.handle_at(BuiltinTypeAtom::ALL.len() as u32);
            let children = builder.insert_children(
                machine,
                [
                    (
                        SymbolKind::TypeParameter,
                        SymbolNameRef::Static(element_name),
                    ),
                    (
                        SymbolKind::TypeParameter,
                        SymbolNameRef::Static(extent_name),
                    ),
                    (SymbolKind::State, SymbolNameRef::Static("entry")),
                ],
            );
            let (element_symbol, extent_symbol, entry) = (
                children.handle_at(0),
                children.handle_at(1),
                children.handle_at(2),
            );
            let value_symbol = builder
                .insert_children(
                    entry,
                    [(SymbolKind::Parameter, SymbolNameRef::Static(value))],
                )
                .handle_at(0);
            let mut program = TypedTrees {
                symbols: builder.finish(),
                ..Default::default()
            };
            let u64_type = program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol: u64_symbol,
                    name: Identifier::generated("u64"),
                });
            let element_type = program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol: element_symbol,
                    name: Identifier::generated(element_name),
                });
            let type_parameters = program.data_type_parameters.insert_many([
                TypeParameter {
                    symbol: element_symbol,
                    name: Identifier::generated(element_name),
                    kind: TypeParameterKind::Type,
                    ..Default::default()
                },
                TypeParameter {
                    symbol: extent_symbol,
                    name: Identifier::generated(extent_name),
                    kind: TypeParameterKind::Const {
                        type_reference: u64_type,
                    },
                    ..Default::default()
                },
            ]);
            let array = program
                .type_reference_table
                .insert(TypeReferenceNode::FixedArray {
                    element_type,
                    length: FixedArrayLength::ConstParameter {
                        symbol: extent_symbol,
                        name: Identifier::generated(extent_name),
                    },
                });
            let input = program
                .type_reference_table
                .insert(TypeReferenceNode::Reference {
                    referee: array,
                    access: language_core::ReferenceAccess::Shared,
                    lifetime: Some(Identifier::generated(life)),
                });
            let slice = program
                .type_reference_table
                .insert(TypeReferenceNode::Slice { element_type });
            let output = program
                .type_reference_table
                .insert(TypeReferenceNode::Reference {
                    referee: slice,
                    access: language_core::ReferenceAccess::Shared,
                    lifetime: Some(Identifier::generated(life)),
                });
            let parameters = program.state_parameters.insert_many([StateParameter {
                symbol: value_symbol,
                name: Identifier::generated(value),
                type_reference: input,
                ..Default::default()
            }]);
            let result = program.expression_table.insert_name_path(
                &NamePath::unresolved(vec![Identifier::generated("result")])
                    .denoting_reserved_result_of(entry),
            );
            let measure =
                program
                    .expression_table
                    .insert(ExpressionNode::Member(TableMemberExpression {
                        receiver: result,
                        selection: MemberSelection::CollectionMeasure(CollectionMeasure::Length),
                        member: Identifier::generated(
                            CollectionMeasure::Length.authored_spelling(),
                        ),
                        case_variant: None,
                    }));
            let mut members = arena::HandleSpan::empty();
            program
                .expression_table
                .push_name_path_member(&mut members, Identifier::generated(extent_name));
            let extent = program
                .expression_table
                .insert(ExpressionNode::Name(TableNamePath {
                    members,
                    symbol: extent_symbol,
                    head_symbol: extent_symbol,
                    ..Default::default()
                }));
            let equality =
                program
                    .expression_table
                    .insert(ExpressionNode::Binary(TableBinaryExpression {
                        left: measure,
                        operator: BinaryOperator::Equal,
                        right: extent,
                        policy: numerics::arithmetic::ArithmeticDomain::Exact,
                        policy_operands: None,
                        negation: false,
                    }));
            let facts = program
                .proof_facts
                .insert_many([ProofFact::Expression(equality)]);
            let contracts = program.signature_contracts.insert_many([SignatureContract {
                kind: SignatureContractKind::Ensures,
                facts,
                ..Default::default()
            }]);
            let states = program.machine_states.insert_many([State {
                symbol: entry,
                name: Identifier::generated("entry"),
                parameters,
                return_type: output,
                contracts,
                ..Default::default()
            }]);
            program.push_machine(Machine {
                symbol: machine,
                name: Identifier::generated("view"),
                lifetime_parameters: vec![
                    Identifier::generated(life),
                    Identifier::generated(other_life),
                ],
                type_parameters,
                states,
                supply_mode: source_declarations::MachineSupplyMode::CompilerProvided,
                ..Default::default()
            });
            Self {
                program,
                element: type_parameters.handle_at(0),
                extent: type_parameters.handle_at(1),
                result,
                measure,
            }
        }

        fn ordinary() -> Self {
            Self::new(["Element", "Count", "backing", "other", "items"])
        }

        fn text(&self) -> Option<String> {
            let schema = normalized_schema(&self.program, &self.program.machines()[0], false)?;
            self.program.type_identity_text(schema)
        }
    }

    #[test]
    fn complete_schema_renames_type_const_lifetime_and_value_binders() {
        let original = Fixture::ordinary()
            .text()
            .expect("the complete header must normalize");
        let renamed = Fixture::new(["T", "N", "scope", "unused", "source"])
            .text()
            .unwrap();
        assert_eq!(original, renamed);
    }

    #[test]
    fn binder_kinds_bounds_result_lifetimes_and_operational_clauses_change_schema() {
        let original = Fixture::ordinary().text().unwrap();
        let mut kind = Fixture::ordinary();
        kind.program.data_type_parameters.get_mut(kind.extent).kind = TypeParameterKind::Type;
        assert_ne!(Some(&original), kind.text().as_ref());
        let mut bound = Fixture::ordinary();
        bound
            .program
            .data_type_parameters
            .get_mut(bound.element)
            .bounds
            .multiplicity = language_core::Multiplicity::Unrestricted;
        assert_ne!(Some(&original), bound.text().as_ref());
        let mut lifetime = Fixture::ordinary();
        let output = lifetime
            .program
            .machine_states(lifetime.program.machines().first().unwrap())[0]
            .return_type;
        let mut replacement = lifetime
            .program
            .type_reference_table
            .type_reference(output)
            .clone();
        let TypeReferenceNode::Reference {
            lifetime: result_life,
            ..
        } = &mut replacement
        else {
            panic!("borrowed result")
        };
        *result_life = Some(Identifier::generated("other"));
        lifetime
            .program
            .type_reference_table
            .substitute_node(output, replacement);
        assert_ne!(Some(&original), lifetime.text().as_ref());
        let mut ceiling = Fixture::ordinary();
        ceiling.program.machine_mut(0).declares_no_crash_route = true;
        assert_ne!(Some(&original), ceiling.text().as_ref());
    }

    #[test]
    fn published_termination_keeps_its_complete_conditional_subjects() {
        use source_declarations::{
            ProgressPremise, ProgressSubject, TerminationGuarantee, TerminationInterface,
        };
        let original = Fixture::ordinary().text().unwrap();
        let mut unconditional = Fixture::ordinary();
        unconditional
            .program
            .machine_mut(0)
            .termination_plan
            .interface =
            TerminationInterface::Published(TerminationGuarantee::Terminates { premises: vec![] });
        let terminates = unconditional
            .text()
            .expect("published unconditional promise normalizes");
        assert_ne!(original, terminates);
        let conditional = |names, profile_name: &str| {
            let mut fixture = Fixture::new(names);
            let machine = &fixture.program.machines()[0];
            let entry = &fixture.program.machine_states(machine)[0];
            let subject = fixture.program.state_parameters(entry)[0].symbol;
            let profile = fixture.program.semantic_domains.intern(profile_name);
            fixture.program.machine_mut(0).termination_plan.interface =
                TerminationInterface::Published(TerminationGuarantee::Terminates {
                    premises: vec![ProgressPremise {
                        profile,
                        subject: ProgressSubject {
                            root: subject,
                            projections: vec![],
                        },
                    }],
                });
            fixture
        };
        let mut first = conditional(
            ["Element", "Count", "backing", "other", "items"],
            "package::Ready",
        );
        let first_text = first.text().unwrap();
        assert_ne!(terminates, first_text);
        assert_eq!(
            Some(first_text.clone()),
            conditional(["T", "N", "scope", "spare", "bytes"], "package::Ready").text()
        );
        assert_ne!(
            Some(first_text),
            conditional(
                ["Element", "Count", "backing", "other", "items"],
                "other::Ready"
            )
            .text()
        );
        let TerminationInterface::Published(TerminationGuarantee::Terminates { premises }) =
            &mut first.program.machine_mut(0).termination_plan.interface
        else {
            unreachable!()
        };
        premises[0]
            .subject
            .projections
            .push(SymbolHandle::invalid());
        assert!(
            first.text().is_none(),
            "unknown projections cannot disappear"
        );
    }

    #[test]
    fn implementation_rankings_and_checked_summaries_are_not_silently_erased() {
        let mut ranking = Fixture::ordinary();
        ranking
            .program
            .machine_mut(0)
            .termination_plan
            .implementation_witness = Some(source_declarations::RankingWitness::default());
        assert!(ranking.text().is_none());
        let mut checked = Fixture::ordinary();
        checked
            .program
            .machine_mut(0)
            .termination_plan
            .checked_summary =
            source_declarations::TerminationGuarantee::Terminates { premises: vec![] };
        assert!(checked.text().is_none());
    }

    #[test]
    fn every_added_requirement_is_part_of_the_same_schema() {
        let original = Fixture::ordinary().text().unwrap();
        let mut extra = Fixture::ordinary();
        let expression = extra
            .program
            .expression_table
            .insert(ExpressionNode::Boolean(false));
        let facts = extra
            .program
            .proof_facts
            .insert_many([ProofFact::Expression(expression)]);
        let contract = SignatureContract {
            kind: SignatureContractKind::Requires,
            facts,
            ..Default::default()
        };
        let contracts = extra.program.signature_contracts.insert_many([contract]);
        extra.program.machine_mut(0).contracts = contracts;
        assert_ne!(Some(&original), extra.text().as_ref());
    }

    #[test]
    fn arithmetic_policy_is_part_of_the_complete_contract() {
        let mut exact = Fixture::ordinary();
        let expression = exact
            .program
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                left: exact.measure,
                operator: BinaryOperator::Add,
                right: exact.measure,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
            }));
        let equality = exact
            .program
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                left: expression,
                operator: BinaryOperator::Equal,
                right: exact.measure,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
            }));
        let facts = exact
            .program
            .proof_facts
            .insert_many([ProofFact::Expression(equality)]);
        let contracts = exact
            .program
            .signature_contracts
            .insert_many([SignatureContract {
                kind: SignatureContractKind::Ensures,
                facts,
                ..Default::default()
            }]);
        exact.program.machine_mut(0).contracts = contracts;
        let original = exact.text().unwrap();
        let ExpressionNode::Binary(binary) =
            exact.program.expression_table.expression_mut(expression)
        else {
            panic!("arithmetic")
        };
        binary.policy = numerics::arithmetic::ArithmeticDomain::Wrapping;
        assert_ne!(Some(&original), exact.text().as_ref());
    }

    #[test]
    fn unresolved_members_foreign_results_and_unserved_binders_are_unavailable() {
        let mut member = Fixture::ordinary();
        let ExpressionNode::Member(selected) = member
            .program
            .expression_table
            .expression_mut(member.measure)
        else {
            panic!("measurement")
        };
        selected.selection = MemberSelection::Unresolved;
        assert!(member.text().is_none());
        let mut result = Fixture::ordinary();
        let ExpressionNode::Name(path) = result
            .program
            .expression_table
            .expression_mut(result.result)
        else {
            panic!("result")
        };
        path.reserved_result_of = SymbolHandle::from_arena_index(0);
        assert!(result.text().is_none());
        let mut binder = Fixture::ordinary();
        binder
            .program
            .data_type_parameters
            .get_mut(binder.extent)
            .kind = TypeParameterKind::Implementation;
        assert!(binder.text().is_none());
    }

    fn broken_span<T>(count: u32) -> arena::HandleSpan<T> {
        arena::HandleSpan::from_parts(arena::Handle::from_parts(u32::MAX, 1), count)
    }

    #[test]
    fn a_broken_retained_fact_span_cannot_become_an_empty_contract() {
        let mut broken = Fixture::ordinary();
        let entry = broken.program.machines()[0].states.start();
        let contract = broken.program.machine_states.get(entry).contracts.start();
        broken.program.signature_contracts.get_mut(contract).facts = broken_span(1);
        assert!(broken.text().is_none());

        // A genuinely empty fact roster is still a representable contract.
        broken.program.signature_contracts.get_mut(contract).facts = arena::HandleSpan::empty();
        assert!(broken.text().is_some());
        broken.program.signature_contracts.get_mut(contract).facts = broken_span(0);
        assert!(broken.text().is_none());
    }

    #[test]
    fn malformed_signature_rosters_are_unavailable_instead_of_disappearing() {
        for count in [0, 1] {
            let mut states = Fixture::ordinary();
            states.program.machine_mut(0).states = broken_span(count);
            assert!(states.text().is_none(), "states, count={count}");

            let mut types = Fixture::ordinary();
            types.program.machine_mut(0).type_parameters = broken_span(count);
            assert!(types.text().is_none(), "type parameters, count={count}");

            let mut parameters = Fixture::ordinary();
            let entry = parameters.program.machines()[0].states.start();
            parameters.program.machine_states.get_mut(entry).parameters = broken_span(count);
            assert!(parameters.text().is_none(), "parameters, count={count}");

            let mut machine_contracts = Fixture::ordinary();
            machine_contracts.program.machine_mut(0).contracts = broken_span(count);
            assert!(
                machine_contracts.text().is_none(),
                "machine contracts, count={count}"
            );

            let mut entry_contracts = Fixture::ordinary();
            let entry = entry_contracts.program.machines()[0].states.start();
            entry_contracts
                .program
                .machine_states
                .get_mut(entry)
                .contracts = broken_span(count);
            assert!(
                entry_contracts.text().is_none(),
                "entry contracts, count={count}"
            );
        }
    }

    #[test]
    fn a_complete_header_does_not_grant_catalog_custody() {
        let fixture = Fixture::ordinary();
        assert!(fixture.text().is_some());
        assert!(
            fixture
                .program
                .compiler_primitive_schema(fixture.program.machines()[0].symbol)
                .is_err()
        );
    }
}
