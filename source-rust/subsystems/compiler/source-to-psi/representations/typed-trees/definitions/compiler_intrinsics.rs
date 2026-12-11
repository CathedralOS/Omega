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
use diagnostics::{Diagnostic, TypingRefusalKind};
use language_core::sealed_intrinsics::{
    CollectionPrimitive, CompilerPrimitive, CpuFeatureArchitecture, NativeBorrow,
    PackedIntegerPrimitive, ScalarBitPrimitive, SealedIntrinsic,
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
                Err(
                    Diagnostic::error("compiler primitive has no exact sealed declaration custody")
                        .with_refusal_kind(TypingRefusalKind::SealedCompilerPrimitiveInvalid),
                )
            } else {
                Ok(None)
            };
        };
        if machine.supply_mode != source_declarations::MachineSupplyMode::CompilerProvided
            || machine.body_is_present
        {
            return Err(Diagnostic::error(
                "sealed compiler primitive has a different supply mode or an authored body",
            )
            .with_refusal_kind(TypingRefusalKind::SealedCompilerPrimitiveInvalid));
        }
        if matches!(operation, CompilerPrimitive::ByteObservation(_))
            && !byte_observation_header(self, machine)
        {
            return Err(Diagnostic::error(
                "sealed byte observation differs from its complete pure shared-byte declaration",
            )
            .with_refusal_kind(TypingRefusalKind::SealedCompilerPrimitiveInvalid));
        }
        if let CompilerPrimitive::PackedInteger(primitive) = operation
            && !packed_integer_header(self, machine, primitive)
        {
            return Err(Diagnostic::error(
                "sealed packed arithmetic differs from its array, immediate or effect contract",
            )
            .with_refusal_kind(TypingRefusalKind::SealedCompilerPrimitiveInvalid));
        }
        if let CompilerPrimitive::ScalarBit(primitive) = operation
            && !scalar_bit_header(self, machine, primitive)
        {
            return Err(Diagnostic::error(
                "sealed scalar bit operation differs from its unsigned integer or effect contract",
            )
            .with_refusal_kind(TypingRefusalKind::SealedCompilerPrimitiveInvalid));
        }
        if let CompilerPrimitive::ByteWordAccess(primitive) = operation
            && !byte_word_access_header(self, machine, primitive)
        {
            return Err(Diagnostic::error(
                "sealed byte word access differs from its byte-slice, integer or effect contract",
            )
            .with_refusal_kind(TypingRefusalKind::SealedCompilerPrimitiveInvalid));
        }
        if let CompilerPrimitive::CpuHint(primitive) = operation
            && !cache_memory_header(self, machine, primitive)
        {
            return Err(Diagnostic::error(
                "sealed cache operation differs from its loan, array or effect contract",
            )
            .with_refusal_kind(TypingRefusalKind::SealedCompilerPrimitiveInvalid));
        }
        if let CompilerPrimitive::CpuSupports(architecture) = operation
            && !cpu_supports_header(self, machine, architecture)
        {
            return Err(Diagnostic::error(
                "sealed CPU query differs from its pure architecture-specific feature contract",
            )
            .with_refusal_kind(TypingRefusalKind::SealedCompilerPrimitiveInvalid));
        }
        if let CompilerPrimitive::NativeBorrow(borrow) = operation
            && !native_borrow_header(self, machine, borrow)
        {
            return Err(Diagnostic::error(
                "sealed native borrow differs from its generic reference or unsafe reach contract",
            )
            .with_refusal_kind(TypingRefusalKind::SealedCompilerPrimitiveInvalid));
        }
        if let CompilerPrimitive::Collection(primitive) = operation
            && !collection_primitive_header(self, machine, primitive)
        {
            return Err(Diagnostic::error(
                "sealed collection operation differs from its generic signature, lifetime or contract",
            )
            .with_refusal_kind(TypingRefusalKind::SealedCompilerPrimitiveInvalid));
        }
        normalized_schema(
            self,
            machine,
            matches!(operation, CompilerPrimitive::NativeBorrow(_)),
        )
        .map(|schema| Some((operation, schema)))
        .ok_or_else(|| {
            Diagnostic::error("no product route yet: complete compiler primitive signature schema")
                .with_refusal_kind(TypingRefusalKind::NoProductRoute)
        })
    }
}

fn native_borrow_header(program: &TypedTrees, machine: &Machine, operation: NativeBorrow) -> bool {
    use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
    use language_core::ReferenceAccess;
    use language_core::core_vocabulary::{CoreVocabulary, UnsafeAtom};
    let Some(entry) = public_runtime_entry(program, machine, None) else {
        return false;
    };
    let Some(formals) = schema_span(|span| program.state_parameters.span(span), entry.parameters)
    else {
        return false;
    };
    let (formal, element_count) = if operation.is_slice() {
        let Some([formal, element_count]) = formals.as_array() else {
            return false;
        };
        (formal, Some(element_count))
    } else {
        let Some([formal]) = formals.as_array() else {
            return false;
        };
        (formal, None)
    };
    let Some([parameter]) = schema_span(
        |s| program.data_type_parameters.span(s),
        machine.type_parameters,
    )
    .and_then(|rows| rows.as_array()) else {
        return false;
    };
    if !matches!(
        &machine.termination_plan.interface,
        source_declarations::TerminationInterface::Published(
            source_declarations::TerminationGuarantee::Terminates { premises }
        ) if premises.is_empty()
    ) || !machine.lifetime_parameters.is_empty()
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
             && {
                 let referent = match table.type_reference(*referee) {
                     TypeReferenceNode::Slice { element_type } if operation.is_slice()
                         && table.contains_type_reference(*element_type) =>
                         Some(table.type_reference(*element_type)),
                     referent if !operation.is_slice() => Some(referent),
                     _ => None,
                 };
                 matches!(referent, Some(TypeReferenceNode::Named { symbol, .. }) if *symbol == parameter.symbol)
             })
    };
    let (access, reaches): (_, &[UnsafeAtom]) = match operation {
        NativeBorrow::SharedAt | NativeBorrow::SharedSliceAt => {
            (ReferenceAccess::Shared, &[UnsafeAtom::RawMemoryRead])
        }
        NativeBorrow::MutableAt | NativeBorrow::MutableSliceAt => (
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
            NativeBorrow::SharedSliceAt | NativeBorrow::MutableSliceAt => {
                let is_u64 = |reference| {
                    table.contains_type_reference(reference)
                        && matches!(table.type_reference(reference), TypeReferenceNode::Named { symbol, .. }
                            if program.symbols.builtin_type_atom(*symbol) == Some(symbols::BuiltinTypeAtom::U64))
                };
                is_u64(formal.type_reference)
                    && element_count.is_some_and(|count| {
                        !count.is_const
                            && !count.is_mutable
                            && count.relevance == language_core::BindingRelevance::Relevant
                            && is_u64(count.type_reference)
                    })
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
    let entry = public_runtime_entry(program, machine, None)?;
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
    expected_spelling: Option<language_core::operator_spelling::OperatorSpelling>,
) -> Option<&'p crate::source_state::state::State> {
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
    if !program.symbols.symbols().nodes().is_valid(machine.symbol)
        || program.symbols.name(machine.symbol) != machine.name.as_str()
        || !machine.is_public
        || machine.interface_exposure != AuthoredDeclarationSelectionExposure::PublicInterface
        || machine.purpose != crate::source_state::machine::MachinePurpose::Runtime
        || machine.spelling != expected_spelling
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

fn collection_primitive_header(
    program: &TypedTrees,
    machine: &Machine,
    primitive: CollectionPrimitive,
) -> bool {
    use crate::source_state::data::DataProperties;
    use crate::source_state::expression::{
        BinaryOperator, CollectionMeasure, ExpressionHandle, ExpressionNode, MemberSelection,
    };
    use crate::source_state::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
    use language_core::ReferenceAccess;
    use language_core::operator_spelling::OperatorSpelling;

    let expected_spelling = match primitive {
        CollectionPrimitive::Read => Some(OperatorSpelling::Index),
        CollectionPrimitive::Range => Some(OperatorSpelling::Range),
        _ => None,
    };
    let Some(entry) = public_runtime_entry(program, machine, expected_spelling) else {
        return false;
    };
    if machine.lifetime_parameters.len() != 1
        || machine.service_reach_row != crate::source_tables::ServiceReachRowTable::EMPTY_ROW
        || !matches!(
            &machine.termination_plan.interface,
            source_declarations::TerminationInterface::Published(
                source_declarations::TerminationGuarantee::Terminates { premises }
            ) if premises.is_empty()
        )
    {
        return false;
    }
    let Some(type_parameters) = schema_span(
        |span| program.data_type_parameters.span(span),
        machine.type_parameters,
    ) else {
        return false;
    };
    let Some(formals) = schema_span(|span| program.state_parameters.span(span), entry.parameters)
    else {
        return false;
    };
    let collection_access = match primitive {
        CollectionPrimitive::Read
        | CollectionPrimitive::Borrow
        | CollectionPrimitive::Range
        | CollectionPrimitive::ArrayView
        | CollectionPrimitive::ReadArray
        | CollectionPrimitive::BorrowArray => ReferenceAccess::Shared,
        CollectionPrimitive::BorrowMut
        | CollectionPrimitive::Write
        | CollectionPrimitive::RangeMut
        | CollectionPrimitive::ArrayViewMut
        | CollectionPrimitive::BorrowArrayMut
        | CollectionPrimitive::WriteArray => ReferenceAccess::Mutable,
    };
    if formals.iter().enumerate().any(|(position, formal)| {
        let expected_mutable = position == 0 && collection_access == ReferenceAccess::Mutable;
        formal.is_const
            || formal.is_mutable != expected_mutable
            || formal.relevance != language_core::BindingRelevance::Relevant
    }) {
        return false;
    }
    let table = &program.type_reference_table;
    let expected_region = LifetimeParameterIdentity {
        declaration: machine.symbol,
        ordinal: 0,
    };
    let backing_referee = |reference: TypeReferenceHandle, expected_access: ReferenceAccess| {
        if !table.contains_type_reference(reference) {
            return None;
        }
        let TypeReferenceNode::Reference {
            referee,
            access,
            lifetime: Some(lifetime),
        } = table.type_reference(reference)
        else {
            return None;
        };
        if *access != expected_access
            || lifetime.as_str() != machine.lifetime_parameters[0].as_str()
        {
            return None;
        }
        let retained_owner = table.operand_lifetime_owner(reference);
        if retained_owner.is_valid() && !program.symbols.symbols().nodes().is_valid(retained_owner)
        {
            return None;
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
        let supplied = table.operand_lifetimes(reference);
        if resolved != Some(expected_region)
            || (!supplied.is_empty() && supplied != [expected_region])
        {
            return None;
        }
        table.contains_type_reference(*referee).then_some(*referee)
    };
    let is_named = |reference: TypeReferenceHandle, expected: SymbolHandle| {
        table.contains_type_reference(reference)
            && matches!(table.type_reference(reference), TypeReferenceNode::Named { symbol, .. } if *symbol == expected)
    };
    let is_u64 = |reference: TypeReferenceHandle| {
        table.contains_type_reference(reference)
            && matches!(
                table.type_reference(reference),
                TypeReferenceNode::Named { symbol, .. }
                    if program.symbols.builtin_type_atom(*symbol)
                        == Some(symbols::BuiltinTypeAtom::U64)
            )
    };
    let is_slice_of = |reference: TypeReferenceHandle, element: SymbolHandle| {
        table.contains_type_reference(reference)
            && matches!(
                table.type_reference(reference),
                TypeReferenceNode::Slice { element_type } if is_named(*element_type, element)
            )
    };
    let is_array_of =
        |reference: TypeReferenceHandle, element: SymbolHandle, extent: SymbolHandle| {
            table.contains_type_reference(reference)
                && matches!(
                    table.type_reference(reference),
                    TypeReferenceNode::FixedArray {
                        element_type,
                        length: FixedArrayLength::ConstParameter { symbol, .. },
                    } if *symbol == extent && is_named(*element_type, element)
                )
        };
    let is_unit = |reference: TypeReferenceHandle| {
        !reference.is_valid()
            || (table.contains_type_reference(reference)
                && matches!(table.type_reference(reference), TypeReferenceNode::Unit))
    };

    let copy_bounds = DataProperties {
        multiplicity: language_core::Multiplicity::Unrestricted,
    };
    let default_bounds = DataProperties::default();
    let needs_copy = matches!(
        primitive,
        CollectionPrimitive::Read | CollectionPrimitive::ReadArray
    );
    let expected_element_bounds = if needs_copy {
        copy_bounds
    } else {
        default_bounds
    };
    let (element_symbol, extent_symbol, index_symbol) = match primitive {
        CollectionPrimitive::Read
        | CollectionPrimitive::Borrow
        | CollectionPrimitive::BorrowMut
        | CollectionPrimitive::Write
        | CollectionPrimitive::Range
        | CollectionPrimitive::RangeMut => {
            let Some([element]) = type_parameters.as_array() else {
                return false;
            };
            if element.kind != TypeParameterKind::Type || element.bounds != expected_element_bounds
            {
                return false;
            }
            (
                element.symbol,
                SymbolHandle::invalid(),
                SymbolHandle::invalid(),
            )
        }
        CollectionPrimitive::ArrayView | CollectionPrimitive::ArrayViewMut => {
            let Some([element, extent]) = type_parameters.as_array() else {
                return false;
            };
            let TypeParameterKind::Const { type_reference } = extent.kind else {
                return false;
            };
            if element.kind != TypeParameterKind::Type
                || element.bounds != expected_element_bounds
                || extent.bounds != default_bounds
                || !is_u64(type_reference)
            {
                return false;
            }
            (element.symbol, extent.symbol, SymbolHandle::invalid())
        }
        CollectionPrimitive::ReadArray
        | CollectionPrimitive::BorrowArray
        | CollectionPrimitive::BorrowArrayMut
        | CollectionPrimitive::WriteArray => {
            let Some([element, extent, index]) = type_parameters.as_array() else {
                return false;
            };
            let TypeParameterKind::Const { type_reference } = extent.kind else {
                return false;
            };
            if element.kind != TypeParameterKind::Type
                || element.bounds != expected_element_bounds
                || extent.bounds != default_bounds
                || !is_u64(type_reference)
                || index.kind != TypeParameterKind::Type
                || index.bounds != default_bounds
            {
                return false;
            }
            (element.symbol, extent.symbol, index.symbol)
        }
    };

    let parameters_and_return_ok = match primitive {
        CollectionPrimitive::Read => {
            let Some([items, index]) = formals.as_array() else {
                return false;
            };
            backing_referee(items.type_reference, collection_access)
                .is_some_and(|referee| is_slice_of(referee, element_symbol))
                && is_u64(index.type_reference)
                && is_named(entry.return_type, element_symbol)
        }
        CollectionPrimitive::Borrow | CollectionPrimitive::BorrowMut => {
            let Some([items, index]) = formals.as_array() else {
                return false;
            };
            backing_referee(items.type_reference, collection_access)
                .is_some_and(|referee| is_slice_of(referee, element_symbol))
                && is_u64(index.type_reference)
                && backing_referee(entry.return_type, collection_access)
                    .is_some_and(|referee| is_named(referee, element_symbol))
        }
        CollectionPrimitive::Write => {
            let Some([items, index, value]) = formals.as_array() else {
                return false;
            };
            backing_referee(items.type_reference, collection_access)
                .is_some_and(|referee| is_slice_of(referee, element_symbol))
                && is_u64(index.type_reference)
                && is_named(value.type_reference, element_symbol)
                && is_unit(entry.return_type)
        }
        CollectionPrimitive::Range | CollectionPrimitive::RangeMut => {
            let Some([items, start, end]) = formals.as_array() else {
                return false;
            };
            backing_referee(items.type_reference, collection_access)
                .is_some_and(|referee| is_slice_of(referee, element_symbol))
                && is_u64(start.type_reference)
                && is_u64(end.type_reference)
                && backing_referee(entry.return_type, collection_access)
                    .is_some_and(|referee| is_slice_of(referee, element_symbol))
        }
        CollectionPrimitive::ArrayView | CollectionPrimitive::ArrayViewMut => {
            let Some([items]) = formals.as_array() else {
                return false;
            };
            backing_referee(items.type_reference, collection_access)
                .is_some_and(|referee| is_array_of(referee, element_symbol, extent_symbol))
                && backing_referee(entry.return_type, collection_access)
                    .is_some_and(|referee| is_slice_of(referee, element_symbol))
        }
        CollectionPrimitive::ReadArray => {
            let Some([items, index]) = formals.as_array() else {
                return false;
            };
            backing_referee(items.type_reference, collection_access)
                .is_some_and(|referee| is_array_of(referee, element_symbol, extent_symbol))
                && is_named(index.type_reference, index_symbol)
                && is_named(entry.return_type, element_symbol)
        }
        CollectionPrimitive::BorrowArray | CollectionPrimitive::BorrowArrayMut => {
            let Some([items, index]) = formals.as_array() else {
                return false;
            };
            backing_referee(items.type_reference, collection_access)
                .is_some_and(|referee| is_array_of(referee, element_symbol, extent_symbol))
                && is_named(index.type_reference, index_symbol)
                && backing_referee(entry.return_type, collection_access)
                    .is_some_and(|referee| is_named(referee, element_symbol))
        }
        CollectionPrimitive::WriteArray => {
            let Some([items, index, value]) = formals.as_array() else {
                return false;
            };
            backing_referee(items.type_reference, collection_access)
                .is_some_and(|referee| is_array_of(referee, element_symbol, extent_symbol))
                && is_named(index.type_reference, index_symbol)
                && is_named(value.type_reference, element_symbol)
                && is_unit(entry.return_type)
        }
    };
    if !parameters_and_return_ok {
        return false;
    }

    let exprs = &program.expression_table;
    let Some(machine_clauses) = schema_span(
        |span| program.signature_contracts.span(span),
        machine.contracts,
    ) else {
        return false;
    };
    let Some(entry_clauses) = schema_span(
        |span| program.signature_contracts.span(span),
        entry.contracts,
    ) else {
        return false;
    };
    let mut clauses = machine_clauses.iter().chain(entry_clauses.iter());
    let next_expr = |clauses: &mut dyn Iterator<Item = &SignatureContract>,
                     expected_kind: SignatureContractKind|
     -> Option<ExpressionHandle> {
        let clause = clauses.next()?;
        if clause.kind != expected_kind || clause.binding.is_some() {
            return None;
        }
        let [ProofFact::Expression(term)] =
            schema_span(|span| program.proof_facts.span(span), clause.facts)?.as_array()?
        else {
            return None;
        };
        exprs.expression_is_valid(*term).then_some(*term)
    };
    let exact_binary = |term: ExpressionHandle, expected: BinaryOperator| {
        let ExpressionNode::Binary(binary) = exprs.expression(term) else {
            return None;
        };
        (binary.operator == expected
            && binary.policy == numerics::arithmetic::ArithmeticDomain::Exact
            && !binary.negation
            && exprs.expression_is_valid(binary.left)
            && exprs.expression_is_valid(binary.right))
        .then_some((binary.left, binary.right))
    };
    let is_expr_name = |term: ExpressionHandle, expected: SymbolHandle| {
        !exprs.names_reserved_result(term)
            && matches!(exprs.expression(term), ExpressionNode::Name(name) if name.symbol == expected)
    };
    let is_param_length = |term: ExpressionHandle, expected: SymbolHandle| {
        matches!(
            exprs.expression(term),
            ExpressionNode::Member(member)
                if member.selection == MemberSelection::CollectionMeasure(CollectionMeasure::Length)
                    && exprs.expression_is_valid(member.receiver)
                    && is_expr_name(member.receiver, expected)
        )
    };
    let is_result_length = |term: ExpressionHandle| {
        matches!(
            exprs.expression(term),
            ExpressionNode::Member(member)
                if member.selection == MemberSelection::CollectionMeasure(CollectionMeasure::Length)
                    && exprs.expression_is_valid(member.receiver)
                    && exprs.names_reserved_result(member.receiver)
        )
    };
    let is_zero = |term: ExpressionHandle| matches!(exprs.expression(term), ExpressionNode::Integer(value) if value.value_u64() == Some(0));

    let contracts_ok = match primitive {
        CollectionPrimitive::Read
        | CollectionPrimitive::Borrow
        | CollectionPrimitive::BorrowMut
        | CollectionPrimitive::Write => {
            let items = formals[0].symbol;
            let index = formals[1].symbol;
            next_expr(&mut clauses, SignatureContractKind::Requires)
                .and_then(|term| exact_binary(term, BinaryOperator::Less))
                .is_some_and(|(left, right)| {
                    is_expr_name(left, index) && is_param_length(right, items)
                })
        }
        CollectionPrimitive::Range | CollectionPrimitive::RangeMut => {
            let items = formals[0].symbol;
            let start = formals[1].symbol;
            let end = formals[2].symbol;
            let requires_ok = next_expr(&mut clauses, SignatureContractKind::Requires)
                .and_then(|term| exact_binary(term, BinaryOperator::And))
                .is_some_and(|(lhs, rhs)| {
                    exact_binary(lhs, BinaryOperator::LessOrEqual)
                        .is_some_and(|(a, b)| is_expr_name(a, start) && is_expr_name(b, end))
                        && exact_binary(rhs, BinaryOperator::LessOrEqual)
                            .is_some_and(|(a, b)| is_expr_name(a, end) && is_param_length(b, items))
                });
            let ensures_ok = next_expr(&mut clauses, SignatureContractKind::Ensures)
                .and_then(|term| exact_binary(term, BinaryOperator::Equal))
                .is_some_and(|(lhs, rhs)| {
                    is_result_length(lhs)
                        && exact_binary(rhs, BinaryOperator::Subtract)
                            .is_some_and(|(a, b)| is_expr_name(a, end) && is_expr_name(b, start))
                });
            requires_ok && ensures_ok
        }
        CollectionPrimitive::ArrayView | CollectionPrimitive::ArrayViewMut => {
            next_expr(&mut clauses, SignatureContractKind::Ensures)
                .and_then(|term| exact_binary(term, BinaryOperator::Equal))
                .is_some_and(|(lhs, rhs)| is_result_length(lhs) && is_expr_name(rhs, extent_symbol))
        }
        CollectionPrimitive::ReadArray
        | CollectionPrimitive::BorrowArray
        | CollectionPrimitive::BorrowArrayMut
        | CollectionPrimitive::WriteArray => {
            let index = formals[1].symbol;
            next_expr(&mut clauses, SignatureContractKind::Requires)
                .and_then(|term| exact_binary(term, BinaryOperator::And))
                .is_some_and(|(lhs, rhs)| {
                    exact_binary(lhs, BinaryOperator::LessOrEqual)
                        .is_some_and(|(a, b)| is_zero(a) && is_expr_name(b, index))
                        && exact_binary(rhs, BinaryOperator::Less).is_some_and(|(a, b)| {
                            is_expr_name(a, index) && is_expr_name(b, extent_symbol)
                        })
                })
        }
    };
    contracts_ok && clauses.next().is_none()
}

fn scalar_bit_header(
    program: &TypedTrees,
    machine: &Machine,
    primitive: ScalarBitPrimitive,
) -> bool {
    use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
    let Some(entry) = pure_runtime_entry(program, machine, 0, 0) else {
        return false;
    };
    let Some(formals) = schema_span(|span| program.state_parameters.span(span), entry.parameters)
    else {
        return false;
    };
    if formals.len() != 1 {
        return false;
    }
    let expected_atom = match primitive {
        ScalarBitPrimitive::TrailingZerosU64
        | ScalarBitPrimitive::LeadingZerosU64
        | ScalarBitPrimitive::SwapBytesU64 => symbols::BuiltinTypeAtom::U64,
        ScalarBitPrimitive::TrailingZerosU32
        | ScalarBitPrimitive::LeadingZerosU32
        | ScalarBitPrimitive::SwapBytesU32 => {
            symbols::BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::unsigned(32))
        }
    };
    let table = &program.type_reference_table;
    let is_expected = |reference: TypeReferenceHandle| {
        table.contains_type_reference(reference)
            && matches!(
                table.type_reference(reference),
                TypeReferenceNode::Named { symbol, .. }
                    if program.symbols.builtin_type_atom(*symbol) == Some(expected_atom)
            )
    };
    is_expected(formals[0].type_reference) && is_expected(entry.return_type)
}

fn byte_word_access_header(
    program: &TypedTrees,
    machine: &Machine,
    primitive: language_core::sealed_intrinsics::ByteWordAccessPrimitive,
) -> bool {
    use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
    use language_core::ReferenceAccess;
    use language_core::sealed_intrinsics::ByteWordAccessPrimitive;
    let Some(entry) = public_runtime_entry(program, machine, None) else {
        return false;
    };
    if !machine.type_parameters.is_empty()
        || machine.lifetime_parameters.len() != 1
        || machine.service_reach_row != crate::source_tables::ServiceReachRowTable::EMPTY_ROW
        || !matches!(
            &machine.termination_plan.interface,
            source_declarations::TerminationInterface::Published(
                source_declarations::TerminationGuarantee::Terminates { premises }
            ) if premises.is_empty()
        )
    {
        return false;
    }
    let Some(formals) = schema_span(|span| program.state_parameters.span(span), entry.parameters)
    else {
        return false;
    };
    let (is_store, expected_access, word_atom) = match primitive {
        ByteWordAccessPrimitive::LoadU32Le => (
            false,
            ReferenceAccess::Shared,
            symbols::BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::unsigned(
                32,
            )),
        ),
        ByteWordAccessPrimitive::LoadU64Le => (
            false,
            ReferenceAccess::Shared,
            symbols::BuiltinTypeAtom::U64,
        ),
        ByteWordAccessPrimitive::StoreU32Le => (
            true,
            ReferenceAccess::Mutable,
            symbols::BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::unsigned(
                32,
            )),
        ),
        ByteWordAccessPrimitive::StoreU64Le => (
            true,
            ReferenceAccess::Mutable,
            symbols::BuiltinTypeAtom::U64,
        ),
    };
    let expected_arity = if is_store { 3 } else { 2 };
    if formals.len() != expected_arity
        || formals.iter().enumerate().any(|(position, formal)| {
            let expected_mutable = position == 0 && expected_access == ReferenceAccess::Mutable;
            formal.is_const
                || formal.is_mutable != expected_mutable
                || formal.relevance != language_core::BindingRelevance::Relevant
        })
    {
        return false;
    }
    let table = &program.type_reference_table;
    let is_builtin = |reference: TypeReferenceHandle, atom| {
        table.contains_type_reference(reference)
            && matches!(
                table.type_reference(reference),
                TypeReferenceNode::Named { symbol, .. }
                    if program.symbols.builtin_type_atom(*symbol) == Some(atom)
            )
    };
    let is_unit = |reference: TypeReferenceHandle| {
        !reference.is_valid()
            || (table.contains_type_reference(reference)
                && matches!(table.type_reference(reference), TypeReferenceNode::Unit))
    };
    if !table.contains_type_reference(formals[0].type_reference) {
        return false;
    }
    let TypeReferenceNode::Reference {
        referee,
        access,
        lifetime: Some(_),
    } = table.type_reference(formals[0].type_reference)
    else {
        return false;
    };
    if *access != expected_access || !table.contains_type_reference(*referee) {
        return false;
    }
    let TypeReferenceNode::Slice { element_type } = table.type_reference(*referee) else {
        return false;
    };
    if !is_builtin(*element_type, symbols::BuiltinTypeAtom::U8)
        || !is_builtin(formals[1].type_reference, symbols::BuiltinTypeAtom::U64)
    {
        return false;
    }
    if is_store {
        is_builtin(formals[2].type_reference, word_atom) && is_unit(entry.return_type)
    } else {
        is_builtin(entry.return_type, word_atom)
    }
}

fn cpu_supports_header(
    program: &TypedTrees,
    machine: &Machine,
    architecture: CpuFeatureArchitecture,
) -> bool {
    use crate::source_state::types::TypeReferenceNode;
    use language_core::bundled_files::BundledFile;
    let Some(entry) = pure_runtime_entry(program, machine, 0, 0) else {
        return false;
    };
    let Some([formal]) = schema_span(|span| program.state_parameters.span(span), entry.parameters)
        .and_then(|formals| formals.as_array())
    else {
        return false;
    };
    let table = &program.type_reference_table;
    if formal.is_const
        || formal.is_mutable
        || formal.relevance != language_core::BindingRelevance::Relevant
        || !table.contains_type_reference(formal.type_reference)
        || !table.contains_type_reference(entry.return_type)
    {
        return false;
    }
    let TypeReferenceNode::Named {
        symbol: feature, ..
    } = table.type_reference(formal.type_reference)
    else {
        return false;
    };
    let expected_file = match architecture {
        CpuFeatureArchitecture::X86_64 => BundledFile::CoreX86_64,
        CpuFeatureArchitecture::Aarch64 => BundledFile::CoreAarch64,
    };
    program.symbols.name(*feature) == "Feature"
        && program
            .symbols
            .symbol_source_span(*feature)
            .and_then(|span| program.symbols.bundled_core_file(span))
            == Some(expected_file)
        && matches!(
            table.type_reference(entry.return_type),
            TypeReferenceNode::Named { symbol, .. }
                if program.symbols.builtin_type_atom(*symbol) == Some(symbols::BuiltinTypeAtom::Bool)
        )
}

fn cache_memory_header(
    program: &TypedTrees,
    machine: &Machine,
    primitive: language_core::sealed_intrinsics::CpuHintPrimitive,
) -> bool {
    use crate::source_state::types::{FixedArrayLength, TypeReferenceNode};
    use language_core::ReferenceAccess;
    use language_core::sealed_intrinsics::CpuHintPrimitive::*;
    use symbols::BuiltinTypeAtom;

    let (arity, atom, lanes) = match primitive {
        StoreStreamU8x16 => (2, BuiltinTypeAtom::U8, Some(16)),
        StoreStreamF32x8 => (2, BuiltinTypeAtom::F32, Some(8)),
        PrefetchReadT0 | PrefetchReadNta => (1, BuiltinTypeAtom::U8, None),
        CpuPause => (0, BuiltinTypeAtom::U8, None),
    };
    let Some(entry) = pure_runtime_entry(program, machine, arity, 0) else {
        return false;
    };
    let table = &program.type_reference_table;
    if entry.return_type.is_valid()
        && (!table.contains_type_reference(entry.return_type)
            || !matches!(
                table.type_reference(entry.return_type),
                TypeReferenceNode::Unit
            ))
    {
        return false;
    }
    let Some(formals) = schema_span(|span| program.state_parameters.span(span), entry.parameters)
    else {
        return false;
    };
    formals.len() == arity
        && formals.iter().enumerate().all(|(index, formal)| {
            let writes = index == 0 && arity == 2;
            let expected_access = if writes {
                ReferenceAccess::Mutable
            } else {
                ReferenceAccess::Shared
            };
            if formal.is_const
                || formal.is_mutable != writes
                || formal.relevance != language_core::BindingRelevance::Relevant
                || !table.contains_type_reference(formal.type_reference)
            {
                return false;
            }
            let TypeReferenceNode::Reference {
                referee,
                access,
                lifetime: Some(_),
            } = table.type_reference(formal.type_reference)
            else {
                return false;
            };
            if *access != expected_access || !table.contains_type_reference(*referee) {
                return false;
            }
            let element = match (table.type_reference(*referee), lanes) {
                (
                    TypeReferenceNode::FixedArray {
                        element_type,
                        length: FixedArrayLength::Literal(actual),
                    },
                    Some(expected),
                ) if *actual == expected => *element_type,
                (TypeReferenceNode::Slice { element_type }, None) => *element_type,
                _ => return false,
            };
            table.contains_type_reference(element)
                && matches!(table.type_reference(element), TypeReferenceNode::Named { symbol, .. }
                if program.symbols.builtin_type_atom(*symbol) == Some(atom))
        })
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
    let u16_atom =
        symbols::BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::unsigned(16));
    let i8_atom =
        symbols::BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::signed(8));
    let u8_atom = symbols::BuiltinTypeAtom::U8;
    let u32_atom =
        symbols::BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::unsigned(32));
    let f32_atom = symbols::BuiltinTypeAtom::F32;
    let f64_atom = symbols::BuiltinTypeAtom::F64;
    let u64_atom = symbols::BuiltinTypeAtom::U64;
    let i32_atom =
        symbols::BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::signed(32));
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
    let (input, input_lanes): (_, usize) =
        match primitive {
            PackedIntegerPrimitive::ConvertF16x4ToF32x4 => (u16_atom, 4),
            PackedIntegerPrimitive::ConvertF16x8ToF32x8 => (u16_atom, 8),
            PackedIntegerPrimitive::ConvertF32x4ToF16x4 => (f32_atom, 4),
            PackedIntegerPrimitive::ConvertF32x8ToF16x8 => (f32_atom, 8),
            PackedIntegerPrimitive::WrappingAddU8x16
            | PackedIntegerPrimitive::UnpackLowBytesU8x16
            | PackedIntegerPrimitive::UnpackHighBytesU8x16
            | PackedIntegerPrimitive::UnpackLowWordsU8x16
            | PackedIntegerPrimitive::UnpackHighWordsU8x16
            | PackedIntegerPrimitive::UnpackLowDoublewordsU8x16
            | PackedIntegerPrimitive::UnpackHighDoublewordsU8x16
            | PackedIntegerPrimitive::UnpackLowQuadwordsU8x16
            | PackedIntegerPrimitive::UnpackHighQuadwordsU8x16
            | PackedIntegerPrimitive::CastU8x16ToU64x2
            | PackedIntegerPrimitive::WrappingSubU8x16
            | PackedIntegerPrimitive::MinU8x16
            | PackedIntegerPrimitive::MaxU8x16
            | PackedIntegerPrimitive::UdotU8x16ToU32x4
            | PackedIntegerPrimitive::BitXorU64x2
            | PackedIntegerPrimitive::ClmulStepU64x2
            | PackedIntegerPrimitive::ShuffleBytesU8x16
            | PackedIntegerPrimitive::TableLookup2U8x16
            | PackedIntegerPrimitive::BitOrU8x16
            | PackedIntegerPrimitive::CmpEqU8x16
            | PackedIntegerPrimitive::CmpGtI8x16
            | PackedIntegerPrimitive::BitAndU8x16
            | PackedIntegerPrimitive::BitAndNotU8x16
            | PackedIntegerPrimitive::SaturatingAddU8x16
            | PackedIntegerPrimitive::SaturatingSubU8x16
            | PackedIntegerPrimitive::SaturatingAddI8x16
            | PackedIntegerPrimitive::SaturatingSubI8x16
            | PackedIntegerPrimitive::MinI8x16
            | PackedIntegerPrimitive::MaxI8x16
            | PackedIntegerPrimitive::AvgU8x16
            | PackedIntegerPrimitive::AbsI8x16
            | PackedIntegerPrimitive::ShiftLeftBytesU8x16
            | PackedIntegerPrimitive::ShiftRightBytesU8x16
            | PackedIntegerPrimitive::AlignRightBytesU8x16
            | PackedIntegerPrimitive::WidenAddLowU8x16ToI16x8
            | PackedIntegerPrimitive::WidenAddHighU8x16ToI16x8
            | PackedIntegerPrimitive::WidenU8x16ToI16x16
            | PackedIntegerPrimitive::MovemaskU8x16
            | PackedIntegerPrimitive::LoadLeU32x4
            | PackedIntegerPrimitive::LoadLeI16x8
            | PackedIntegerPrimitive::LoadLeU16x8
            | PackedIntegerPrimitive::LoadLeI32x4
            | PackedIntegerPrimitive::LoadLeF32x4
            | PackedIntegerPrimitive::LoadLeF64x2
            | PackedIntegerPrimitive::ReduceAddU8x16
            | PackedIntegerPrimitive::ReduceMinU8x16
            | PackedIntegerPrimitive::ReduceMaxU8x16
            | PackedIntegerPrimitive::UdotAddU8x16ToU32x4
            | PackedIntegerPrimitive::ConcatPairU8x16ToU8x32 => (u8_atom, 16),
            PackedIntegerPrimitive::ConcatU8x8
            | PackedIntegerPrimitive::AvgU8x8
            | PackedIntegerPrimitive::WidenAddU8x8ToI16x8
            | PackedIntegerPrimitive::WidenMulU8x8ToU16x8
            | PackedIntegerPrimitive::WidenMulAddU8x8ToU16x8
            | PackedIntegerPrimitive::WidenU8x8ToI32x8 => (u8_atom, 8),
            PackedIntegerPrimitive::Deinterleave3U8x16
            | PackedIntegerPrimitive::Interleave3U8x16 => (u8_atom, 48),
            PackedIntegerPrimitive::Deinterleave4U8x16
            | PackedIntegerPrimitive::Interleave4U8x16 => (u8_atom, 64),
            PackedIntegerPrimitive::Interleave4U8x8 => (u8_atom, 32),
            PackedIntegerPrimitive::WrappingAddU32x4
            | PackedIntegerPrimitive::ShiftLeftU32x4
            | PackedIntegerPrimitive::ShiftRightLogicalU32x4
            | PackedIntegerPrimitive::ShuffleU32x4
            | PackedIntegerPrimitive::BitAndU32x4
            | PackedIntegerPrimitive::BitAndNotU32x4
            | PackedIntegerPrimitive::BitXorU32x4
            | PackedIntegerPrimitive::BitOrU32x4
            | PackedIntegerPrimitive::UnpackLowDoublewordsU32x4
            | PackedIntegerPrimitive::UnpackHighDoublewordsU32x4
            | PackedIntegerPrimitive::UnpackLowQuadwordsU32x4
            | PackedIntegerPrimitive::UnpackHighQuadwordsU32x4
            | PackedIntegerPrimitive::CmpEqU32x4
            | PackedIntegerPrimitive::WrappingSubU32x4
            | PackedIntegerPrimitive::MinU32x4
            | PackedIntegerPrimitive::MaxU32x4
            | PackedIntegerPrimitive::MovemaskU32x4
            | PackedIntegerPrimitive::ReduceMinU32x4
            | PackedIntegerPrimitive::ReduceMaxU32x4
            | PackedIntegerPrimitive::StoreLeU32x4
            | PackedIntegerPrimitive::CastU32x4ToI32x4 => (u32_atom, 4),
            PackedIntegerPrimitive::WrappingAddU64x2
            | PackedIntegerPrimitive::WrappingSubU64x2
            | PackedIntegerPrimitive::CmpEqU64x2
            | PackedIntegerPrimitive::CmpGtI64x2
            | PackedIntegerPrimitive::ShiftLeftU64x2
            | PackedIntegerPrimitive::ShiftRightLogicalU64x2
            | PackedIntegerPrimitive::MovemaskU64x2
            | PackedIntegerPrimitive::CastU64x2ToU8x16 => (u64_atom, 2),
            PackedIntegerPrimitive::AddF32x4
            | PackedIntegerPrimitive::SubF32x4
            | PackedIntegerPrimitive::MulF32x4
            | PackedIntegerPrimitive::DivF32x4
            | PackedIntegerPrimitive::MinF32x4
            | PackedIntegerPrimitive::MaxF32x4
            | PackedIntegerPrimitive::SqrtF32x4
            | PackedIntegerPrimitive::NegF32x4
            | PackedIntegerPrimitive::ConvertF32x4ToI32x4Saturating
            | PackedIntegerPrimitive::CmpEqF32x4
            | PackedIntegerPrimitive::CmpLtF32x4
            | PackedIntegerPrimitive::CmpLeF32x4
            | PackedIntegerPrimitive::FmaF32x4
            | PackedIntegerPrimitive::BitSelectF32x4
            | PackedIntegerPrimitive::ShuffleF32x4
            | PackedIntegerPrimitive::AbsF32x4
            | PackedIntegerPrimitive::HsumF32x4
            | PackedIntegerPrimitive::HminF32x4
            | PackedIntegerPrimitive::HmaxF32x4
            | PackedIntegerPrimitive::StoreLeF32x4 => (f32_atom, 4),
            PackedIntegerPrimitive::AddF64x2
            | PackedIntegerPrimitive::SubF64x2
            | PackedIntegerPrimitive::MulF64x2
            | PackedIntegerPrimitive::DivF64x2
            | PackedIntegerPrimitive::MinF64x2
            | PackedIntegerPrimitive::MaxF64x2
            | PackedIntegerPrimitive::SqrtF64x2
            | PackedIntegerPrimitive::CmpEqF64x2
            | PackedIntegerPrimitive::CmpLtF64x2
            | PackedIntegerPrimitive::CmpLeF64x2
            | PackedIntegerPrimitive::FmaF64x2
            | PackedIntegerPrimitive::AbsF64x2
            | PackedIntegerPrimitive::NegF64x2
            | PackedIntegerPrimitive::HsumF64x2
            | PackedIntegerPrimitive::HminF64x2
            | PackedIntegerPrimitive::HmaxF64x2
            | PackedIntegerPrimitive::StoreLeF64x2 => (f64_atom, 2),
            PackedIntegerPrimitive::AddF32x16
            | PackedIntegerPrimitive::MulF32x16
            | PackedIntegerPrimitive::FmaF32x16 => (f32_atom, 16),
            PackedIntegerPrimitive::AddF32x8
            | PackedIntegerPrimitive::SubF32x8
            | PackedIntegerPrimitive::MulF32x8
            | PackedIntegerPrimitive::MinF32x8
            | PackedIntegerPrimitive::MaxF32x8
            | PackedIntegerPrimitive::FmaF32x8
            | PackedIntegerPrimitive::HsumF32x8
            | PackedIntegerPrimitive::ConvertF32x8ToI32x8Saturating => (f32_atom, 8),
            PackedIntegerPrimitive::SplatF32x8 => (f32_atom, 1),
            PackedIntegerPrimitive::WrappingAddI32x4
            | PackedIntegerPrimitive::WrappingMulI32x4
            | PackedIntegerPrimitive::WrappingSubI32x4
            | PackedIntegerPrimitive::CmpGtI32x4
            | PackedIntegerPrimitive::MinI32x4
            | PackedIntegerPrimitive::MaxI32x4
            | PackedIntegerPrimitive::UnpackLowDoublewordsI32x4
            | PackedIntegerPrimitive::UnpackHighDoublewordsI32x4
            | PackedIntegerPrimitive::UnpackLowQuadwordsI32x4
            | PackedIntegerPrimitive::UnpackHighQuadwordsI32x4
            | PackedIntegerPrimitive::PackI32x4PairToI16x8Saturating
            | PackedIntegerPrimitive::ShiftRightI32x4
            | PackedIntegerPrimitive::RoundingShiftRightI32x4
            | PackedIntegerPrimitive::AbsI32x4
            | PackedIntegerPrimitive::ConvertI32x4ToF32x4
            | PackedIntegerPrimitive::NarrowI32x4ToI16x4Saturating
            | PackedIntegerPrimitive::BitAndI32x4
            | PackedIntegerPrimitive::BitAndNotI32x4
            | PackedIntegerPrimitive::BitOrI32x4
            | PackedIntegerPrimitive::BitXorI32x4
            | PackedIntegerPrimitive::ShiftLeftI32x4
            | PackedIntegerPrimitive::ShiftRightLogicalI32x4
            | PackedIntegerPrimitive::ReduceAddI32x4
            | PackedIntegerPrimitive::ReduceMinI32x4
            | PackedIntegerPrimitive::ReduceMaxI32x4
            | PackedIntegerPrimitive::StoreLeI32x4
            | PackedIntegerPrimitive::CastI32x4ToU32x4 => (i32_atom, 4),
            PackedIntegerPrimitive::BitAndU16x8
            | PackedIntegerPrimitive::BitAndNotU16x8
            | PackedIntegerPrimitive::BitOrU16x8
            | PackedIntegerPrimitive::BitXorU16x8
            | PackedIntegerPrimitive::CmpGeU16x8
            | PackedIntegerPrimitive::CmpGtU16x8
            | PackedIntegerPrimitive::SubHalvingU16x8
            | PackedIntegerPrimitive::ShiftLanesU16x8
            | PackedIntegerPrimitive::ReduceMinU16x8
            | PackedIntegerPrimitive::ReduceMaxU16x8
            | PackedIntegerPrimitive::StoreLeU16x8
            | PackedIntegerPrimitive::CastU16x8ToI16x8
            | PackedIntegerPrimitive::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating => {
                (u16_atom, 8)
            }
            PackedIntegerPrimitive::BitAndI8x16
            | PackedIntegerPrimitive::BitAndNotI8x16
            | PackedIntegerPrimitive::BitOrI8x16
            | PackedIntegerPrimitive::BitXorI8x16
            | PackedIntegerPrimitive::SdotAddI8x16ToI32x4 => (i8_atom, 16),
            PackedIntegerPrimitive::UsdotAddU8I8x16ToI32x4
            | PackedIntegerPrimitive::MulAddBytesU8x16I8x16SaturatingToI16x8 => (u8_atom, 16),
            PackedIntegerPrimitive::UsdotAddU8I8x64ToI32x16 => (u8_atom, 64),
            PackedIntegerPrimitive::SdotAddI8x32ToI32x8 => (i8_atom, 32),
            PackedIntegerPrimitive::UsdotAddU8I8x32ToI32x8
            | PackedIntegerPrimitive::MulAddBytesU8x32I8x32SaturatingToI16x16 => (u8_atom, 32),
            PackedIntegerPrimitive::WidenU8x8ToI16x8 => (u8_atom, 8),
            PackedIntegerPrimitive::WidenU8x4ToI16x8
            | PackedIntegerPrimitive::WidenDupU8x4ToI16x8 => (u8_atom, 4),
            PackedIntegerPrimitive::LoadI16x4ZeroExtend
            | PackedIntegerPrimitive::WidenI16x4ToI32x4
            | PackedIntegerPrimitive::BroadcastPairI16x4ToI16x16 => (i16_atom, 4),
            PackedIntegerPrimitive::WrappingAddI16x16
            | PackedIntegerPrimitive::WrappingSubI16x16
            | PackedIntegerPrimitive::WrappingMulI16x16
            | PackedIntegerPrimitive::MulHighI16x16
            | PackedIntegerPrimitive::MulHighRoundScaleI16x16
            | PackedIntegerPrimitive::MulAddWordsI16x16ToI32x8
            | PackedIntegerPrimitive::NarrowPairI16x16ToU8x32Saturating
            | PackedIntegerPrimitive::NarrowPairInLanesI16x16ToU8x32Saturating
            | PackedIntegerPrimitive::ShiftRightI16x16
            | PackedIntegerPrimitive::UnpackLowWordsInLanesI16x16
            | PackedIntegerPrimitive::UnpackHighWordsInLanesI16x16
            | PackedIntegerPrimitive::UnpackLowDoublewordsInLanesI16x16
            | PackedIntegerPrimitive::UnpackHighDoublewordsInLanesI16x16
            | PackedIntegerPrimitive::UnpackLowQuadwordsInLanesI16x16
            | PackedIntegerPrimitive::UnpackHighQuadwordsInLanesI16x16
            | PackedIntegerPrimitive::MinI16x16
            | PackedIntegerPrimitive::MaxI16x16
            | PackedIntegerPrimitive::BitOrI16x16
            | PackedIntegerPrimitive::ShiftLeftI16x16
            | PackedIntegerPrimitive::BitcastI16x16ToU8x32
            | PackedIntegerPrimitive::LowHalfI16x16
            | PackedIntegerPrimitive::HighHalfI16x16
            | PackedIntegerPrimitive::CmpGtI16x16
            | PackedIntegerPrimitive::BitAndI16x16
            | PackedIntegerPrimitive::BitAndNotI16x16
            | PackedIntegerPrimitive::AbsDiffI16x16
            | PackedIntegerPrimitive::Permute2x128I16x16 => (i16_atom, 16),
            PackedIntegerPrimitive::WrappingAddI32x8
            | PackedIntegerPrimitive::WrappingSubI32x8
            | PackedIntegerPrimitive::WrappingMulI32x8
            | PackedIntegerPrimitive::PackI32x8PairToI16x16Saturating
            | PackedIntegerPrimitive::PackI32x8PairInLanesToI16x16Saturating
            | PackedIntegerPrimitive::UnpackLowDwordsInLanesI32x8
            | PackedIntegerPrimitive::UnpackHighDwordsInLanesI32x8
            | PackedIntegerPrimitive::ShiftRightI32x8
            | PackedIntegerPrimitive::MinI32x8
            | PackedIntegerPrimitive::MaxI32x8
            | PackedIntegerPrimitive::BitAndI32x8
            | PackedIntegerPrimitive::BitOrI32x8
            | PackedIntegerPrimitive::ShiftRightLogicalI32x8
            | PackedIntegerPrimitive::PermuteVarI32x8
            | PackedIntegerPrimitive::BitcastI32x8ToU8x32
            | PackedIntegerPrimitive::LowHalfI32x8
            | PackedIntegerPrimitive::HighHalfI32x8
            | PackedIntegerPrimitive::ConvertI32x8ToF32x8 => (i32_atom, 8),
            PackedIntegerPrimitive::WrappingAddU8x32
            | PackedIntegerPrimitive::WrappingSubU8x32
            | PackedIntegerPrimitive::BitXorU8x32
            | PackedIntegerPrimitive::BitAndU8x32
            | PackedIntegerPrimitive::BitOrU8x32
            | PackedIntegerPrimitive::MinU8x32
            | PackedIntegerPrimitive::ShuffleBytesU8x32
            | PackedIntegerPrimitive::MaxU8x32
            | PackedIntegerPrimitive::EqualU8x32
            | PackedIntegerPrimitive::WidenLowInLanesU8x32ToI16x16
            | PackedIntegerPrimitive::WidenHighInLanesU8x32ToI16x16
            | PackedIntegerPrimitive::LowHalfU8x32
            | PackedIntegerPrimitive::HighHalfU8x32
            | PackedIntegerPrimitive::UnpackLowBytesInLanesU8x32
            | PackedIntegerPrimitive::UnpackHighBytesInLanesU8x32
            | PackedIntegerPrimitive::UnpackLowWordsInLanesU8x32
            | PackedIntegerPrimitive::UnpackHighWordsInLanesU8x32
            | PackedIntegerPrimitive::LoadLeI32x8
            | PackedIntegerPrimitive::AlignRightBytesU8x32 => (u8_atom, 32),
            _ => (i16_atom, 8),
        };
    let (result, result_lanes): (_, usize) =
        match primitive {
            PackedIntegerPrimitive::ConvertF16x4ToF32x4 => (f32_atom, 4),
            PackedIntegerPrimitive::ConvertF16x8ToF32x8 => (f32_atom, 8),
            PackedIntegerPrimitive::ConvertF32x4ToF16x4 => (u16_atom, 4),
            PackedIntegerPrimitive::ConvertF32x8ToF16x8 => (u16_atom, 8),
            PackedIntegerPrimitive::WrappingAddU8x16
            | PackedIntegerPrimitive::UnpackLowBytesU8x16
            | PackedIntegerPrimitive::UnpackHighBytesU8x16
            | PackedIntegerPrimitive::UnpackLowWordsU8x16
            | PackedIntegerPrimitive::UnpackHighWordsU8x16
            | PackedIntegerPrimitive::UnpackLowDoublewordsU8x16
            | PackedIntegerPrimitive::UnpackHighDoublewordsU8x16
            | PackedIntegerPrimitive::UnpackLowQuadwordsU8x16
            | PackedIntegerPrimitive::UnpackHighQuadwordsU8x16
            | PackedIntegerPrimitive::CastU64x2ToU8x16
            | PackedIntegerPrimitive::WrappingSubU8x16
            | PackedIntegerPrimitive::MinU8x16
            | PackedIntegerPrimitive::MaxU8x16
            | PackedIntegerPrimitive::BitXorU64x2
            | PackedIntegerPrimitive::ClmulStepU64x2
            | PackedIntegerPrimitive::ShuffleBytesU8x16
            | PackedIntegerPrimitive::TableLookup2U8x16
            | PackedIntegerPrimitive::BitOrU8x16
            | PackedIntegerPrimitive::CmpEqU8x16
            | PackedIntegerPrimitive::CmpGtI8x16
            | PackedIntegerPrimitive::BitAndU8x16
            | PackedIntegerPrimitive::BitAndNotU8x16
            | PackedIntegerPrimitive::SaturatingAddU8x16
            | PackedIntegerPrimitive::SaturatingSubU8x16
            | PackedIntegerPrimitive::SaturatingAddI8x16
            | PackedIntegerPrimitive::SaturatingSubI8x16
            | PackedIntegerPrimitive::MinI8x16
            | PackedIntegerPrimitive::MaxI8x16
            | PackedIntegerPrimitive::AvgU8x16
            | PackedIntegerPrimitive::AbsI8x16
            | PackedIntegerPrimitive::ShiftLeftBytesU8x16
            | PackedIntegerPrimitive::ShiftRightBytesU8x16
            | PackedIntegerPrimitive::AlignRightBytesU8x16
            | PackedIntegerPrimitive::ConcatU8x8
            | PackedIntegerPrimitive::NarrowPairI16x8ToU8x16Saturating
            | PackedIntegerPrimitive::StoreLeI16x8
            | PackedIntegerPrimitive::StoreLeU16x8
            | PackedIntegerPrimitive::StoreLeI32x4
            | PackedIntegerPrimitive::StoreLeU32x4
            | PackedIntegerPrimitive::StoreLeF32x4
            | PackedIntegerPrimitive::StoreLeF64x2
            | PackedIntegerPrimitive::LowHalfU8x32
            | PackedIntegerPrimitive::HighHalfU8x32 => (u8_atom, 16),
            PackedIntegerPrimitive::MovemaskU8x16
            | PackedIntegerPrimitive::MovemaskU32x4
            | PackedIntegerPrimitive::MovemaskU64x2
            | PackedIntegerPrimitive::ReduceAddU8x16
            | PackedIntegerPrimitive::ReduceMinU8x16
            | PackedIntegerPrimitive::ReduceMaxU8x16
            | PackedIntegerPrimitive::ReduceAddI16x8
            | PackedIntegerPrimitive::ReduceMinI16x8
            | PackedIntegerPrimitive::ReduceMaxI16x8
            | PackedIntegerPrimitive::ReduceMinU16x8
            | PackedIntegerPrimitive::ReduceMaxU16x8
            | PackedIntegerPrimitive::ReduceAddI32x4
            | PackedIntegerPrimitive::ReduceMinI32x4
            | PackedIntegerPrimitive::ReduceMaxI32x4
            | PackedIntegerPrimitive::ReduceMinU32x4
            | PackedIntegerPrimitive::ReduceMaxU32x4 => (u32_atom, 1),
            PackedIntegerPrimitive::Deinterleave3U8x16
            | PackedIntegerPrimitive::Interleave3U8x16 => (u8_atom, 48),
            PackedIntegerPrimitive::Deinterleave4U8x16
            | PackedIntegerPrimitive::Interleave4U8x16 => (u8_atom, 64),
            PackedIntegerPrimitive::Interleave4U8x8
            | PackedIntegerPrimitive::NarrowPairI16x16ToU8x32Saturating
            | PackedIntegerPrimitive::NarrowPairInLanesI16x16ToU8x32Saturating
            | PackedIntegerPrimitive::WrappingAddU8x32
            | PackedIntegerPrimitive::WrappingSubU8x32
            | PackedIntegerPrimitive::BitXorU8x32
            | PackedIntegerPrimitive::BitAndU8x32
            | PackedIntegerPrimitive::BitOrU8x32
            | PackedIntegerPrimitive::MinU8x32
            | PackedIntegerPrimitive::ShuffleBytesU8x32
            | PackedIntegerPrimitive::MaxU8x32
            | PackedIntegerPrimitive::EqualU8x32
            | PackedIntegerPrimitive::ConcatPairU8x16ToU8x32
            | PackedIntegerPrimitive::UnpackLowBytesInLanesU8x32
            | PackedIntegerPrimitive::UnpackHighBytesInLanesU8x32
            | PackedIntegerPrimitive::UnpackLowWordsInLanesU8x32
            | PackedIntegerPrimitive::UnpackHighWordsInLanesU8x32
            | PackedIntegerPrimitive::BitcastI32x8ToU8x32
            | PackedIntegerPrimitive::BitcastI16x16ToU8x32
            | PackedIntegerPrimitive::AlignRightBytesU8x32 => (u8_atom, 32),
            PackedIntegerPrimitive::WrappingAddU32x4
            | PackedIntegerPrimitive::UdotU8x16ToU32x4
            | PackedIntegerPrimitive::UdotAddU8x16ToU32x4
            | PackedIntegerPrimitive::LoadLeU32x4
            | PackedIntegerPrimitive::ShiftLeftU32x4
            | PackedIntegerPrimitive::ShiftRightLogicalU32x4
            | PackedIntegerPrimitive::ShuffleU32x4
            | PackedIntegerPrimitive::BitAndU32x4
            | PackedIntegerPrimitive::BitAndNotU32x4
            | PackedIntegerPrimitive::BitXorU32x4
            | PackedIntegerPrimitive::BitOrU32x4
            | PackedIntegerPrimitive::UnpackLowDoublewordsU32x4
            | PackedIntegerPrimitive::UnpackHighDoublewordsU32x4
            | PackedIntegerPrimitive::UnpackLowQuadwordsU32x4
            | PackedIntegerPrimitive::UnpackHighQuadwordsU32x4
            | PackedIntegerPrimitive::CmpEqU32x4
            | PackedIntegerPrimitive::CmpEqF32x4
            | PackedIntegerPrimitive::CmpLtF32x4
            | PackedIntegerPrimitive::CmpLeF32x4
            | PackedIntegerPrimitive::WrappingSubU32x4
            | PackedIntegerPrimitive::MinU32x4
            | PackedIntegerPrimitive::MaxU32x4
            | PackedIntegerPrimitive::CastI32x4ToU32x4 => (u32_atom, 4),
            PackedIntegerPrimitive::WrappingAddU64x2
            | PackedIntegerPrimitive::WrappingSubU64x2
            | PackedIntegerPrimitive::CmpEqU64x2
            | PackedIntegerPrimitive::CmpGtI64x2
            | PackedIntegerPrimitive::CmpEqF64x2
            | PackedIntegerPrimitive::CmpLtF64x2
            | PackedIntegerPrimitive::CmpLeF64x2
            | PackedIntegerPrimitive::ShiftLeftU64x2
            | PackedIntegerPrimitive::ShiftRightLogicalU64x2
            | PackedIntegerPrimitive::CastU8x16ToU64x2 => (u64_atom, 2),
            PackedIntegerPrimitive::AddF32x4
            | PackedIntegerPrimitive::SubF32x4
            | PackedIntegerPrimitive::MulF32x4
            | PackedIntegerPrimitive::DivF32x4
            | PackedIntegerPrimitive::MinF32x4
            | PackedIntegerPrimitive::MaxF32x4
            | PackedIntegerPrimitive::SqrtF32x4
            | PackedIntegerPrimitive::NegF32x4
            | PackedIntegerPrimitive::ConvertI32x4ToF32x4
            | PackedIntegerPrimitive::FmaF32x4
            | PackedIntegerPrimitive::BitSelectF32x4
            | PackedIntegerPrimitive::ShuffleF32x4
            | PackedIntegerPrimitive::AbsF32x4
            | PackedIntegerPrimitive::LoadLeF32x4 => (f32_atom, 4),
            PackedIntegerPrimitive::AddF64x2
            | PackedIntegerPrimitive::SubF64x2
            | PackedIntegerPrimitive::MulF64x2
            | PackedIntegerPrimitive::DivF64x2
            | PackedIntegerPrimitive::MinF64x2
            | PackedIntegerPrimitive::MaxF64x2
            | PackedIntegerPrimitive::SqrtF64x2
            | PackedIntegerPrimitive::FmaF64x2
            | PackedIntegerPrimitive::AbsF64x2
            | PackedIntegerPrimitive::NegF64x2
            | PackedIntegerPrimitive::LoadLeF64x2 => (f64_atom, 2),
            PackedIntegerPrimitive::AddF32x16
            | PackedIntegerPrimitive::MulF32x16
            | PackedIntegerPrimitive::FmaF32x16 => (f32_atom, 16),
            PackedIntegerPrimitive::AddF32x8
            | PackedIntegerPrimitive::SubF32x8
            | PackedIntegerPrimitive::MulF32x8
            | PackedIntegerPrimitive::MinF32x8
            | PackedIntegerPrimitive::MaxF32x8
            | PackedIntegerPrimitive::FmaF32x8
            | PackedIntegerPrimitive::SplatF32x8
            | PackedIntegerPrimitive::ConvertI32x8ToF32x8 => (f32_atom, 8),
            PackedIntegerPrimitive::HsumF32x8
            | PackedIntegerPrimitive::HsumF32x4
            | PackedIntegerPrimitive::HminF32x4
            | PackedIntegerPrimitive::HmaxF32x4 => (f32_atom, 1),
            PackedIntegerPrimitive::HsumF64x2
            | PackedIntegerPrimitive::HminF64x2
            | PackedIntegerPrimitive::HmaxF64x2 => (f64_atom, 1),
            PackedIntegerPrimitive::WrappingAddI16x16
            | PackedIntegerPrimitive::WrappingSubI16x16
            | PackedIntegerPrimitive::WrappingMulI16x16
            | PackedIntegerPrimitive::MulHighI16x16
            | PackedIntegerPrimitive::MulHighRoundScaleI16x16
            | PackedIntegerPrimitive::PackI32x8PairToI16x16Saturating
            | PackedIntegerPrimitive::PackI32x8PairInLanesToI16x16Saturating
            | PackedIntegerPrimitive::UnpackLowWordsInLanesI16x16
            | PackedIntegerPrimitive::UnpackHighWordsInLanesI16x16
            | PackedIntegerPrimitive::UnpackLowDoublewordsInLanesI16x16
            | PackedIntegerPrimitive::UnpackHighDoublewordsInLanesI16x16
            | PackedIntegerPrimitive::UnpackLowQuadwordsInLanesI16x16
            | PackedIntegerPrimitive::UnpackHighQuadwordsInLanesI16x16
            | PackedIntegerPrimitive::ShiftRightI16x16
            | PackedIntegerPrimitive::WidenU8x16ToI16x16
            | PackedIntegerPrimitive::BroadcastPairI16x4ToI16x16
            | PackedIntegerPrimitive::WidenLowInLanesU8x32ToI16x16
            | PackedIntegerPrimitive::WidenHighInLanesU8x32ToI16x16
            | PackedIntegerPrimitive::MinI16x16
            | PackedIntegerPrimitive::MaxI16x16
            | PackedIntegerPrimitive::BitOrI16x16
            | PackedIntegerPrimitive::ShiftLeftI16x16
            | PackedIntegerPrimitive::CmpGtI16x16
            | PackedIntegerPrimitive::BitAndI16x16
            | PackedIntegerPrimitive::BitAndNotI16x16
            | PackedIntegerPrimitive::AbsDiffI16x16
            | PackedIntegerPrimitive::ConcatPairI16x8ToI16x16
            | PackedIntegerPrimitive::MulAddBytesU8x32I8x32SaturatingToI16x16
            | PackedIntegerPrimitive::Permute2x128I16x16 => (i16_atom, 16),
            PackedIntegerPrimitive::MulAddWordsI16x16ToI32x8
            | PackedIntegerPrimitive::WrappingAddI32x8
            | PackedIntegerPrimitive::WrappingSubI32x8
            | PackedIntegerPrimitive::WrappingMulI32x8
            | PackedIntegerPrimitive::UnpackLowDwordsInLanesI32x8
            | PackedIntegerPrimitive::UnpackHighDwordsInLanesI32x8
            | PackedIntegerPrimitive::ShiftRightI32x8
            | PackedIntegerPrimitive::WidenI16x8ToI32x8
            | PackedIntegerPrimitive::WidenU8x8ToI32x8
            | PackedIntegerPrimitive::MinI32x8
            | PackedIntegerPrimitive::MaxI32x8
            | PackedIntegerPrimitive::BitAndI32x8
            | PackedIntegerPrimitive::BitOrI32x8
            | PackedIntegerPrimitive::ShiftRightLogicalI32x8
            | PackedIntegerPrimitive::PermuteVarI32x8
            | PackedIntegerPrimitive::LoadLeI32x8
            | PackedIntegerPrimitive::ConvertF32x8ToI32x8Saturating => (i32_atom, 8),
            PackedIntegerPrimitive::WrappingAddI32x4
            | PackedIntegerPrimitive::WrappingMulI32x4
            | PackedIntegerPrimitive::WrappingSubI32x4
            | PackedIntegerPrimitive::CmpGtI32x4
            | PackedIntegerPrimitive::MinI32x4
            | PackedIntegerPrimitive::MaxI32x4
            | PackedIntegerPrimitive::UnpackLowDoublewordsI32x4
            | PackedIntegerPrimitive::UnpackHighDoublewordsI32x4
            | PackedIntegerPrimitive::UnpackLowQuadwordsI32x4
            | PackedIntegerPrimitive::UnpackHighQuadwordsI32x4
            | PackedIntegerPrimitive::MulAddWordsToI32x4
            | PackedIntegerPrimitive::ShiftRightI32x4
            | PackedIntegerPrimitive::RoundingShiftRightI32x4
            | PackedIntegerPrimitive::WidenI16x4ToI32x4
            | PackedIntegerPrimitive::WidenLowI16x8ToI32x4
            | PackedIntegerPrimitive::WidenHighI16x8ToI32x4
            | PackedIntegerPrimitive::AbsI32x4
            | PackedIntegerPrimitive::ConvertF32x4ToI32x4Saturating
            | PackedIntegerPrimitive::BitAndI32x4
            | PackedIntegerPrimitive::BitAndNotI32x4
            | PackedIntegerPrimitive::BitOrI32x4
            | PackedIntegerPrimitive::BitXorI32x4
            | PackedIntegerPrimitive::ShiftLeftI32x4
            | PackedIntegerPrimitive::ShiftRightLogicalI32x4
            | PackedIntegerPrimitive::LoadLeI32x4
            | PackedIntegerPrimitive::CastU32x4ToI32x4
            | PackedIntegerPrimitive::SdotAddI8x16ToI32x4
            | PackedIntegerPrimitive::UsdotAddU8I8x16ToI32x4
            | PackedIntegerPrimitive::LowHalfI32x8
            | PackedIntegerPrimitive::HighHalfI32x8 => (i32_atom, 4),
            PackedIntegerPrimitive::SdotAddI8x32ToI32x8
            | PackedIntegerPrimitive::UsdotAddU8I8x32ToI32x8 => (i32_atom, 8),
            PackedIntegerPrimitive::UsdotAddU8I8x64ToI32x16 => (i32_atom, 16),
            PackedIntegerPrimitive::BitAndU16x8
            | PackedIntegerPrimitive::BitAndNotU16x8
            | PackedIntegerPrimitive::BitOrU16x8
            | PackedIntegerPrimitive::BitXorU16x8
            | PackedIntegerPrimitive::CmpGeU16x8
            | PackedIntegerPrimitive::CmpGtU16x8
            | PackedIntegerPrimitive::SubHalvingU16x8
            | PackedIntegerPrimitive::ShiftLanesU16x8
            | PackedIntegerPrimitive::LoadLeU16x8
            | PackedIntegerPrimitive::CastI16x8ToU16x8
            | PackedIntegerPrimitive::WidenMulU8x8ToU16x8
            | PackedIntegerPrimitive::WidenMulAddU8x8ToU16x8 => (u16_atom, 8),
            PackedIntegerPrimitive::BitAndI8x16
            | PackedIntegerPrimitive::BitAndNotI8x16
            | PackedIntegerPrimitive::BitOrI8x16
            | PackedIntegerPrimitive::BitXorI8x16 => (i8_atom, 16),
            PackedIntegerPrimitive::NarrowI16x8ToU8x8Saturating
            | PackedIntegerPrimitive::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating
            | PackedIntegerPrimitive::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating
            | PackedIntegerPrimitive::AvgU8x8 => (u8_atom, 8),
            PackedIntegerPrimitive::NarrowI16x8ToU8x4Saturating => (u8_atom, 4),
            PackedIntegerPrimitive::NarrowI32x4ToI16x4Saturating => (i16_atom, 4),
            _ => (i16_atom, 8),
        };
    if !packed_immediate_contracts(program, machine, entry, primitive) {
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
            let (expected_atom, expected_lanes) = match (primitive, ordinal) {
                (PackedIntegerPrimitive::BitSelectF32x4, 0) => (u32_atom, 4),
                (PackedIntegerPrimitive::WidenMulAddU8x8ToU16x8, 2) => (u16_atom, 8),
                (PackedIntegerPrimitive::UdotAddU8x16ToU32x4, 2) => (u32_atom, 4),
                (
                    PackedIntegerPrimitive::SdotAddI8x16ToI32x4
                    | PackedIntegerPrimitive::UsdotAddU8I8x16ToI32x4,
                    2,
                ) => (i32_atom, 4),
                (
                    PackedIntegerPrimitive::UsdotAddU8I8x16ToI32x4
                    | PackedIntegerPrimitive::MulAddBytesU8x16I8x16SaturatingToI16x8,
                    1,
                ) => (i8_atom, 16),
                (
                    PackedIntegerPrimitive::SdotAddI8x32ToI32x8
                    | PackedIntegerPrimitive::UsdotAddU8I8x32ToI32x8,
                    2,
                ) => (i32_atom, 8),
                (
                    PackedIntegerPrimitive::UsdotAddU8I8x32ToI32x8
                    | PackedIntegerPrimitive::MulAddBytesU8x32I8x32SaturatingToI16x16,
                    1,
                ) => (i8_atom, 32),
                (PackedIntegerPrimitive::ShiftLanesU16x8, 1) => (i16_atom, 8),
                (PackedIntegerPrimitive::UsdotAddU8I8x64ToI32x16, 1) => (i8_atom, 64),
                (PackedIntegerPrimitive::UsdotAddU8I8x64ToI32x16, 2) => (i32_atom, 16),
                _ => (input, input_lanes),
            };
            lane_array(*referee, expected_atom, expected_lanes)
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
    primitive: PackedIntegerPrimitive,
) -> bool {
    use crate::source_state::expression::{BinaryOperator, ExpressionNode};
    use crate::source_state::types::TypeReferenceNode;
    let expected_limit = if matches!(
        primitive,
        PackedIntegerPrimitive::ShuffleU32x4
            | PackedIntegerPrimitive::ShuffleF32x4
            | PackedIntegerPrimitive::Permute2x128I16x16
    ) {
        256
    } else if matches!(
        primitive,
        PackedIntegerPrimitive::ShiftLeftU64x2 | PackedIntegerPrimitive::ShiftRightLogicalU64x2
    ) {
        64
    } else if matches!(
        primitive,
        PackedIntegerPrimitive::ShiftRightI32x4
            | PackedIntegerPrimitive::RoundingShiftRightI32x4
            | PackedIntegerPrimitive::ShiftLeftU32x4
            | PackedIntegerPrimitive::ShiftRightLogicalU32x4
            | PackedIntegerPrimitive::ShiftLeftI32x4
            | PackedIntegerPrimitive::ShiftRightLogicalI32x4
            | PackedIntegerPrimitive::ShiftRightI32x8
            | PackedIntegerPrimitive::ShiftRightLogicalI32x8
    ) {
        32
    } else if matches!(
        primitive,
        PackedIntegerPrimitive::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating
            | PackedIntegerPrimitive::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating
    ) {
        9
    } else {
        16
    };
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
            || !matches!(table.expression(lt.right), ExpressionNode::Integer(limit) if limit.value_u64() == Some(expected_limit))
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
        suspend_modality: _,
        block_modality: _,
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
    if let Some(elision) = &elision {
        elision.enter_result();
    }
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
    let result = if !entry.return_type.is_valid() {
        normalize_type_reference(program, entry.return_type, &context)
    } else {
        type_identity(entry.return_type)?
    };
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
                SignatureContractKind::Crashes { cause, modality } => {
                    atom(Tag::Crash, &format!("{cause:?}:{modality:?}"))
                }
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
        kind.program
            .data_type_parameters
            .mutate_handle(kind.extent, |parameter| {
                parameter.kind = TypeParameterKind::Type;
            });
        assert_ne!(Some(&original), kind.text().as_ref());
        let mut bound = Fixture::ordinary();
        bound
            .program
            .data_type_parameters
            .mutate_handle(bound.element, |parameter| {
                parameter.bounds.multiplicity = language_core::Multiplicity::Unrestricted;
            });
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
        {
            let mut machine = first.program.machine_mut(0);
            let TerminationInterface::Published(TerminationGuarantee::Terminates { premises }) =
                &mut machine.termination_plan.interface
            else {
                unreachable!()
            };
            premises[0]
                .subject
                .projections
                .push(SymbolHandle::invalid());
        }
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
            .mutate_handle(binder.extent, |parameter| {
                parameter.kind = TypeParameterKind::Implementation;
            });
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
        let refusal = fixture
            .program
            .compiler_primitive_schema(fixture.program.machines()[0].symbol)
            .unwrap_err();
        assert_eq!(
            refusal.refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                TypingRefusalKind::SealedCompilerPrimitiveInvalid
            ))
        );
    }
}
