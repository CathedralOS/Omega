// Provides canonical domain-separated BLAKE3 digest encodings for structural paths, sum layouts, port effects, boundary settlements, ABI placements, relocations, and evidence gaps.

pub(crate) use crate::NormalizedForeignCallbackRelocation;
use crate::digest_encoder::DomainDigestEncoder;
use crate::physical::NativePhysicalEvidenceGapSubject;
use machine_code::{BoundaryExecutionRecord, PortEffectRecord};
use native_object::{RelocationOrigin, relocation_kind_tag};
use semantic_vocabulary::{IntegerSign, ScalarType};
use target::NativeTarget;
use target_vocabulary::{
    BoundaryRealization, CallSiteOwner, CompilerBuiltinExecution, CompletionClaimSource,
};

pub(crate) trait DigestLe {
    fn write_le(self, digest: &mut DomainDigestEncoder);
}

macro_rules! impl_digest_le {
    ($($ty:ty),* $(,)?) => {
        $(
            impl DigestLe for $ty {
                #[inline]
                fn write_le(self, digest: &mut DomainDigestEncoder) {
                    digest.raw(&self.to_le_bytes());
                }
            }
        )*
    };
}

impl_digest_le!(u16, u32, u64, i32, i64, u128, i128);

pub(crate) trait DigestEncoderExt {
    fn le(&mut self, value: impl DigestLe);
    fn slice<T>(&mut self, items: &[T], hash_item: impl FnMut(&mut DomainDigestEncoder, &T));
    fn optional<T>(
        &mut self,
        value: Option<T>,
        hash_value: impl FnOnce(&mut DomainDigestEncoder, T),
    );
}

impl DigestEncoderExt for DomainDigestEncoder {
    #[inline]
    fn le(&mut self, value: impl DigestLe) {
        value.write_le(self);
    }

    #[inline]
    fn slice<T>(&mut self, items: &[T], mut hash_item: impl FnMut(&mut DomainDigestEncoder, &T)) {
        self.len(items.len());
        for item in items {
            hash_item(self, item);
        }
    }

    #[inline]
    fn optional<T>(
        &mut self,
        value: Option<T>,
        hash_value: impl FnOnce(&mut DomainDigestEncoder, T),
    ) {
        match value {
            None => self.byte(0),
            Some(inner) => {
                self.byte(1);
                hash_value(self, inner);
            }
        }
    }
}

pub(crate) fn hash_structural_path(
    digest: &mut DomainDigestEncoder,
    path: &[terminal_psi::StructuralPathSegment],
) {
    digest.slice(path, |digest, segment| match segment {
        terminal_psi::StructuralPathSegment::AllElements => digest.byte(10),
        terminal_psi::StructuralPathSegment::RepresentationView {
            structural_type,
            stored_scalar,
        } => {
            digest.byte(8);
            digest.le(structural_type.get());
            digest.optional(*stored_scalar, hash_scalar_type);
        }
        terminal_psi::StructuralPathSegment::Case(case) => {
            digest.byte(7);
            digest.le(case.get());
        }
        terminal_psi::StructuralPathSegment::Referent => digest.byte(3),
        terminal_psi::StructuralPathSegment::FixedRange { start, end } => {
            digest.byte(4);
            digest.le(*start);
            digest.le(*end);
        }
        terminal_psi::StructuralPathSegment::Field(identity) => {
            digest.byte(1);
            digest.le(identity.0);
        }
        terminal_psi::StructuralPathSegment::FixedIndex(index) => {
            digest.byte(2);
            digest.le(*index);
        }
        terminal_psi::StructuralPathSegment::RuntimeIndex { index, obligation } => {
            digest.byte(5);
            digest.le(index.get());
            digest.le(obligation.get());
        }
    });
}

pub(crate) fn hash_sum_layout(
    digest: &mut DomainDigestEncoder,
    layout: &calling_conventions::ConventionalSumLayout,
) {
    hash_integer_shape(digest, layout.shape);
    digest.byte(match layout.discriminant {
        calling_conventions::SumDiscriminantEncoding::Tagged
            if layout.case_tag_values.is_some() =>
        {
            2
        }
        calling_conventions::SumDiscriminantEncoding::Tagged => 0,
        calling_conventions::SumDiscriminantEncoding::ZeroSentinel => 1,
    });
    if let Some(tags) = &layout.case_tag_values {
        digest.slice(tags, |digest, tag| digest.u64(*tag));
    }
    digest.le(layout.tag_byte_offset);
    hash_integer_shape(digest, layout.tag_shape);
    hash_packed_fields(digest, &layout.common_fields);
    digest.le(layout.payload_byte_offset);
    digest.slice(&layout.cases, |digest, case| {
        hash_packed_fields(digest, &case.fields);
    });
}

fn hash_packed_fields(
    digest: &mut DomainDigestEncoder,
    fields: &[calling_conventions::PackedFieldLayout],
) {
    digest.slice(fields, |digest, field| {
        digest.le(field.byte_offset);
        hash_integer_shape(digest, field.shape);
    });
}

fn hash_integer_shape(digest: &mut DomainDigestEncoder, shape: calling_conventions::ValueShape) {
    debug_assert_eq!(shape.class, calling_conventions::ValueClass::Integer);
    digest.byte(1);
    digest.le(shape.byte_size);
    digest.le(shape.alignment);
}

pub(crate) fn hash_port_effect_record(digest: &mut DomainDigestEncoder, effect: &PortEffectRecord) {
    digest.le(effect.psi_operation.get());
    digest.le(effect.service.get());
    digest.le(effect.port);
    digest.byte(effect.value);
    digest.len(effect.operation_ordinal);
    digest.len(effect.code_offset);
    digest.len(effect.byte_count);
}

pub(crate) fn hash_boundary_settlement_record(
    digest: &mut DomainDigestEncoder,
    settlement: &machine_code::BoundarySettlementRecord,
) -> Result<(), &'static str> {
    hash_invocation_site(digest, settlement.invocation_site);
    digest.le(settlement.boundary.get());
    match settlement.execution {
        BoundaryExecutionRecord::NativeBinding(native) => {
            digest.byte(3);
            digest.raw(&native.receipt());
            digest.raw(&native.contract());
            digest.raw(&native.calling());
        }
        BoundaryExecutionRecord::AdmittedProvider(record) => {
            digest.byte(1);
            hash_provider_execution_record(digest, &record);
        }
        BoundaryExecutionRecord::CompilerBuiltin(execution) => {
            digest.byte(2);
            digest.byte(compiler_builtin_execution_tag(execution));
            if matches!(
                execution,
                CompilerBuiltinExecution::FixedActivation(_)
                    | CompilerBuiltinExecution::AccessorScalarAccess { .. }
                    | CompilerBuiltinExecution::AccessLifecycle { .. }
                    | CompilerBuiltinExecution::StaticInterrupt { .. }
            ) {
                let mut bytes = Vec::with_capacity(32);
                target_vocabulary::identity::encode_boundary_execution_identity(
                    &mut bytes,
                    target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(execution),
                );
                digest.raw(&bytes);
            }
        }
    }
    hash_boundary_realization(digest, &settlement.realization);
    digest.slice(&settlement.scalar_arguments, |digest, argument| {
        digest.le(argument.source_value.get());
        hash_scalar_type(digest, argument.scalar_type);
        hash_integer_value(digest, argument.immediate);
        hash_machine_register(digest, argument.destination);
    });
    digest.slice(&settlement.runtime_scalar_arguments, |digest, argument| {
        digest.le(argument.parameter_index);
        hash_internal_scalar_argument_source(digest, &argument.source);
        hash_value_placement(digest, &argument.placement);
        digest.len(argument.code_offset);
        digest.len(argument.byte_count);
    });
    digest.slice(&settlement.arguments, hash_structural_argument);
    digest.len(settlement.byte_sequence_arguments.len());
    for custody in settlement.byte_sequence_arguments.iter() {
        hash_structural_argument(digest, &custody.argument);
        digest.le(custody.literal_operation.get());
        let declaration = terminal_codec::encode_structural_type_declaration(
            &custody.structural_type,
        )
        .map_err(|_| "installed D41 byte-sequence declaration cannot be encoded canonically")?;
        digest.bytes(&declaration);
        digest.bytes(&custody.bytes);
        digest.len(custody.code_offset);
        digest.len(custody.code_byte_count);
        digest.len(custody.data_offset);
        digest.len(custody.data_byte_count);
    }
    digest.slice(&settlement.completion_claim_sources, hash_claim_source);
    digest.slice(&settlement.completion_receipts, |digest, receipt| {
        digest.le(receipt.claim.get());
        digest.le(receipt.argument_index);
        hash_structural_path(digest, &receipt.path);
    });
    digest.slice(
        &settlement.completion_provider_custody,
        |digest, binding| {
            hash_claim_source(digest, &binding.source);
            digest.le(binding.receipt.claim.get());
            digest.le(binding.receipt.argument_index);
            hash_provider_execution_record(digest, &binding.provider_execution);
        },
    );
    hash_boundary_result_record(digest, &settlement.native_result)?;
    digest.len(settlement.operation_ordinal);
    digest.len(settlement.code_offset);
    digest.len(settlement.byte_count);
    Ok(())
}

// @Volatile: tag values must remain collision-free across variants and match `tag_tests.rs`.
const fn compiler_builtin_execution_tag(execution: CompilerBuiltinExecution) -> u8 {
    match execution {
        CompilerBuiltinExecution::StaticInterrupt { .. } => 254,
        CompilerBuiltinExecution::AccessLifecycle { .. } => 253,
        CompilerBuiltinExecution::FixedActivation(_) => 248,
        CompilerBuiltinExecution::CoreResident(_) => 239,
        CompilerBuiltinExecution::CoreResidentPinnedFieldMut => 240,
        CompilerBuiltinExecution::CoreEach(_) => 238,
        CompilerBuiltinExecution::AccessorScalarAccess { .. } => 250,
        CompilerBuiltinExecution::ProgramImageRetainedSuffixStart => 251,
        CompilerBuiltinExecution::HostedExitProcessI32 => 1,
        CompilerBuiltinExecution::HostedWriteByteI32 => 3,
        CompilerBuiltinExecution::WasmMemoryGrow => 241,
        CompilerBuiltinExecution::WasmAtomicWait32 => 242,
        CompilerBuiltinExecution::WasmAtomicWait64 => 243,
        CompilerBuiltinExecution::WasmAtomicNotify => 244,
        CompilerBuiltinExecution::AlphaConsoleReadByte => 245,
        CompilerBuiltinExecution::AlphaConsoleWriteByte => 246,
        CompilerBuiltinExecution::NearestIeeeFloatArithmetic { operation, format } => {
            4 + 2 * float_arithmetic_tag(operation) + float_format_tag(format)
        }
    }
}

const fn float_arithmetic_tag(operation: target_vocabulary::IeeeFloatArithmeticOperation) -> u8 {
    operation.ordinal()
}

const fn float_format_tag(format: semantic_vocabulary::IeeeFloatFormat) -> u8 {
    match format {
        semantic_vocabulary::IeeeFloatFormat::Binary32 => 0,
        semantic_vocabulary::IeeeFloatFormat::Binary64 => 1,
    }
}

fn hash_boundary_realization(digest: &mut DomainDigestEncoder, realization: &BoundaryRealization) {
    match realization {
        BoundaryRealization::StaticInterrupt {
            boundary,
            operation,
        } => {
            // Tag 12 is retired; this matches the target-vocabulary encoder.
            digest.byte(13);
            digest.le(boundary.get());
            digest.byte(operation.code());
        }
        BoundaryRealization::AccessLifecycle { boundary } => {
            digest.byte(11);
            digest.le(boundary.get());
        }
        BoundaryRealization::CoreResident(operation) => {
            digest.byte(20);
            digest.byte(*operation as u8);
        }
        BoundaryRealization::CoreResidentPinnedFieldMut { owner, field } => {
            digest.byte(21);
            digest.le(owner.get());
            digest.le(field.get());
        }
        BoundaryRealization::CoreEach(operation) => {
            digest.byte(22);
            digest.byte(*operation as u8);
        }
        BoundaryRealization::ProgramImageRetainedSuffixStart => digest.byte(10),
        BoundaryRealization::WasmIntrinsic => digest.byte(17),
        BoundaryRealization::AlphaConsoleReadByte => digest.byte(18),
        BoundaryRealization::AlphaConsoleWriteByte => digest.byte(19),
        BoundaryRealization::AccessorScalarAccess(access) => {
            digest.byte(9);
            digest.raw(&access.contract);
            let mut bytes = Vec::new();
            target_vocabulary::identity::encode_accessor_scalar_demand(&mut bytes, access.demand);
            digest.raw(&bytes);
        }
        BoundaryRealization::MetadataOnlyPort(realization) => {
            digest.byte(1);
            digest.le(realization.effect_operation.get());
            digest.le(realization.service.get());
            digest.le(realization.port);
            digest.byte(realization.value);
        }
        BoundaryRealization::DirectPortReadU8(realization) => {
            digest.byte(2);
            digest.le(realization.service.get());
            digest.le(realization.port);
        }
        BoundaryRealization::LinuxWriteLine(_) => digest.byte(3),
        BoundaryRealization::ClaimCompletionOnly(_) => digest.byte(4),
        BoundaryRealization::HostedExitProcessI32(_) => digest.byte(5),
        BoundaryRealization::HostedWriteByteI32(_) => digest.byte(7),
        BoundaryRealization::NearestIeeeFloatArithmetic(realization) => {
            digest.byte(8);
            digest.byte(float_arithmetic_tag(realization.operation));
            digest.byte(float_format_tag(realization.format));
            if let Some(provider) = realization.x86_scalar_fma {
                digest.raw(&provider.identity());
            }
        }
    }
}

fn hash_boundary_result_record(
    digest: &mut DomainDigestEncoder,
    result: &machine_code::BoundaryResultRecord,
) -> Result<(), &'static str> {
    match result {
        machine_code::BoundaryResultRecord::Unit => digest.byte(0),
        machine_code::BoundaryResultRecord::Scalar(result) => {
            digest.byte(1);
            digest.le(result.value.get());
            hash_scalar_type(digest, result.scalar_type);
            hash_value_placement(digest, &result.placement);
            digest.le(result.return_edge.get());
        }
        machine_code::BoundaryResultRecord::Structural(result) => {
            digest.byte(2);
            hash_boundary_structural_result(digest, result).map_err(
                |_| "boundary structural result declaration cannot be encoded canonically",
            )?;
        }
    }
    Ok(())
}

pub(super) fn hash_boundary_structural_result(
    digest: &mut DomainDigestEncoder,
    result: &machine_code::BoundaryStructuralResultRecord,
) -> Result<(), terminal_codec::CodecError> {
    digest.le(result.defining_operation.get());
    digest.le(result.result.place.get());
    digest.le(result.result.structural_type.get());
    digest.byte(structural_multiplicity_tag(result.result.multiplicity));
    hash_qualifications(
        digest,
        &result.result.qualifications,
        &result.result.projected_qualifications,
    );
    digest.slice(&result.result.claims, |digest, claim| {
        digest.le(claim.claim.get());
        hash_structural_path(digest, &claim.path);
    });
    let declaration = terminal_codec::encode_structural_type_declaration(&result.declaration)?;
    digest.bytes(&declaration);
    hash_sum_layout(digest, &result.layout);
    digest.le(result.home_byte_offset);
    Ok(())
}

fn hash_scalar_type(digest: &mut DomainDigestEncoder, scalar_type: ScalarType) {
    match scalar_type {
        ScalarType::Callable(contract) => {
            digest.byte(4);
            digest.le(contract.get());
        }
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE) => digest.byte(1),
        ScalarType::BooleanBits(width) => {
            digest.byte(5);
            digest.le(width.bits());
        }
        ScalarType::Integer(integer) => {
            digest.byte(2);
            digest.byte(match integer.sign() {
                IntegerSign::Signed => 1,
                IntegerSign::Unsigned => 2,
            });
            integer.write_width_identity(|part| digest.raw(part));
            digest.byte(match integer.carrier() {
                semantic_vocabulary::IntegerCarrier::Fixed => 1,
                semantic_vocabulary::IntegerCarrier::Address => 2,
                semantic_vocabulary::IntegerCarrier::Unbounded => 3,
            });
        }
        ScalarType::IeeeFloat(format) => {
            digest.byte(3);
            digest.byte(match format {
                semantic_vocabulary::IeeeFloatFormat::Binary32 => 1,
                semantic_vocabulary::IeeeFloatFormat::Binary64 => 2,
            });
        }
    }
}

fn hash_integer_value(digest: &mut DomainDigestEncoder, value: semantic_vocabulary::IntegerValue) {
    match value {
        semantic_vocabulary::IntegerValue::Signed(value) => {
            digest.byte(1);
            digest.le(value);
        }
        semantic_vocabulary::IntegerValue::Unsigned(value) => {
            digest.byte(2);
            digest.le(value);
        }
    }
}

fn hash_machine_register(
    digest: &mut DomainDigestEncoder,
    register: calling_conventions::MachineRegister,
) {
    use calling_conventions::MachineRegister;
    let (tag, indexed) = match register {
        MachineRegister::X86Rax => (1, None),
        MachineRegister::X86Rcx => (2, None),
        MachineRegister::X86Rdx => (3, None),
        MachineRegister::X86Rbx => (4, None),
        MachineRegister::X86Rsp => (5, None),
        MachineRegister::X86Rbp => (6, None),
        MachineRegister::X86Rsi => (7, None),
        MachineRegister::X86Rdi => (8, None),
        MachineRegister::X86R8 => (9, None),
        MachineRegister::X86R9 => (10, None),
        MachineRegister::X86R10 => (11, None),
        MachineRegister::X86R11 => (12, None),
        MachineRegister::X86R12 => (13, None),
        MachineRegister::X86R13 => (14, None),
        MachineRegister::X86R14 => (15, None),
        MachineRegister::X86R15 => (16, None),
        MachineRegister::X86Xmm(index) => (17, Some(index)),
        MachineRegister::Aarch64X(index) => (18, Some(index)),
        MachineRegister::Aarch64V(index) => (19, Some(index)),
        MachineRegister::Alpha(index) => (20, Some(index)),
        MachineRegister::RiscvX(index) => (21, Some(index)),
        MachineRegister::RiscvF(index) => (22, Some(index)),
    };
    digest.byte(tag);
    if let Some(index) = indexed {
        digest.byte(index);
    }
}

fn hash_value_placement(
    digest: &mut DomainDigestEncoder,
    placement: &calling_conventions::ValuePlacement,
) {
    hash_value_shape(digest, placement.shape);
    digest.slice(&placement.locations, |digest, location| match location {
        calling_conventions::ValueLocation::Register {
            register,
            value_byte_offset,
            byte_size,
        } => {
            digest.byte(1);
            hash_machine_register(digest, *register);
            digest.le(*value_byte_offset);
            digest.le(*byte_size);
        }
        calling_conventions::ValueLocation::Stack {
            stack_byte_offset,
            value_byte_offset,
            byte_size,
            alignment,
        } => {
            digest.byte(2);
            digest.le(*stack_byte_offset);
            digest.le(*value_byte_offset);
            digest.le(*byte_size);
            digest.le(*alignment);
        }
        calling_conventions::ValueLocation::Indirect {
            pointer,
            copy_stack_byte_offset,
            byte_size,
            alignment,
        } => {
            digest.byte(3);
            match pointer {
                calling_conventions::IndirectPointerLocation::Register(register) => {
                    digest.byte(1);
                    hash_machine_register(digest, *register);
                }
                calling_conventions::IndirectPointerLocation::Stack {
                    stack_byte_offset,
                    alignment,
                } => {
                    digest.byte(2);
                    digest.le(*stack_byte_offset);
                    digest.le(*alignment);
                }
            }
            digest.optional(*copy_stack_byte_offset, |digest, offset| digest.le(offset));
            digest.le(*byte_size);
            digest.le(*alignment);
        }
    });
}

fn hash_value_shape(digest: &mut DomainDigestEncoder, shape: calling_conventions::ValueShape) {
    match shape.class {
        calling_conventions::ValueClass::Integer => digest.byte(1),
        calling_conventions::ValueClass::IntegerAggregate => digest.byte(7),
        calling_conventions::ValueClass::Float => digest.byte(2),
        calling_conventions::ValueClass::Vector128 => digest.byte(8),
        calling_conventions::ValueClass::BorrowedReference => digest.byte(3),
        calling_conventions::ValueClass::BorrowedScalarReference => digest.byte(6),
        calling_conventions::ValueClass::HomogeneousFloatAggregate { members } => {
            digest.byte(4);
            digest.byte(members);
        }
        calling_conventions::ValueClass::SystemVAggregate { first, second } => {
            digest.byte(5);
            for class in [first, second] {
                digest.byte(match class {
                    calling_conventions::SystemVEightbyteClass::Integer => 1,
                    calling_conventions::SystemVEightbyteClass::Sse => 2,
                });
            }
        }
    }
    digest.le(shape.byte_size);
    digest.le(shape.alignment);
}

pub(crate) fn hash_structural_argument(
    digest: &mut DomainDigestEncoder,
    argument: &terminal_psi::StructuralArgument,
) {
    digest.le(argument.place.get());
    digest.byte(structural_access_tag(argument.access));
    hash_structural_path(digest, &argument.path);
}

pub(crate) fn hash_structural_parameter_declaration(
    digest: &mut DomainDigestEncoder,
    parameter: &terminal_psi::StructuralParameterDeclaration,
) {
    digest.le(parameter.place.get());
    digest.le(parameter.position);
    digest.le(parameter.structural_type.get());
    digest.byte(structural_multiplicity_tag(parameter.multiplicity));
    digest.byte(structural_access_tag(parameter.access));
    hash_qualifications(
        digest,
        &parameter.qualifications,
        &parameter.projected_qualifications,
    );
}

fn structural_multiplicity_tag(multiplicity: terminal_psi::StructuralMultiplicity) -> u8 {
    match multiplicity {
        terminal_psi::StructuralMultiplicity::Unrestricted => 1,
        terminal_psi::StructuralMultiplicity::Affine => 2,
        terminal_psi::StructuralMultiplicity::Linear => 3,
    }
}

fn structural_access_tag(access: terminal_psi::StructuralAccess) -> u8 {
    match access {
        terminal_psi::StructuralAccess::Owned => 1,
        terminal_psi::StructuralAccess::SharedBorrow => 2,
        terminal_psi::StructuralAccess::MutableBorrow => 3,
        terminal_psi::StructuralAccess::WriteOnlyBorrow => 4,
    }
}

fn hash_qualifications(
    digest: &mut DomainDigestEncoder,
    qualifications: &[semantic_vocabulary::StructuralDomainId],
    projected: &[terminal_psi::StructuralPathQualification],
) {
    digest.slice(qualifications, |digest, domain| digest.le(domain.get()));
    digest.slice(projected, |digest, qualification| {
        hash_structural_path(digest, &qualification.path);
        digest.le(qualification.domain.get());
    });
}

pub(super) fn hash_claim_source(digest: &mut DomainDigestEncoder, source: &CompletionClaimSource) {
    digest.le(source.claim.get());
    digest.optional(source.entry.as_ref(), |digest, entry| {
        digest.le(entry.claim.get());
        digest.le(entry.input.get());
        hash_structural_path(digest, &entry.path);
    });
    digest.optional(source.content.as_ref(), |digest, content| {
        digest.le(content.claim.get());
        digest.byte(match content.input.version {
            semantic_vocabulary::ContentPlaceVersion::Entry => 1,
            semantic_vocabulary::ContentPlaceVersion::Current => 2,
        });
        digest.le(content.input.root.get());
        digest.slice(&content.input.segments, |digest, segment| match segment {
            semantic_vocabulary::ContentPlaceSegment::Case(identity) => {
                digest.byte(1);
                digest.string(identity);
            }
            semantic_vocabulary::ContentPlaceSegment::Field(identity) => {
                digest.byte(2);
                digest.string(identity);
            }
            semantic_vocabulary::ContentPlaceSegment::FixedIndex(index) => {
                digest.byte(3);
                digest.le(*index);
            }
        });
        digest.slice(&content.projections, |digest, projection| {
            digest.le(projection.projection.domain.get());
            digest.le(projection.projection.projection_report_fingerprint);
            digest.byte(match projection.algebra.kind {
                semantic_vocabulary::ContentAlgebraKind::IntervalSet => 1,
                semantic_vocabulary::ContentAlgebraKind::Quantity => 2,
            });
            digest.string(&projection.algebra.parameter);
        });
    });
}

pub(super) fn hash_internal_scalar_argument_source(
    digest: &mut DomainDigestEncoder,
    source: &machine_code::InternalUnitScalarArgumentSourceRecord,
) {
    match source {
        machine_code::InternalUnitScalarArgumentSourceRecord::SelectedProcessExit {
            source_value,
            instruction,
            ..
        } => {
            digest.byte(6);
            digest.le(source_value.get());
            digest.le(instruction.0);
        }
        machine_code::InternalUnitScalarArgumentSourceRecord::SelectedCall {
            source_value,
            instruction,
            ..
        } => {
            digest.byte(5);
            digest.le(source_value.get());
            digest.le(instruction.0);
        }
        machine_code::InternalUnitScalarArgumentSourceRecord::SelectedBoundary {
            source_value,
            instruction,
            scratch_byte_offset,
            ..
        } => {
            digest.byte(4);
            digest.le(source_value.get());
            digest.le(instruction.0);
            digest.le(*scratch_byte_offset);
        }
        machine_code::InternalUnitScalarArgumentSourceRecord::Parameter {
            parameter_index,
            source_value,
            ..
        } => {
            digest.byte(0);
            digest.le(*parameter_index);
            digest.le(source_value.get());
        }
        machine_code::InternalUnitScalarArgumentSourceRecord::IntegerImmediate {
            defining_operation,
            source_value,
            value,
            ..
        } => {
            digest.byte(1);
            digest.le(defining_operation.get());
            digest.le(source_value.get());
            match value {
                semantic_vocabulary::IntegerValue::Signed(value) => digest.le(*value),
                semantic_vocabulary::IntegerValue::Unsigned(value) => digest.le(*value),
            }
        }
        machine_code::InternalUnitScalarArgumentSourceRecord::BooleanImmediate {
            defining_operation,
            source_value,
            value,
            definition_ordinal,
        } => {
            digest.byte(3);
            digest.le(defining_operation.get());
            digest.le(source_value.get());
            digest.bool(*value);
            digest.u64(
                u64::try_from(*definition_ordinal)
                    .expect("validated definition ordinal is u64-representable"),
            );
        }
        machine_code::InternalUnitScalarArgumentSourceRecord::Home(home) => {
            digest.byte(2);
            digest.le(home.defining_operation.get());
            digest.le(home.source_value.get());
            digest.le(home.byte_offset);
        }
    }
}

pub(crate) fn hash_target(digest: &mut DomainDigestEncoder, target: NativeTarget) {
    digest.raw(&target.wire_identity_bytes());
}

pub(crate) fn hash_object_symbol(
    digest: &mut DomainDigestEncoder,
    symbol: native_object::ObjectSymbolHandle,
) {
    digest.bool(symbol.is_valid());
    digest.u64(u64::from(symbol.arena_index()));
    digest.u64(u64::from(symbol.generation()));
}

pub(crate) fn hash_machine_function_identity(
    digest: &mut DomainDigestEncoder,
    identity: function_identity::MachineFunctionIdentity,
) {
    digest.raw(&identity.to_bytes());
}

pub(crate) fn hash_callback_relocation(
    digest: &mut DomainDigestEncoder,
    relocation: NormalizedForeignCallbackRelocation,
) {
    hash_object_symbol(digest, relocation.object_symbol());
    hash_relocation_origin(digest, relocation.origin());
    digest.len(relocation.offset());
    digest.len(relocation.byte_width());
    digest.le(relocation.addend());
    digest.byte(relocation_kind_tag(relocation.kind()));
}

pub(crate) fn hash_relocation_origin(digest: &mut DomainDigestEncoder, origin: RelocationOrigin) {
    hash_object_symbol(digest, origin.symbol_handle());
    let (tag, coordinate) = match origin {
        RelocationOrigin::Instruction {
            selected_instruction_index,
            ..
        } => (1, u64::from(selected_instruction_index)),
        RelocationOrigin::SemanticOperation {
            operation_identity, ..
        } => (2, operation_identity),
        RelocationOrigin::SemanticEdge { edge_identity, .. } => (3, edge_identity),
        RelocationOrigin::Materialization { .. } => (4, 0),
    };
    digest.byte(tag);
    digest.u64(coordinate);
}

pub(crate) fn hash_call_site_owner(digest: &mut DomainDigestEncoder, owner: &CallSiteOwner) {
    match owner {
        CallSiteOwner::Operation(operation) => {
            digest.byte(1);
            digest.le(operation.get());
            digest.u32(0);
        }
        CallSiteOwner::InvokeNoNormal(edge) => {
            digest.byte(4);
            digest.le(edge.get());
            digest.u32(0);
        }
        CallSiteOwner::ExternalCompletion(edge) => {
            digest.byte(3);
            digest.le(edge.get());
            digest.u32(0);
        }
        CallSiteOwner::Installation { operation, role } => {
            digest.byte(5);
            digest.le(operation.get());
            digest.byte(match role {
                target_vocabulary::InstallationCallRole::Validate => 0,
                target_vocabulary::InstallationCallRole::Work => 1,
            });
        }
        CallSiteOwner::CleanupAction {
            edge,
            action_ordinal,
        } => {
            digest.byte(2);
            digest.le(edge.get());
            digest.le(*action_ordinal);
        }
    }
}

pub(crate) fn physical_evidence_gap_identity(
    subject: &NativePhysicalEvidenceGapSubject,
) -> [u8; 32] {
    let mut digest = DomainDigestEncoder::new(b"omega.native-physical-evidence-gap.blake3.v1\0");
    match subject {
        NativePhysicalEvidenceGapSubject::UncoveredPrivateFunction { function } => {
            digest.byte(8);
            hash_machine_function_identity(&mut digest, *function);
        }
        NativePhysicalEvidenceGapSubject::ForeignCallSiteOwner { machine, owner } => {
            digest.byte(2);
            digest.le(machine.get());
            hash_call_site_owner(&mut digest, owner);
        }
        NativePhysicalEvidenceGapSubject::UnsupportedSettlementRealization { occurrence } => {
            digest.byte(3);
            digest.raw(&occurrence.identity().bytes());
        }
        NativePhysicalEvidenceGapSubject::UnsupportedNormalizedForeignCall { occurrence } => {
            digest.byte(4);
            digest.raw(&occurrence.identity().bytes());
        }
        NativePhysicalEvidenceGapSubject::UnrealizedBoundaryOccurrence { occurrence } => {
            digest.byte(5);
            digest.raw(&occurrence.identity().bytes());
        }
        NativePhysicalEvidenceGapSubject::UnsupportedOperatorSpan { occurrence } => {
            digest.byte(6);
            digest.raw(&occurrence.identity().bytes());
        }
        NativePhysicalEvidenceGapSubject::UnownedPortEffect {
            machine,
            psi_operation,
            service,
            port,
            value,
            operation_ordinal,
            code_offset,
            byte_count,
        } => {
            digest.byte(7);
            digest.le(machine.get());
            hash_port_effect_record(
                &mut digest,
                &PortEffectRecord {
                    psi_operation: *psi_operation,
                    service: *service,
                    port: *port,
                    value: *value,
                    operation_ordinal: *operation_ordinal,
                    code_offset: *code_offset,
                    byte_count: *byte_count,
                },
            );
        }
    }
    digest.finish()
}

#[cfg(test)]
mod width_tests;

#[cfg(test)]
mod tag_tests;

/// Hashes the selected normalized-foreign mechanism. Import and Component
/// mechanisms return their same-stack contribution so each caller can append
/// the contribution fields its own identity covers.
pub(crate) fn hash_normalized_foreign_mechanism<'a>(
    digest: &mut DomainDigestEncoder,
    mechanism: &'a target_vocabulary::NormalizedForeignCallMechanism,
) -> Option<&'a provider_stack_contribution::AdmittedSameStackContribution> {
    use target_vocabulary::NormalizedForeignCallMechanism as Mechanism;
    match mechanism {
        Mechanism::FixedActivation(call) => {
            digest.byte(7);
            let mut action = Vec::new();
            call.encode(&mut action);
            digest.bytes(&action);
            None
        }
        Mechanism::CompilerImport {
            import,
            requirement_identity,
            selected_plan,
        } => {
            digest.byte(6);
            digest.byte(import.tag());
            digest.raw(selected_plan);
            digest.string(requirement_identity);
            None
        }
        Mechanism::BuildImport {
            stack,
            locator,
            receipt,
            requirement_identity,
        } => {
            digest.byte(5);
            digest.raw(&locator.identity_digest().as_bytes());
            digest.raw(&stack.commitment());
            digest.raw(receipt);
            digest.string(requirement_identity);
            None
        }
        Mechanism::Table {
            target,
            byte_offset,
            table_operand,
            dispatch_only,
            source,
        } => {
            digest.byte(3);
            digest.string(target.target_name());
            digest.le(*byte_offset);
            digest.le(*table_operand);
            digest.bool(*dispatch_only);
            digest.raw(&source.commitment());
            None
        }
        Mechanism::Import {
            locator,
            same_stack_contribution,
        } => {
            digest.byte(1);
            digest.raw(&locator.identity_digest().as_bytes());
            Some(same_stack_contribution)
        }
        Mechanism::Component {
            locator,
            provider,
            candidate,
            application_commitment,
            same_stack_contribution,
        } => {
            digest.byte(4);
            digest.raw(locator.identity_digest());
            digest.le(provider.vocabulary_marker.get());
            digest.raw(provider.program_fingerprint.as_bytes());
            digest.le(candidate.get());
            digest.raw(application_commitment);
            Some(same_stack_contribution)
        }
        Mechanism::SystemCall(kernel) => {
            digest.byte(2);
            digest.string(kernel.target.target_name());
            digest.le(kernel.number);
            match kernel.execution {
                target_vocabulary::NormalizedForeignExecution::ProviderPlan {
                    report,
                    commitment,
                } => {
                    digest.byte(0);
                    digest.le(report);
                    digest.raw(&commitment);
                }
                target_vocabulary::NormalizedForeignExecution::NativeBinding(binding) => {
                    digest.byte(1);
                    digest.raw(&binding);
                }
            }
            digest.string(&kernel.requirement_identity);
            None
        }
    }
}

/// Hashes the five provider report coordinates in their canonical order.
pub(crate) fn hash_provider_execution_record(
    digest: &mut DomainDigestEncoder,
    record: &machine_code::ProviderExecutionRecord,
) {
    for coordinate in [
        record.provider_plan_report_identity,
        record.provider_execution_report_identity,
        record.provider_execution_report_fingerprint,
        record.normalized_root_report_identity,
        record.boundary_contract_report_fingerprint,
    ] {
        digest.u64(coordinate);
    }
}

pub(crate) fn hash_invocation_site(
    digest: &mut DomainDigestEncoder,
    site: semantic_vocabulary::InvocationSite,
) {
    match site {
        semantic_vocabulary::InvocationSite::Operation(operation) => {
            digest.byte(0);
            digest.le(operation.get());
        }
        semantic_vocabulary::InvocationSite::ExternalCompletion(edge) => {
            digest.byte(1);
            digest.le(edge.get());
        }
        semantic_vocabulary::InvocationSite::InvokeNoNormal(edge) => {
            digest.byte(2);
            digest.le(edge.get());
        }
        semantic_vocabulary::InvocationSite::Cleanup {
            edge,
            action_ordinal,
        } => {
            digest.byte(3);
            digest.le(edge.get());
            digest.le(action_ordinal);
        }
    }
}
