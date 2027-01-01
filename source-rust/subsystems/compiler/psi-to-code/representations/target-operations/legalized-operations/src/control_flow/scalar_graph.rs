// Defines the legalized scalar and Unit CFG IR (`LegalizedScalarFunction`, blocks, instructions, terminators, and operand visitors).

use super::SaturatingCarrier;
use calling_conventions::{CallPlan, ValuePlacement};
use operation_evidence::provenance::EffectLink;
use operation_evidence::provenance::OwnershipEvent;
use operation_evidence::provenance::ValueDefinitionSite;
use operation_evidence::provenance::WorkSettlement;
use operation_operands::values::ValueBinding;
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, ClosedIntegerType, ClosedScalarType, EdgeId, IntegerValue,
    MachineId, ObligationId, OperationId, PlaceId, StructuralTypeId, ValueId,
};
use target_vocabulary::TerminalPsiProvenance;
pub use target_vocabulary::{
    LegalizedNormalizedForeignCall, LegalizedRuntimeIndexOperand, LegalizedScalarArgument,
    LegalizedScalarCall, LegalizedValueDefinition,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegalizedScalarFunction {
    pub machine: MachineId,
    pub attachment: Option<StructuralTypeId>,
    pub provenance: TerminalPsiProvenance,
    pub call_plan: CallPlan,
    pub parameters: Vec<LegalizedScalarParameter>,
    pub structural: Option<crate::LegalizedStructuralContract>,
    pub entry_block: BlockId,
    pub blocks: Vec<LegalizedScalarBlock>, // Strictly increasing `BlockId` order; `block_index` relies on this.
}

impl LegalizedScalarFunction {
    pub fn block(&self, block: BlockId) -> Option<&LegalizedScalarBlock> {
        self.block_index(block).map(|index| &self.blocks[index])
    }

    // Fast-path 1-based dense `BlockId` indexing before falling back to binary
    // search when blocks are sparse or renumbered.
    pub fn block_index(&self, block: BlockId) -> Option<usize> {
        if self.blocks.is_empty() {
            return None;
        }
        let probe = block.get().saturating_sub(1) as usize;
        if self.blocks.get(probe).is_some_and(|row| row.id == block) {
            return Some(probe);
        }
        self.blocks.binary_search_by_key(&block, |row| row.id).ok()
    }
}
impl crate::LegalizedSlab {
    pub fn references_value(&self, value: ValueId) -> bool {
        self.instructions().any(|row| row.references_value(value))
            || self
                .header()
                .blocks
                .iter()
                .any(|block| block.terminator.references_value(value))
    }

    fn atomic_access_is_boolean(&self, location: &terminal_psi::StructuralArgument) -> bool {
        let Some(signature) = self.header().structural.as_ref() else {
            return false;
        };
        let Some(root) = signature
            .parameters
            .iter()
            .find(|parameter| parameter.semantic.place == location.place)
            .map(|parameter| parameter.semantic.structural_type)
            .or_else(|| {
                self.header()
                    .blocks
                    .iter()
                    .find_map(|block| block.structural_parameter(location.place))
                    .map(|parameter| parameter.structural_type)
            })
            .or_else(|| {
                self.instructions().find_map(|instruction| {
                    instruction
                        .structural_result()
                        .filter(|result| result.place == location.place)
                        .map(|result| result.structural_type)
                })
            })
        else {
            return false;
        };
        terminal_semantics::atomic_cell_type(
            signature.structural_types.iter(),
            root,
            &location.path,
        )
        .is_some_and(|cell| {
            cell.scalar_type()
                == semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )
        })
    }

    /// Visits every closed scalar type referenced in this function (parameters,
    /// block args, case payloads, instruction operands/results, and returns)
    /// so validators can verify each belongs to the accepted module.
    pub fn visit_closed_types(&self, mut visit: impl FnMut(ClosedScalarType)) {
        self.header()
            .parameters
            .iter()
            .for_each(|parameter| visit(parameter.scalar_type));
        for (index, block) in self.header().blocks.iter().enumerate() {
            block
                .parameters
                .iter()
                .for_each(|parameter| visit(parameter.scalar_type));
            for instruction in self.rows(index).iter() {
                if let Some(result) = &instruction.result {
                    visit(result.scalar_type);
                }
                match instruction.kind().as_ref() {
                    LegalizedScalarInstructionKind::AtomicAccess {
                        location,
                        scalar_type,
                        ..
                    } => {
                        // Boolean atomic cells lower to unsigned 8-bit storage,
                        // so check the structural cell type to report `Boolean`
                        // rather than `u8` to closed-type validators.
                        if scalar_type.sign() == semantic_vocabulary::IntegerSign::Unsigned
                            && scalar_type.bits() == 8
                            && self.atomic_access_is_boolean(location)
                        {
                            visit(ClosedScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            ));
                        } else {
                            visit(ClosedScalarType::Integer(*scalar_type));
                        }
                    }
                    LegalizedScalarInstructionKind::IntegerWiden {
                        source_type: scalar_type,
                        ..
                    }
                    | LegalizedScalarInstructionKind::IntegerExactCast {
                        source_type: scalar_type,
                        ..
                    } => visit(ClosedScalarType::Integer(*scalar_type)),
                    LegalizedScalarInstructionKind::ScalarRepresentationView {
                        source_type,
                        ..
                    } => visit(*source_type),
                    LegalizedScalarInstructionKind::ScalarSelect { .. }
                    | LegalizedScalarInstructionKind::ScalarClassify { .. }
                    | LegalizedScalarInstructionKind::ScalarDeclassify { .. } => {}
                    LegalizedScalarInstructionKind::Compare {
                        operand_type,
                        right_operand_type,
                        ..
                    } => {
                        visit(*operand_type);
                        visit(*right_operand_type);
                    }
                    LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
                    | LegalizedScalarInstructionKind::StaticInterrupt { .. }
                    | LegalizedScalarInstructionKind::AccessLifecycle { .. }
                    | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
                    | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
                    | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
                    | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
                    | LegalizedScalarInstructionKind::CoreResidentStore { .. }
                    | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
                    | LegalizedScalarInstructionKind::CoreResidentProject { .. }
                    | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
                    | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
                    | LegalizedScalarInstructionKind::MachineAddress { .. }
                    | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
                    | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
                    | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
                    | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
                    | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
                    | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
                    | LegalizedScalarInstructionKind::FxState { .. }
                    | LegalizedScalarInstructionKind::RegisterAccess { .. }
                    | LegalizedScalarInstructionKind::PortWrite { .. }
                    | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
                    | LegalizedScalarInstructionKind::AtomicFence { .. }
                    | LegalizedScalarInstructionKind::SelectMachine { .. }
                    | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
                    | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
                    | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
                    | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
                    | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation {
                        ..
                    }
                    | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
                    | LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
                    | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
                    | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
                    | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
                    | LegalizedScalarInstructionKind::PackedFloatTernary { .. }
                    | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
                    | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
                    | LegalizedScalarInstructionKind::EstablishRecord { .. }
                    | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
                    | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
                    | LegalizedScalarInstructionKind::EstablishCase { .. }
                    | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
                    | LegalizedScalarInstructionKind::ElementViewFixedArray { .. }
                    | LegalizedScalarInstructionKind::BorrowAt { .. }
                    | LegalizedScalarInstructionKind::UpgradeMutability { .. }
                    | LegalizedScalarInstructionKind::EstablishReference { .. }
                    | LegalizedScalarInstructionKind::ReleaseReference { .. }
                    | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                    | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                    | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
                    | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength {
                        ..
                    }
                    | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore {
                        ..
                    }
                    | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
                    | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
                    | LegalizedScalarInstructionKind::StoreStructuralField { .. }
                    | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
                    | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
                    | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
                    | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                    | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                    | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                    | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
                    | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceSubslice { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
                    | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
                    | LegalizedScalarInstructionKind::EstablishElementView { .. }
                    | LegalizedScalarInstructionKind::ElementViewWrite { .. }
                    | LegalizedScalarInstructionKind::ElementViewSubslice { .. }
                    | LegalizedScalarInstructionKind::ElementViewRead { .. }
                    | LegalizedScalarInstructionKind::ElementViewLength { .. }
                    | LegalizedScalarInstructionKind::Constant(_)
                    | LegalizedScalarInstructionKind::WideIntegerConstant { .. }
                    | LegalizedScalarInstructionKind::BooleanNot { .. }
                    | LegalizedScalarInstructionKind::Call(_)
                    | LegalizedScalarInstructionKind::BoundarySettlement(_)
                    | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
                    | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                    | LegalizedScalarInstructionKind::TrappingBinary { .. }
                    | LegalizedScalarInstructionKind::TrappingConvert { .. }
                    | LegalizedScalarInstructionKind::WrappingRemainder { .. }
                    | LegalizedScalarInstructionKind::WrappingDivide { .. }
                    | LegalizedScalarInstructionKind::WrappingAdd { .. }
                    | LegalizedScalarInstructionKind::WrappingSubtract { .. }
                    | LegalizedScalarInstructionKind::WrappingMultiply { .. }
                    | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                    | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                    | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                    | LegalizedScalarInstructionKind::ExactShiftRight { .. }
                    | LegalizedScalarInstructionKind::ExactBinary { .. }
                    | LegalizedScalarInstructionKind::BitwiseAnd { .. }
                    | LegalizedScalarInstructionKind::BitwiseOr { .. }
                    | LegalizedScalarInstructionKind::BitwiseXor { .. }
                    | LegalizedScalarInstructionKind::BitwiseNot { .. }
                    | LegalizedScalarInstructionKind::BitOp { .. } => {}
                }
            }
            match &block.terminator {
                LegalizedScalarTerminator::Return(returned)
                | LegalizedScalarTerminator::ReturnCleanup { returned, .. } => {
                    if let LegalizedScalarReturnValue::Value { scalar_type, .. } = returned.value {
                        visit(scalar_type);
                    }
                }
                LegalizedScalarTerminator::StructuralCase { cases, .. } => cases
                    .iter()
                    .flat_map(|case| case.payloads.iter())
                    .for_each(|payload| visit(payload.parameter.scalar_type)),
                LegalizedScalarTerminator::EliminateEmpty { .. }
                | LegalizedScalarTerminator::InvokeNoNormal { .. }
                | LegalizedScalarTerminator::ExternalCompletion { .. }
                | LegalizedScalarTerminator::Crash { .. }
                | LegalizedScalarTerminator::PrivilegeExit { .. }
                | LegalizedScalarTerminator::Jump { .. }
                | LegalizedScalarTerminator::Conditional { .. } => {}
            }
        }
    }
}
impl LegalizedScalarFunction {
    pub fn block_parameters(&self) -> impl Iterator<Item = &LegalizedValueDefinition> + '_ {
        self.blocks.iter().flat_map(|block| &block.parameters)
    }

    pub fn block_structural_parameters(
        &self,
    ) -> impl Iterator<Item = &terminal_psi::StructuralParameterDeclaration> + '_ {
        self.blocks
            .iter()
            .flat_map(|block| block.structural_parameters.iter())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegalizedScalarParameter {
    pub value: ValueId,
    pub scalar_type: ClosedScalarType,
    pub definition_site: ValueDefinitionSite,
    pub placement: ValuePlacement,
}

#[derive(Debug, Clone, Eq)]
pub struct LegalizedScalarBlock {
    pub id: BlockId,
    pub parameters: Vec<LegalizedValueDefinition>,
    pub structural_parameters: std::sync::Arc<[terminal_psi::StructuralParameterDeclaration]>,
    pub terminator: LegalizedScalarTerminator,
}

impl PartialEq for LegalizedScalarBlock {
    // Compare cheap lengths and `Arc::ptr_eq` before comparing parameters and terminators.
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
            && self.parameters.len() == other.parameters.len()
            && (std::sync::Arc::ptr_eq(&self.structural_parameters, &other.structural_parameters)
                || self.structural_parameters == other.structural_parameters)
            && self.parameters == other.parameters
            && self.terminator == other.terminator
    }
}

impl LegalizedScalarBlock {
    pub fn structural_parameter(
        &self,
        place: semantic_vocabulary::PlaceId,
    ) -> Option<&terminal_psi::StructuralParameterDeclaration> {
        self.structural_parameters
            .iter()
            .find(|parameter| parameter.place == place)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegalizedScalarInstruction {
    pub operation: OperationId,
    pub result: Option<LegalizedValueDefinition>,
    pub kind: LegalizedScalarInstructionKind,
    pub work: std::sync::Arc<[WorkSettlement]>,
    pub effect: EffectLink,
    pub ownership: std::sync::Arc<[OwnershipEvent]>,
}

impl LegalizedScalarInstruction {
    pub fn references_value(&self, value: ValueId) -> bool {
        self.try_visit_scalar_operands(|operand| {
            if operand == value {
                std::ops::ControlFlow::Break(())
            } else {
                std::ops::ControlFlow::Continue(())
            }
        })
        .is_break()
    }

    pub fn visit_scalar_operands(&self, mut visit: impl FnMut(ValueId)) {
        let _ = self.try_visit_scalar_operands(|operand| {
            visit(operand);
            std::ops::ControlFlow::Continue(())
        });
    }

    fn try_visit_call_operands(
        call: &LegalizedScalarCall,
        visit: &mut impl FnMut(ValueId) -> std::ops::ControlFlow<()>,
    ) -> std::ops::ControlFlow<()> {
        if let Some(selector) = call.target.selector() {
            visit(selector)?;
        }
        for argument in call.arguments.iter() {
            match argument {
                LegalizedScalarArgument::Scalar { source, .. } => visit(source.value)?,
                LegalizedScalarArgument::Structural { indices, .. } => {
                    for index in indices.iter() {
                        visit(index.operand.value)?;
                    }
                }
            }
        }
        std::ops::ControlFlow::Continue(())
    }

    fn try_visit_path_indices(
        path: &[terminal_psi::StructuralPathSegment],
        visit: &mut impl FnMut(ValueId) -> std::ops::ControlFlow<()>,
    ) -> std::ops::ControlFlow<()> {
        for segment in path {
            if let Some((index, _)) = segment.runtime_index() {
                visit(index)?;
            }
        }
        std::ops::ControlFlow::Continue(())
    }

    // Visits scalar operands in evaluation order: indexed stores and copies
    // visit index operands before the stored value, and calls visit the target
    // selector (if any) before arguments.
    pub fn try_visit_scalar_operands(
        &self,
        mut visit: impl FnMut(ValueId) -> std::ops::ControlFlow<()>,
    ) -> std::ops::ControlFlow<()> {
        match &self.kind {
            LegalizedScalarInstructionKind::InstallStaticInterrupt { indices, calls, .. } => {
                for operand in indices.iter().flat_map(|items| items.iter()) {
                    visit(operand.operand.value)?;
                }
                for call in calls.iter() {
                    Self::try_visit_call_operands(call, &mut visit)?;
                }
            }
            LegalizedScalarInstructionKind::StaticInterrupt { indices, .. }
            | LegalizedScalarInstructionKind::AccessLifecycle { indices, .. } => {
                for index in indices.iter() {
                    visit(index.operand.value)?;
                }
            }
            LegalizedScalarInstructionKind::EstablishActivationClaim { committed, .. }
            | LegalizedScalarInstructionKind::SplitActivationClaim {
                committed_at: committed,
                ..
            } => {
                visit(*committed)?;
            }
            LegalizedScalarInstructionKind::ReleaseActivationClaim { source, .. }
            | LegalizedScalarInstructionKind::PackedIntegerUnary { source, .. }
            | LegalizedScalarInstructionKind::PackedFloatUnary { source, .. }
            | LegalizedScalarInstructionKind::StructuralScalarFieldRead { source, .. } => {
                Self::try_visit_path_indices(&source.path, &mut visit)?;
            }
            LegalizedScalarInstructionKind::CoreResidentStore { address, value, .. } => {
                visit(*address)?;
                match value {
                    target_vocabulary::CoreResidentValueSource::Scalar { value, .. } => {
                        visit(*value)?;
                    }
                    target_vocabulary::CoreResidentValueSource::Structural { source, .. } => {
                        Self::try_visit_path_indices(&source.path, &mut visit)?;
                    }
                    target_vocabulary::CoreResidentValueSource::ZeroBytes { byte_length } => {
                        visit(*byte_length)?;
                    }
                    target_vocabulary::CoreResidentValueSource::CopyBytes {
                        source_address,
                        byte_length,
                    } => {
                        visit(*source_address)?;
                        visit(*byte_length)?;
                    }
                }
            }
            LegalizedScalarInstructionKind::CoreResidentLoad { address, .. } => {
                visit(*address)?;
            }
            LegalizedScalarInstructionKind::CoreResidentProject { address_source, .. } => {
                match address_source {
                    target_vocabulary::CoreResidentAddressSource::ScalarAddress(address) => {
                        visit(*address)?;
                    }
                    target_vocabulary::CoreResidentAddressSource::Slice { base, count } => {
                        visit(*base)?;
                        visit(*count)?;
                    }
                    target_vocabulary::CoreResidentAddressSource::PinnedField {
                        source, ..
                    }
                    | target_vocabulary::CoreResidentAddressSource::PlaceAddress {
                        source, ..
                    } => {
                        Self::try_visit_path_indices(&source.path, &mut visit)?;
                    }
                }
            }
            LegalizedScalarInstructionKind::MergeActivationClaim { lower, upper, .. } => {
                Self::try_visit_path_indices(&lower.path, &mut visit)?;
                Self::try_visit_path_indices(&upper.path, &mut visit)?;
            }
            LegalizedScalarInstructionKind::PackedIntegerBinary { left, right, .. }
            | LegalizedScalarInstructionKind::PackedFloatBinary { left, right, .. } => {
                Self::try_visit_path_indices(&left.path, &mut visit)?;
                Self::try_visit_path_indices(&right.path, &mut visit)?;
            }
            LegalizedScalarInstructionKind::PackedIntegerTernary {
                a: first_operand,
                b: second_operand,
                c: third_operand,
                ..
            }
            | LegalizedScalarInstructionKind::PackedFloatTernary {
                a: first_operand,
                b: second_operand,
                c: third_operand,
                ..
            } => {
                Self::try_visit_path_indices(&first_operand.path, &mut visit)?;
                Self::try_visit_path_indices(&second_operand.path, &mut visit)?;
                Self::try_visit_path_indices(&third_operand.path, &mut visit)?;
            }
            LegalizedScalarInstructionKind::EstablishStructuralArray { elements, .. } => {
                for element in elements.iter() {
                    Self::try_visit_path_indices(&element.path, &mut visit)?;
                }
            }
            LegalizedScalarInstructionKind::DecomposeStructuralValue { subject } => {
                Self::try_visit_path_indices(&subject.path, &mut visit)?;
            }
            LegalizedScalarInstructionKind::ReleaseReference { path, .. } => {
                Self::try_visit_path_indices(path, &mut visit)?;
            }
            LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. } => {}
            LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation {
                left,
                right,
                ..
            } => {
                visit(left.length())?;
                visit(right.length())?;
            }
            LegalizedScalarInstructionKind::EstablishScalarArray { elements, .. } => {
                for &element in elements.iter() {
                    visit(element)?;
                }
            }
            LegalizedScalarInstructionKind::EstablishRecord { fields, .. }
            | LegalizedScalarInstructionKind::EstablishCase { fields, .. } => {
                for field in fields.iter() {
                    match &field.value {
                        terminal_psi::RecordFieldValue::Scalar { value, .. }
                        | terminal_psi::RecordFieldValue::PendingScalar { value } => {
                            visit(*value)?;
                        }
                        terminal_psi::RecordFieldValue::Structural(argument) => {
                            Self::try_visit_path_indices(&argument.path, &mut visit)?;
                        }
                        terminal_psi::RecordFieldValue::Uninitialized => {}
                    }
                }
            }
            LegalizedScalarInstructionKind::HostedWriteByteI32 { source, .. }
            | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { source, .. } => {
                visit(*source)?;
            }
            LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. } => {}
            LegalizedScalarInstructionKind::StructuralScalarFieldStore {
                value, indices, ..
            }
            | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { value, indices, .. } => {
                for index in indices.iter() {
                    visit(index.operand.value)?;
                }
                visit(value.value)?;
            }
            LegalizedScalarInstructionKind::EstablishPrimitiveLocal { value, .. }
            | LegalizedScalarInstructionKind::PrimitiveLocalStore { value, .. } => {
                visit(value.value)?;
            }
            LegalizedScalarInstructionKind::ActivateTaskRegister {
                selector, indices, ..
            } => {
                visit(*selector)?;
                for index in indices.iter().flat_map(|items| items.iter()) {
                    visit(index.operand.value)?;
                }
            }
            LegalizedScalarInstructionKind::ReloadSegmentDescriptors {
                selector, indices, ..
            } => {
                visit(*selector)?;
                for index in indices.iter().flat_map(|items| items.iter()) {
                    visit(index.operand.value)?;
                }
            }
            LegalizedScalarInstructionKind::ReadTaskRegister { .. }
            | LegalizedScalarInstructionKind::ReadSegmentSelector { .. } => {}
            LegalizedScalarInstructionKind::ByteSequenceLength { indices, .. }
            | LegalizedScalarInstructionKind::ElementViewLength { indices, .. }
            | LegalizedScalarInstructionKind::GlobalDescriptorTable { indices, .. }
            | LegalizedScalarInstructionKind::FxState { indices, .. }
            | LegalizedScalarInstructionKind::ObserveStorageLocation { indices, .. }
            | LegalizedScalarInstructionKind::PrimitiveScalarRead { indices, .. }
            | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength {
                indices, ..
            }
            | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { indices, .. } => {
                for index in indices.iter() {
                    visit(index.operand.value)?;
                }
            }
            LegalizedScalarInstructionKind::ByteSequencePredicate { operand, .. } => {
                visit(operand.length())?;
            }
            LegalizedScalarInstructionKind::ByteSequenceEqual { left, right, .. } => {
                visit(left.length())?;
                visit(right.length())?;
            }
            LegalizedScalarInstructionKind::ByteSequenceSubslice {
                start,
                end,
                length,
                indices,
                ..
            }
            | LegalizedScalarInstructionKind::ElementViewSubslice {
                start,
                end,
                length,
                indices,
                ..
            } => {
                for index in indices.iter() {
                    visit(index.operand.value)?;
                }
                visit(*start)?;
                visit(*end)?;
                visit(*length)?;
            }
            LegalizedScalarInstructionKind::ByteSequenceStore { length, .. } => {
                visit(*length)?;
            }
            LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore {
                destination,
                length,
                ..
            } => {
                Self::try_visit_path_indices(&destination.path, &mut visit)?;
                visit(*length)?;
            }
            LegalizedScalarInstructionKind::ByteSequenceWrite {
                index,
                value,
                length,
                ..
            } => {
                visit(*index)?;
                visit(*value)?;
                visit(*length)?;
            }
            LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore {
                destination,
                index,
                value,
                length,
                ..
            } => {
                Self::try_visit_path_indices(&destination.path, &mut visit)?;
                visit(*index)?;
                visit(*value)?;
                visit(*length)?;
            }
            LegalizedScalarInstructionKind::ElementViewWrite {
                index,
                value,
                length,
                indices,
                ..
            } => {
                for runtime_index in indices.iter() {
                    visit(runtime_index.operand.value)?;
                }
                visit(*index)?;
                visit(*value)?;
                visit(*length)?;
            }
            LegalizedScalarInstructionKind::ByteSequenceRead { index, length, .. } => {
                visit(*index)?;
                visit(*length)?;
            }
            LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead {
                indices,
                index,
                length,
                ..
            } => {
                for runtime_index in indices.iter() {
                    visit(runtime_index.operand.value)?;
                }
                visit(*index)?;
                visit(*length)?;
            }
            LegalizedScalarInstructionKind::ElementViewRead {
                index,
                length,
                indices,
                ..
            } => {
                visit(*index)?;
                visit(*length)?;
                for element in indices.iter() {
                    visit(element.operand.value)?;
                }
            }
            LegalizedScalarInstructionKind::StructuralLeafCopy { indices, .. }
            | LegalizedScalarInstructionKind::StructuralCaseMembership { indices, .. }
            | LegalizedScalarInstructionKind::StoreStructuralField { indices, .. } => {
                for index in indices.iter() {
                    visit(index.operand.value)?;
                }
            }
            LegalizedScalarInstructionKind::ProgramImageAddress { .. }
            | LegalizedScalarInstructionKind::MachineAddress { .. }
            | LegalizedScalarInstructionKind::SelectMachine { .. }
            | LegalizedScalarInstructionKind::Constant(_)
            | LegalizedScalarInstructionKind::WideIntegerConstant { .. }
            | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
            | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
            | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
            | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
            | LegalizedScalarInstructionKind::BoundarySettlement(_) => {}
            LegalizedScalarInstructionKind::BorrowAt {
                address,
                element_count,
                ..
            } => {
                visit(*address)?;
                if let Some(count) = element_count {
                    visit(*count)?;
                }
            }
            LegalizedScalarInstructionKind::EstablishAccessReference { indices, .. }
            | LegalizedScalarInstructionKind::UpgradeMutability { indices, .. } => {
                for index in indices.iter() {
                    visit(index.operand.value)?;
                }
            }
            LegalizedScalarInstructionKind::ElementViewFixedArray {
                indices, length, ..
            } => {
                for index in indices.iter() {
                    visit(index.operand.value)?;
                }
                visit(*length)?;
            }
            LegalizedScalarInstructionKind::EstablishReference {
                indices, storage, ..
            } => {
                for index in indices.iter() {
                    visit(index.operand.value)?;
                }
                if let Some(storage) = storage {
                    visit(storage.byte_offset)?;
                    if let Some((end, _)) = storage.window_end {
                        visit(end)?;
                    }
                }
            }
            LegalizedScalarInstructionKind::EstablishElementView {
                region, indices, ..
            } => {
                for index in indices.iter() {
                    visit(index.operand.value)?;
                }
                match region {
                    terminal_psi::ElementViewRegion::WholeCollection => {}
                    terminal_psi::ElementViewRegion::WholeRepresentation {
                        source_length, ..
                    } => {
                        visit(*source_length)?;
                    }
                    terminal_psi::ElementViewRegion::RepresentationBytes { start, end, .. } => {
                        visit(*start)?;
                        visit(*end)?;
                    }
                }
            }
            LegalizedScalarInstructionKind::AccessorScalarAccess {
                transfer, indices, ..
            } => {
                match transfer {
                    target_vocabulary::storage::AccessorTransfer::Scalar {
                        replacement: Some(value),
                    } => visit(*value)?,
                    target_vocabulary::storage::AccessorTransfer::Structural {
                        replacement: Some((_, selectors)),
                        ..
                    } => {
                        for index in selectors {
                            visit(index.operand.value)?;
                        }
                    }
                    target_vocabulary::storage::AccessorTransfer::Scalar { .. }
                    | target_vocabulary::storage::AccessorTransfer::Structural { .. } => {}
                }
                for index in indices.iter() {
                    visit(index.operand.value)?;
                }
            }
            LegalizedScalarInstructionKind::PortWrite { .. }
            | LegalizedScalarInstructionKind::AtomicFence { .. } => {}
            LegalizedScalarInstructionKind::RegisterAccess { event, .. } => {
                for &input in event.inputs() {
                    visit(input)?;
                }
            }
            LegalizedScalarInstructionKind::AtomicAccess { indices, event, .. } => {
                for index in indices.iter() {
                    visit(index.operand.value)?;
                }
                for operand in event.operands() {
                    visit(operand)?;
                }
            }
            LegalizedScalarInstructionKind::NormalizedForeignCall(call) => {
                for argument in call.scalar_arguments.iter() {
                    visit(argument.source.source_value())?;
                }
                for index in call
                    .structural_indices
                    .iter()
                    .flat_map(|items| items.iter())
                {
                    visit(index.operand.value)?;
                }
            }
            LegalizedScalarInstructionKind::BooleanNot { operand }
            | LegalizedScalarInstructionKind::IntegerWiden { operand, .. }
            | LegalizedScalarInstructionKind::BitwiseNot { operand }
            | LegalizedScalarInstructionKind::BitOp { operand, .. }
            | LegalizedScalarInstructionKind::IntegerExactCast { operand, .. }
            | LegalizedScalarInstructionKind::ScalarRepresentationView { operand, .. }
            | LegalizedScalarInstructionKind::ScalarClassify { value: operand }
            | LegalizedScalarInstructionKind::ScalarDeclassify { value: operand }
            | LegalizedScalarInstructionKind::TrappingConvert { operand, .. } => {
                visit(*operand)?;
            }
            LegalizedScalarInstructionKind::ScalarSelect {
                condition,
                when_true,
                when_false,
            } => {
                visit(*condition)?;
                visit(*when_true)?;
                visit(*when_false)?;
            }
            LegalizedScalarInstructionKind::Call(call) => {
                Self::try_visit_call_operands(call, &mut visit)?;
            }
            LegalizedScalarInstructionKind::SaturatingBinary { left, right, .. }
            | LegalizedScalarInstructionKind::TrappingBinary { left, right, .. }
            | LegalizedScalarInstructionKind::ExactBinary { left, right, .. }
            | LegalizedScalarInstructionKind::WrappingRemainder { left, right, .. }
            | LegalizedScalarInstructionKind::WrappingDivide { left, right, .. }
            | LegalizedScalarInstructionKind::WrappingAdd { left, right }
            | LegalizedScalarInstructionKind::WrappingSubtract { left, right }
            | LegalizedScalarInstructionKind::WrappingMultiply { left, right }
            | LegalizedScalarInstructionKind::WrappingShiftLeft {
                value: left,
                count: right,
            }
            | LegalizedScalarInstructionKind::WrappingShiftRight {
                value: left,
                count: right,
            }
            | LegalizedScalarInstructionKind::ExactShiftLeft {
                value: left,
                count: right,
                ..
            }
            | LegalizedScalarInstructionKind::ExactShiftRight {
                value: left,
                count: right,
                ..
            }
            | LegalizedScalarInstructionKind::BitwiseAnd { left, right }
            | LegalizedScalarInstructionKind::BitwiseOr { left, right }
            | LegalizedScalarInstructionKind::BitwiseXor { left, right }
            | LegalizedScalarInstructionKind::Compare { left, right, .. }
            | LegalizedScalarInstructionKind::IeeeFloatCompare { left, right, .. } => {
                visit(*left)?;
                visit(*right)?;
            }
            LegalizedScalarInstructionKind::IeeeFloatClassify { argument, .. } => {
                visit(*argument)?;
            }
            LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { arguments, .. } => {
                for &argument in arguments.iter() {
                    visit(argument)?;
                }
            }
            LegalizedScalarInstructionKind::FloatResultPolicy { policy, .. } => {
                for operand in policy.operands() {
                    visit(operand)?;
                }
            }
        }
        std::ops::ControlFlow::Continue(())
    }
}

/// Divide and remainder retain the accepted proof that their divisor is nonzero.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LegalizedSaturatingOperator {
    Add,
    Subtract,
    Multiply,
    Divide {
        obligation: ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    Remainder {
        obligation: ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LegalizedScalarInstructionKind {
    InstallStaticInterrupt {
        boundary: BoundaryMachineId,
        arguments: std::sync::Arc<[terminal_psi::StructuralArgument]>,
        indices: std::sync::Arc<[std::sync::Arc<[LegalizedRuntimeIndexOperand]>]>,
        // Keep Validate and Work in that order. The immutable pair lives
        // out of line so ordinary instructions never reserve space for it.
        calls: std::sync::Arc<[crate::LegalizedScalarCall; 2]>,
    },
    StaticInterrupt {
        boundary: BoundaryMachineId,
        operation: language_core::static_interrupts::StaticInterruptOperation,
        token: terminal_psi::StructuralArgument,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        result: Option<terminal_psi::StructuralOperationResult>,
    },
    AccessLifecycle {
        boundary: BoundaryMachineId,
        operands: operation_operands::access_lifecycles::AccessLifecycleOperands,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        result: terminal_psi::StructuralOperationResult,
    },
    EstablishActivationClaim {
        result: terminal_psi::StructuralOperationResult,
        bound: u64,
        committed: ValueId,
        backing_type: semantic_vocabulary::StructuralTypeId,
        established_case: semantic_vocabulary::StructuralCaseId,
        rejected_case: semantic_vocabulary::StructuralCaseId,
        layout: std::sync::Arc<calling_conventions::ConventionalSumLayout>,
    },
    ReleaseActivationClaim {
        source: terminal_psi::StructuralArgument,
        claim: semantic_vocabulary::ClaimId,
    },
    SplitActivationClaim {
        result: terminal_psi::StructuralOperationResult,
        source: terminal_psi::StructuralArgument,
        claim: semantic_vocabulary::ClaimId,
        bound_at: u64,
        committed_at: ValueId,
        covered_case: semantic_vocabulary::StructuralCaseId,
        rejected_case: semantic_vocabulary::StructuralCaseId,
        layout: std::sync::Arc<calling_conventions::ConventionalSumLayout>,
    },
    MergeActivationClaim {
        result: terminal_psi::StructuralOperationResult,
        lower: terminal_psi::StructuralArgument,
        upper: terminal_psi::StructuralArgument,
        lower_claim: semantic_vocabulary::ClaimId,
        upper_claim: semantic_vocabulary::ClaimId,
        covered_case: semantic_vocabulary::StructuralCaseId,
        rejected_case: semantic_vocabulary::StructuralCaseId,
        layout: std::sync::Arc<calling_conventions::ConventionalSumLayout>,
    },
    CoreResidentStore {
        result: terminal_psi::StructuralOperationResult,
        address: ValueId,
        value: target_vocabulary::CoreResidentValueSource,
        result_byte_size: u32,
        result_alignment: u32,
    },
    CoreResidentLoad {
        result: terminal_psi::StructuralOperationResult,
        address: ValueId,
        value_offset: u32,
        value_byte_size: u32,
        result_byte_size: u32,
        result_alignment: u32,
    },
    CoreResidentProject {
        result: terminal_psi::StructuralOperationResult,
        address_source: target_vocabulary::CoreResidentAddressSource,
        scalar_codec: Option<u64>,
    },
    EstablishNativeCodeLayout {
        result: terminal_psi::StructuralOperationResult,
        machine: semantic_vocabulary::MachineId,
        shape: calling_conventions::ValueShape,
    },
    ProgramImageAddress {
        boundary: semantic_vocabulary::BoundaryMachineId,
    },
    MachineAddress {
        machine: semantic_vocabulary::MachineId,
    },
    ObserveStorageLocation {
        query: terminal_psi::StorageLocationQuery,
        source: semantic_vocabulary::PlaceId,
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
    },
    ActivateTaskRegister {
        service: semantic_vocabulary::ServiceId,
        entries: u16,
        gdt: terminal_psi::StructuralArgument,
        task_state: terminal_psi::StructuralArgument,
        selector: ValueId,
        scratch: terminal_psi::StructuralArgument,
        indices: [std::sync::Arc<[LegalizedRuntimeIndexOperand]>; 3],
    },
    ReloadSegmentDescriptors {
        service: semantic_vocabulary::ServiceId,
        entries: u16,
        kind: terminal_psi::SegmentReload,
        gdt: terminal_psi::StructuralArgument,
        selector: ValueId,
        scratch: terminal_psi::StructuralArgument,
        indices: [std::sync::Arc<[LegalizedRuntimeIndexOperand]>; 2],
    },
    ReadSegmentSelector {
        service: semantic_vocabulary::ServiceId,
        register: terminal_psi::SegmentRegister,
    },
    ReadTaskRegister {
        service: semantic_vocabulary::ServiceId,
    },
    GlobalDescriptorTable {
        service: semantic_vocabulary::ServiceId,
        operation: terminal_psi::GlobalDescriptorTableOperation,
        source: semantic_vocabulary::PlaceId,
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
    },
    FxState {
        operation: terminal_psi::FxStateOperation,
        source: semantic_vocabulary::PlaceId,
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
    },
    RegisterAccess {
        service: Option<semantic_vocabulary::ServiceId>,
        event: terminal_psi::RegisterAccessEvent,
    },
    PortWrite {
        service: semantic_vocabulary::ServiceId,
        port: u16,
        value: u8,
    },
    AccessorScalarAccess {
        boundary: semantic_vocabulary::BoundaryMachineId,
        realization: std::sync::Arc<target_vocabulary::AccessorScalarAccessRealization>,
        location: terminal_psi::StructuralArgument,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        transfer: target_vocabulary::storage::AccessorTransfer<
            ValueId,
            LegalizedRuntimeIndexOperand,
            terminal_psi::StructuralOperationResult,
        >,
    },
    AtomicFence {
        ordering: terminal_psi::FenceOrdering,
    },
    SelectMachine {
        descriptor: semantic_vocabulary::MachineDescriptorId,
    },
    FloatResultPolicy {
        format: semantic_vocabulary::IeeeFloatFormat,
        policy: terminal_psi::FloatResultPolicy,
    },
    AtomicAccess {
        location: terminal_psi::StructuralArgument,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        scalar_type: ClosedIntegerType,
        field_byte_offset: u32,
        event: terminal_psi::AtomicAccessEvent,
        outcome: Option<(
            terminal_psi::StructuralOperationResult,
            std::sync::Arc<calling_conventions::ConventionalSumLayout>,
        )>,
    },
    IeeeFloatCompare {
        comparison: semantic_vocabulary::IeeeFloatComparisonOperation,
        format: semantic_vocabulary::IeeeFloatFormat,
        left: ValueId,
        right: ValueId,
    },
    IeeeFloatClassify {
        boundary: semantic_vocabulary::BoundaryMachineId,
        format: semantic_vocabulary::IeeeFloatFormat,
        argument: ValueId,
        result: terminal_psi::StructuralOperationResult,
        layout: std::sync::Arc<calling_conventions::ConventionalSumLayout>,
    },
    NearestIeeeFloatArithmetic {
        boundary: semantic_vocabulary::BoundaryMachineId,
        realization: target_vocabulary::NearestIeeeFloatArithmeticRealization,
        arguments: std::sync::Arc<[ValueId]>,
    },
    EstablishByteSequenceConcatenation {
        result: terminal_psi::StructuralOperationResult,
        left: terminal_psi::control_flow::ByteSequenceOperand,
        right: terminal_psi::control_flow::ByteSequenceOperand,
        capacity_obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    PackedIntegerUnary {
        result: terminal_psi::StructuralOperationResult,
        operation: semantic_vocabulary::PackedIntegerUnaryOperation,
        source: terminal_psi::StructuralArgument,
    },
    PackedIntegerBinary {
        result: terminal_psi::StructuralOperationResult,
        operation: semantic_vocabulary::PackedIntegerBinaryOperation,
        left: terminal_psi::StructuralArgument,
        right: terminal_psi::StructuralArgument,
    },
    PackedFloatUnary {
        result: terminal_psi::StructuralOperationResult,
        operation: semantic_vocabulary::PackedFloatUnaryOperation,
        source: terminal_psi::StructuralArgument,
    },
    PackedFloatBinary {
        result: terminal_psi::StructuralOperationResult,
        operation: semantic_vocabulary::PackedFloatBinaryOperation,
        left: terminal_psi::StructuralArgument,
        right: terminal_psi::StructuralArgument,
    },
    PackedIntegerTernary {
        result: terminal_psi::StructuralOperationResult,
        operation: semantic_vocabulary::PackedIntegerTernaryOperation,
        a: terminal_psi::StructuralArgument,
        b: terminal_psi::StructuralArgument,
        c: terminal_psi::StructuralArgument,
    },
    PackedFloatTernary {
        result: terminal_psi::StructuralOperationResult,
        operation: semantic_vocabulary::PackedFloatTernaryOperation,
        a: terminal_psi::StructuralArgument,
        b: terminal_psi::StructuralArgument,
        c: terminal_psi::StructuralArgument,
    },
    EstablishStructuralArray {
        result: terminal_psi::StructuralOperationResult,
        elements: std::sync::Arc<[terminal_psi::StructuralArgument]>,
        shape: calling_conventions::ValueShape,
    },
    EstablishScalarArray {
        result: terminal_psi::StructuralOperationResult,
        elements: std::sync::Arc<[ValueId]>,
        storage: calling_conventions::terminal_layout::ScalarArrayStorage,
    },
    EstablishRecord {
        result: terminal_psi::StructuralOperationResult,
        instantiated: operation_operands::structural_stores::InstantiatedFieldTypes,
        fields: std::sync::Arc<[terminal_psi::RecordFieldInitializer]>,
        shape: calling_conventions::ValueShape,
    },
    EstablishZeroedStructural {
        result: terminal_psi::StructuralOperationResult,
        shape: calling_conventions::ValueShape,
    },
    EstablishStructuralLocal {
        result: terminal_psi::StructuralOperationResult,
        shape: calling_conventions::ValueShape,
    },
    EstablishCase {
        result: terminal_psi::StructuralOperationResult,
        result_case: semantic_vocabulary::StructuralCaseId,
        fields: std::sync::Arc<[terminal_psi::RecordFieldInitializer]>,
        layout: std::sync::Arc<calling_conventions::ConventionalSumLayout>,
    },
    EstablishAccessReference {
        result: terminal_psi::StructuralOperationResult,
        source: terminal_psi::StructuralArgument,
        correspondence: operation_operands::access_references::AccessReferenceBacking,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        shape: calling_conventions::ValueShape,
    },
    ElementViewFixedArray {
        result: terminal_psi::StructuralOperationResult,
        source: terminal_psi::StructuralArgument,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        length: ValueId,
        extent: u64,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
        shape: calling_conventions::ValueShape,
    },
    BorrowAt {
        result: terminal_psi::StructuralOperationResult,
        address: ValueId,
        element_count: Option<ValueId>,
        shape: calling_conventions::ValueShape,
    },
    UpgradeMutability {
        result: terminal_psi::StructuralOperationResult,
        source: terminal_psi::StructuralArgument,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        shape: calling_conventions::ValueShape,
    },
    EstablishReference {
        result: terminal_psi::StructuralOperationResult,
        source: terminal_psi::StructuralArgument,
        storage: Option<terminal_psi::ReferenceStorageView>,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        shape: calling_conventions::ValueShape,
    },
    ReleaseReference {
        source: semantic_vocabulary::PlaceId,
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
    },
    EstablishPrimitiveLocal {
        result: terminal_psi::StructuralOperationResult,
        value: operation_operands::values::AbstractResult,
        shape: calling_conventions::ValueShape,
    },
    PrimitiveLocalStore {
        destination: semantic_vocabulary::PlaceId,
        value: operation_operands::values::AbstractResult,
    },
    PrimitiveScalarRead {
        /// Type of the stored scalar before a dependent callable field is opened.
        storage_scalar: semantic_vocabulary::ScalarType,
        source: semantic_vocabulary::PlaceId,
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
    },
    StructuralScalarFieldRead {
        source: terminal_psi::StructuralArgument,
        case: Option<semantic_vocabulary::StructuralCaseId>,
        field: semantic_vocabulary::StructuralFieldId,
    },
    StructuralByteSequenceFieldRead {
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        source: terminal_psi::StructuralArgument,
        field: semantic_vocabulary::StructuralFieldId,
        index: ValueId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    StructuralByteSequenceFieldLength {
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        source: terminal_psi::StructuralArgument,
        field: semantic_vocabulary::StructuralFieldId,
    },
    ByteSequenceStore {
        destination: semantic_vocabulary::PlaceId,
        source: semantic_vocabulary::PlaceId,
        length: ValueId,
        obligation: ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    StructuralByteSequenceFieldStore {
        destination: terminal_psi::StructuralArgument,
        field: semantic_vocabulary::StructuralFieldId,
        source: semantic_vocabulary::PlaceId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    StructuralByteViewFieldStore {
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        destination: terminal_psi::StructuralArgument,
        field: Option<semantic_vocabulary::StructuralFieldId>,
        source: semantic_vocabulary::PlaceId,
    },
    StructuralByteSequenceFieldByteStore {
        destination: terminal_psi::StructuralArgument,
        field: semantic_vocabulary::StructuralFieldId,
        index: ValueId,
        value: ValueId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    StructuralCaseMembership {
        source: semantic_vocabulary::PlaceId,
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
        case: semantic_vocabulary::StructuralCaseId,
        case_tag: u64,
        tag_byte_offset: u32,
        tag_byte_size: u8,
        discriminant: calling_conventions::SumDiscriminantEncoding,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        /// Pointer slots recorded for this case membership check.
        pointer_slots: std::sync::Arc<[target_vocabulary::TargetCasePointerSlot]>,
    },
    StructuralLeafCopy {
        result: terminal_psi::StructuralOperationResult,
        source: semantic_vocabulary::PlaceId,
        path: operation_operands::structural_stores::StructuralCopyPath,
        byte_offset: u32,
        shape: calling_conventions::ValueShape,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>, // Resolved operands for `RuntimeIndex` segments in path order.
    },
    StoreStructuralField {
        streaming: bool,
        destination: operation_operands::structural_stores::StructuralScalarStoreDestination,
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
        field: Option<semantic_vocabulary::StructuralFieldId>,
        value: semantic_vocabulary::PlaceId,
        byte_offset: u32,
        shape: calling_conventions::ValueShape,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>, // Resolved operands for `RuntimeIndex` segments in path order.
    },
    /// Checked ownership split; emits no machine code.
    DecomposeStructuralValue {
        subject: terminal_psi::StructuralArgument,
    },
    EstablishTrivialAffineLocal {
        place: terminal_psi::StructuralPlaceDeclaration,
        structural_type: terminal_psi::StructuralTypeDeclaration,
    },
    WriteOnlyPrimitiveStore {
        destination: operation_operands::structural_stores::StructuralScalarStoreDestination,
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
        value: operation_operands::values::AbstractResult,
        byte_offset: u32,
        byte_size: u8,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
    },
    HostedWriteByteI32 {
        boundary: semantic_vocabulary::BoundaryMachineId,
        /// Selects whether an accepted provider or built-in host output runs the write.
        execution: target_vocabulary::BoundaryExecutionBinding,
        source: ValueId,
    },
    AlphaConsoleReadByte {
        boundary: semantic_vocabulary::BoundaryMachineId,
        execution: target_vocabulary::BoundaryExecutionBinding,
    },
    AlphaConsoleWriteByte {
        boundary: semantic_vocabulary::BoundaryMachineId,
        execution: target_vocabulary::BoundaryExecutionBinding,
        source: ValueId,
    },
    StructuralScalarFieldStore {
        destination: operation_operands::structural_stores::StructuralScalarStoreDestination,
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
        field: semantic_vocabulary::StructuralFieldId,
        storage_scalar: semantic_vocabulary::ScalarType,
        value: operation_operands::values::AbstractResult,
        byte_offset: u32,
        byte_size: u32, // Physical access envelope, not the semantic register width.
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
    },
    EstablishByteSequenceLiteral {
        destination: terminal_psi::StructuralPlaceDeclaration,
        structural_type: terminal_psi::StructuralTypeDeclaration,
        bytes: std::sync::Arc<[u8]>,
    },
    ByteSequenceSubslice {
        result: terminal_psi::StructuralOperationResult,
        source: terminal_psi::StructuralArgument,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        start: ValueId,
        end: ValueId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    ByteSequenceWrite {
        destination: terminal_psi::StructuralArgument,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        index: ValueId,
        value: ValueId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    ByteSequenceRead {
        source: terminal_psi::StructuralArgument,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        index: ValueId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    ByteSequenceLength {
        source: terminal_psi::StructuralArgument,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        length_byte_offset: u32,
    },
    ByteSequencePredicate {
        operand: terminal_psi::control_flow::ByteSequenceOperand,
        predicate: terminal_psi::ByteSequencePredicate,
    },
    ByteSequenceEqual {
        left: terminal_psi::control_flow::ByteSequenceOperand,
        right: terminal_psi::control_flow::ByteSequenceOperand,
    },
    EstablishElementView {
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        result: terminal_psi::StructuralOperationResult,
        destination: semantic_vocabulary::PlaceId,
        source: terminal_psi::StructuralArgument,
        element: semantic_vocabulary::StructuralTypeId,
        region: terminal_psi::ElementViewRegion,
        accepted_fact: Option<optimization_core::AcceptedObligationFactIdentity>,
    },
    ElementViewWrite {
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
        destination: terminal_psi::StructuralArgument,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        index: ValueId,
        value: ValueId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    ElementViewSubslice {
        result: terminal_psi::StructuralOperationResult,
        source: terminal_psi::StructuralArgument,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        start: ValueId,
        end: ValueId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    ElementViewRead {
        source: terminal_psi::StructuralArgument,
        index: ValueId,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
    },
    ElementViewLength {
        source: terminal_psi::StructuralArgument,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>,
        length_byte_offset: u32,
    },
    Constant(IntegerValue),
    WideIntegerConstant {
        limbs: std::sync::Arc<[u64]>,
    },
    BooleanNot {
        operand: ValueId,
    },
    IntegerWiden {
        operand: ValueId,
        source_type: ClosedIntegerType,
    },
    ScalarRepresentationView {
        operand: ValueId,
        source_type: ClosedScalarType,
    },
    ScalarSelect {
        condition: ValueId,
        when_true: ValueId,
        when_false: ValueId,
    },
    ScalarClassify {
        value: ValueId,
    },
    ScalarDeclassify {
        value: ValueId,
    },
    IntegerExactCast {
        operand: ValueId,
        source_type: ClosedIntegerType,
        obligation: ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    // Calls carry large ABI and provider records. Keep them off the ordinary
    // instruction row and share the settled call with instruction selection.
    Call(std::sync::Arc<LegalizedScalarCall>),
    BoundarySettlement(crate::LegalizedBoundarySettlement),
    NormalizedForeignCall(std::sync::Arc<LegalizedNormalizedForeignCall>),
    SaturatingBinary {
        operator: LegalizedSaturatingOperator,
        left: ValueId,
        right: ValueId,
    },
    TrappingBinary {
        form: super::TrappingForm,
        left: ValueId,
        right: ValueId,
    },
    TrappingConvert {
        form: super::TrappingForm,
        source: SaturatingCarrier,
        operand: ValueId,
    },
    WrappingRemainder {
        left: ValueId,
        right: ValueId,
        obligation: ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    WrappingDivide {
        left: ValueId,
        right: ValueId,
        obligation: ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    WrappingAdd {
        left: ValueId,
        right: ValueId,
    },
    WrappingSubtract {
        left: ValueId,
        right: ValueId,
    },
    WrappingMultiply {
        left: ValueId,
        right: ValueId,
    },
    WrappingShiftLeft {
        value: ValueId,
        count: ValueId,
    },
    WrappingShiftRight {
        value: ValueId,
        count: ValueId,
    },
    ExactShiftLeft {
        value: ValueId,
        count: ValueId,
        obligation: ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    ExactShiftRight {
        value: ValueId,
        count: ValueId,
        obligation: ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    ExactBinary {
        operator: super::super::LegalizedExactIntegerOperator,
        left: ValueId,
        right: ValueId,
        obligation: ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    },
    BitwiseAnd {
        left: ValueId,
        right: ValueId,
    },
    BitwiseOr {
        left: ValueId,
        right: ValueId,
    },
    BitwiseXor {
        left: ValueId,
        right: ValueId,
    },
    BitwiseNot {
        operand: ValueId,
    },
    BitOp {
        operation: semantic_vocabulary::ScalarBitOperation,
        operand: ValueId,
    },
    Compare {
        predicate: LegalizedScalarComparison,
        operand_type: ClosedScalarType, // Boolean operands remain Boolean; only equality shares integer-register comparison.
        right_operand_type: ClosedScalarType, // Right definition retains its own carrier; comparison does not cast it.
        left: ValueId,
        right: ValueId,
    },
}

impl LegalizedScalarInstructionKind {
    pub fn get_structural_result(&self) -> Option<&terminal_psi::StructuralOperationResult> {
        match self {
            Self::EstablishByteSequenceConcatenation { result, .. }
            | Self::PackedIntegerUnary { result, .. }
            | Self::PackedIntegerBinary { result, .. }
            | Self::PackedIntegerTernary { result, .. }
            | Self::PackedFloatUnary { result, .. }
            | Self::PackedFloatBinary { result, .. }
            | Self::PackedFloatTernary { result, .. }
            | Self::EstablishStructuralArray { result, .. }
            | Self::EstablishScalarArray { result, .. }
            | Self::EstablishActivationClaim { result, .. }
            | Self::SplitActivationClaim { result, .. }
            | Self::MergeActivationClaim { result, .. }
            | Self::CoreResidentStore { result, .. }
            | Self::CoreResidentLoad { result, .. }
            | Self::CoreResidentProject { result, .. }
            | Self::AccessLifecycle { result, .. }
            | Self::EstablishNativeCodeLayout { result, .. }
            | Self::EstablishRecord { result, .. }
            | Self::EstablishZeroedStructural { result, .. }
            | Self::EstablishStructuralLocal { result, .. }
            | Self::EstablishCase { result, .. }
            | Self::BorrowAt { result, .. }
            | Self::UpgradeMutability { result, .. }
            | Self::EstablishReference { result, .. }
            | Self::EstablishAccessReference { result, .. }
            | Self::ElementViewFixedArray { result, .. }
            | Self::EstablishPrimitiveLocal { result, .. }
            | Self::StructuralLeafCopy { result, .. }
            | Self::IeeeFloatClassify { result, .. }
            | Self::ByteSequenceSubslice { result, .. }
            | Self::EstablishElementView { result, .. }
            | Self::ElementViewSubslice { result, .. } => Some(result),
            Self::AccessorScalarAccess { transfer, .. } => match transfer {
                target_vocabulary::storage::AccessorTransfer::Structural { displaced, .. } => {
                    displaced.as_ref()
                }
                target_vocabulary::storage::AccessorTransfer::Scalar { .. } => None,
            },
            Self::StaticInterrupt { result, .. } => result.as_ref(),
            Self::Call(call) => call.structural_result.as_ref(),
            Self::AtomicAccess { outcome, .. } => outcome.as_ref().map(|(result, _)| result),
            Self::NormalizedForeignCall(call) => call
                .result
                .structural_home()
                .and_then(|home| home.operation_result().map(|(_, result)| result)),
            Self::ReleaseActivationClaim { .. }
            | Self::InstallStaticInterrupt { .. }
            | Self::ProgramImageAddress { .. }
            | Self::MachineAddress { .. }
            | Self::SelectMachine { .. }
            | Self::FloatResultPolicy { .. }
            | Self::PortWrite { .. }
            | Self::ActivateTaskRegister { .. }
            | Self::ReadTaskRegister { .. }
            | Self::ReloadSegmentDescriptors { .. }
            | Self::ReadSegmentSelector { .. }
            | Self::GlobalDescriptorTable { .. }
            | Self::FxState { .. }
            | Self::RegisterAccess { .. }
            | Self::AtomicFence { .. }
            | Self::IeeeFloatCompare { .. }
            | Self::NearestIeeeFloatArithmetic { .. }
            | Self::ReleaseReference { .. }
            | Self::PrimitiveLocalStore { .. }
            | Self::ObserveStorageLocation { .. }
            | Self::PrimitiveScalarRead { .. }
            | Self::StructuralScalarFieldRead { .. }
            | Self::StructuralByteSequenceFieldRead { .. }
            | Self::StructuralByteSequenceFieldLength { .. }
            | Self::ByteSequenceStore { .. }
            | Self::StructuralByteSequenceFieldStore { .. }
            | Self::StructuralByteViewFieldStore { .. }
            | Self::StructuralByteSequenceFieldByteStore { .. }
            | Self::StructuralCaseMembership { .. }
            | Self::StoreStructuralField { .. }
            | Self::DecomposeStructuralValue { .. }
            | Self::EstablishTrivialAffineLocal { .. }
            | Self::WriteOnlyPrimitiveStore { .. }
            | Self::HostedWriteByteI32 { .. }
            | Self::AlphaConsoleReadByte { .. }
            | Self::AlphaConsoleWriteByte { .. }
            | Self::StructuralScalarFieldStore { .. }
            | Self::EstablishByteSequenceLiteral { .. }
            | Self::ByteSequenceWrite { .. }
            | Self::ByteSequenceRead { .. }
            | Self::ByteSequenceLength { .. }
            | Self::ByteSequencePredicate { .. }
            | Self::ByteSequenceEqual { .. }
            | Self::ElementViewWrite { .. }
            | Self::ElementViewRead { .. }
            | Self::ElementViewLength { .. }
            | Self::Constant(_)
            | Self::WideIntegerConstant { .. }
            | Self::BooleanNot { .. }
            | Self::IntegerWiden { .. }
            | Self::ScalarRepresentationView { .. }
            | Self::IntegerExactCast { .. }
            | Self::BoundarySettlement(_)
            | Self::SaturatingBinary { .. }
            | Self::TrappingBinary { .. }
            | Self::TrappingConvert { .. }
            | Self::WrappingRemainder { .. }
            | Self::WrappingDivide { .. }
            | Self::WrappingAdd { .. }
            | Self::WrappingSubtract { .. }
            | Self::WrappingMultiply { .. }
            | Self::WrappingShiftLeft { .. }
            | Self::WrappingShiftRight { .. }
            | Self::ExactShiftLeft { .. }
            | Self::ExactShiftRight { .. }
            | Self::ExactBinary { .. }
            | Self::BitwiseAnd { .. }
            | Self::BitwiseOr { .. }
            | Self::BitwiseXor { .. }
            | Self::BitwiseNot { .. }
            | Self::BitOp { .. }
            | Self::Compare { .. }
            | Self::ScalarSelect { .. }
            | Self::ScalarClassify { .. }
            | Self::ScalarDeclassify { .. } => None,
        }
    }
}

#[cfg(test)]
mod structural_result_tests;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LegalizedScalarComparison {
    Equal,
    LessThan,
    LessOrEqual,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegalizedStructuralBinding {
    pub semantic: operation_operands::values::AbstractStructuralBinding, // Source custody and destination identity.
    pub indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>, // Address selectors with accepted facts owned by this exact edge.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegalizedScalarSuccessor {
    pub edge: EdgeId,
    pub target: BlockId,
    pub bindings: Vec<ValueBinding>,
    pub structural_bindings: Vec<LegalizedStructuralBinding>,
    pub work: std::sync::Arc<[WorkSettlement]>,
    pub cleanup_calls: std::sync::Arc<[(target_vocabulary::CallSiteOwner, LegalizedScalarCall)]>, // Ordinary calls owned by this edge, executed before successor binding.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LegalizedStructuralCaseSource {
    OperationResult {
        operation: OperationId,
        result: terminal_psi::StructuralOperationResult,
    },
    BlockParameter {
        block: BlockId,
        declaration: terminal_psi::StructuralParameterDeclaration,
    },
    Parameter {
        declaration: terminal_psi::StructuralParameterDeclaration,
    },
    BorrowedParameter {
        declaration: terminal_psi::StructuralParameterDeclaration,
    },
}

impl LegalizedStructuralCaseSource {
    pub fn place(&self) -> semantic_vocabulary::PlaceId {
        match self {
            Self::OperationResult { result, .. } => result.place,
            Self::BlockParameter { declaration, .. }
            | Self::Parameter { declaration }
            | Self::BorrowedParameter { declaration } => declaration.place,
        }
    }
    pub fn structural_type(&self) -> StructuralTypeId {
        match self {
            Self::OperationResult { result, .. } => result.structural_type,
            Self::BlockParameter { declaration, .. }
            | Self::Parameter { declaration }
            | Self::BorrowedParameter { declaration } => declaration.structural_type,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegalizedPrivilegeExitRegisters {
    pub source: PlaceId,
    pub access: terminal_psi::StructuralAccess,
    pub path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
    pub indices: std::sync::Arc<[crate::LegalizedRuntimeIndexOperand]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LegalizedScalarTerminator {
    EliminateEmpty {
        psi_edge: EdgeId,
        source: PlaceId,
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
        work: std::sync::Arc<[WorkSettlement]>,
        effect: EffectLink,
        ownership: std::sync::Arc<[OwnershipEvent]>,
    },
    InvokeNoNormal {
        psi_edge: EdgeId,
        call: std::sync::Arc<LegalizedScalarCall>,
        declared_result: operation_operands::values::AbstractFunctionResult, // Declared ABI result mechanics without a semantic receiving value.
        work: std::sync::Arc<[WorkSettlement]>,
        effect: EffectLink,
        ownership: std::sync::Arc<[OwnershipEvent]>,
    },
    ExternalCompletion {
        psi_edge: EdgeId,
        boundary: BoundaryMachineId,
        kind: semantic_vocabulary::ExternalCompletionKind,
        arguments: std::sync::Arc<[target_vocabulary::TargetUnitScalarCallArgument]>,
        binding: target_vocabulary::ExternalCompletionBinding,
        structural_arguments: std::sync::Arc<[terminal_psi::StructuralArgument]>,
        requirement_obligations: std::sync::Arc<[ObligationId]>,
        frontier_lower_bound: std::sync::Arc<[semantic_vocabulary::ClaimId]>,
        work: std::sync::Arc<[WorkSettlement]>,
        effect: EffectLink,
        ownership: std::sync::Arc<[OwnershipEvent]>,
    },
    Crash {
        psi_edge: semantic_vocabulary::EdgeId,
        cause: terminal_psi::CrashCause,
        site_guard: std::sync::Arc<[terminal_psi::CrashPredicateTerm]>,
        frontier_lower_bound: std::sync::Arc<[semantic_vocabulary::ClaimId]>,
        work: std::sync::Arc<[operation_evidence::provenance::WorkSettlement]>,
        effect: EffectLink,
        ownership: std::sync::Arc<[OwnershipEvent]>,
    },
    PrivilegeExit {
        psi_edge: semantic_vocabulary::EdgeId,
        machine_control: semantic_vocabulary::ServiceId,
        interrupt_control: semantic_vocabulary::ServiceId,
        kind: terminal_psi::PrivilegeExitKind,
        operands: std::sync::Arc<[ValueId]>,
        restored_registers: Option<LegalizedPrivilegeExitRegisters>,
        work: std::sync::Arc<[operation_evidence::provenance::WorkSettlement]>,
        effect: EffectLink,
        ownership: std::sync::Arc<[OwnershipEvent]>,
    },
    StructuralCase {
        psi_block: BlockId,
        source: LegalizedStructuralCaseSource,
        path: std::sync::Arc<[terminal_psi::StructuralPathSegment]>,
        indices: std::sync::Arc<[crate::LegalizedRuntimeIndexOperand]>,
        root_shape: calling_conventions::ValueShape,
        byte_offset: u32,
        layout: std::sync::Arc<calling_conventions::ConventionalSumLayout>,
        /// Pointer slots and referent-region byte size from the target case row.
        ///
        /// After dereferencing a pointer, `region_byte_size` is the pointed-to
        /// record's size, which may exceed `layout.shape.byte_size` when the
        /// sum is a nested field.
        pointer_slots: std::sync::Arc<[target_vocabulary::TargetCasePointerSlot]>,
        region_byte_size: u32,
        cases: std::sync::Arc<[super::LegalizedStructuralCaseSuccessor]>,
        effect: EffectLink,
        ownership: std::sync::Arc<[OwnershipEvent]>,
    },
    Return(LegalizedScalarReturn),
    ReturnCleanup {
        returned: LegalizedScalarReturn,
        calls: std::sync::Arc<[(target_vocabulary::CallSiteOwner, LegalizedScalarCall)]>,
    },
    Jump {
        successor: LegalizedScalarSuccessor,
        effect: EffectLink,
        ownership: std::sync::Arc<[OwnershipEvent]>,
    },
    Conditional {
        condition: ValueId,
        when_true: LegalizedScalarSuccessor,
        when_false: LegalizedScalarSuccessor,
        effect: EffectLink,
        ownership: std::sync::Arc<[OwnershipEvent]>,
    },
}

impl LegalizedScalarTerminator {
    pub fn checked_completion_call(&self) -> Option<LegalizedScalarCall> {
        let Self::ExternalCompletion {
            binding:
                target_vocabulary::ExternalCompletionBinding::Checked {
                    callee,
                    origin,
                    call_plan,
                },
            arguments,
            requirement_obligations,
            ..
        } = self
        else {
            return None;
        };
        Some(LegalizedScalarCall {
            suspension_crossing: None,
            descriptor_origins: std::sync::Arc::from([]),
            access_bindings: std::sync::Arc::from([]),
            source: origin.as_ref().clone(),
            target: target_vocabulary::AbstractCallTarget::Machine(*callee),
            call_plan: call_plan.clone(),
            arguments: arguments
                .iter()
                .map(LegalizedScalarArgument::from)
                .collect(),
            result_placement: None,
            structural_result: None,
            claim_transfers: std::sync::Arc::from([]),
            requirement_obligations: requirement_obligations.to_vec().into(),
            crash_continuations: std::sync::Arc::from([]),
        })
    }

    pub fn cleanup_calls(
        &self,
    ) -> impl Iterator<Item = &(target_vocabulary::CallSiteOwner, LegalizedScalarCall)> {
        let (direct, alternative, cases) = match self {
            Self::ReturnCleanup { calls, .. } => (calls.as_ref(), &[][..], &[][..]),
            Self::Jump { successor, .. } => (successor.cleanup_calls.as_ref(), &[][..], &[][..]),
            Self::Conditional {
                when_true,
                when_false,
                ..
            } => (
                when_true.cleanup_calls.as_ref(),
                when_false.cleanup_calls.as_ref(),
                &[][..],
            ),
            Self::StructuralCase { cases, .. } => (&[][..], &[][..], cases.as_ref()),
            Self::EliminateEmpty { .. }
            | Self::InvokeNoNormal { .. }
            | Self::ExternalCompletion { .. }
            | Self::Crash { .. }
            | Self::PrivilegeExit { .. }
            | Self::Return(_) => (&[][..], &[][..], &[][..]),
        };
        direct
            .iter()
            .chain(alternative)
            .chain(cases.iter().flat_map(|case| case.cleanup_calls.iter()))
    }

    pub fn references_value(&self, value: ValueId) -> bool {
        let call_references = |call: &LegalizedScalarCall| {
            call.target.selector() == Some(value)
                || call.arguments.iter().any(|argument| {
                    argument.scalar_source() == Some(value)
                        || matches!(argument, LegalizedScalarArgument::Structural { indices, .. }
                            if indices.iter().any(|index| index.operand.value == value))
                })
        };
        if self.cleanup_calls().any(|(_, call)| call_references(call)) {
            return true;
        }
        let binds = |successor: &LegalizedScalarSuccessor| {
            successor
                .bindings
                .iter()
                .any(|binding| binding.argument == value)
                || successor.structural_bindings.iter().any(|binding| {
                    binding
                        .indices
                        .iter()
                        .any(|index| index.operand.value == value)
                })
        };
        match self {
            Self::InvokeNoNormal { call, .. } => call_references(call),
            Self::ExternalCompletion {
                arguments,
                structural_arguments,
                ..
            } => {
                arguments
                    .iter()
                    .any(|argument| argument.source.source_value() == value)
                    || structural_arguments.iter().any(|argument| {
                        argument.path.iter().any(|segment| {
                            segment
                                .runtime_index()
                                .is_some_and(|(index, _)| index == value)
                        })
                    })
            }
            Self::EliminateEmpty { path, .. } => path.iter().any(|segment| match segment {
                terminal_psi::StructuralPathSegment::RuntimeIndex { index, .. } => *index == value,
                terminal_psi::StructuralPathSegment::AllElements
                | terminal_psi::StructuralPathSegment::Case(_)
                | terminal_psi::StructuralPathSegment::Field(_)
                | terminal_psi::StructuralPathSegment::FixedIndex(_)
                | terminal_psi::StructuralPathSegment::FixedRange { .. }
                | terminal_psi::StructuralPathSegment::RepresentationView { .. }
                | terminal_psi::StructuralPathSegment::Referent => false,
            }),
            Self::Crash { .. } => false,
            Self::PrivilegeExit {
                operands,
                restored_registers,
                ..
            } => {
                operands.contains(&value)
                    || restored_registers.as_ref().is_some_and(|regs| {
                        regs.indices
                            .iter()
                            .any(|index| index.operand.value == value)
                    })
            }
            Self::StructuralCase { cases, indices, .. } => {
                indices.iter().any(|index| index.operand.value == value)
                    || cases
                        .iter()
                        .flat_map(|case| case.structural_bindings.iter())
                        .any(|binding| {
                            binding
                                .indices
                                .iter()
                                .any(|index| index.operand.value == value)
                        })
            }
            Self::Return(returned) | Self::ReturnCleanup { returned, .. } => {
                matches!(returned.value,
                LegalizedScalarReturnValue::Value { value: returned, .. } if returned == value)
            }
            Self::Jump { successor, .. } => binds(successor),
            Self::Conditional {
                condition,
                when_true,
                when_false,
                ..
            } => *condition == value || binds(when_true) || binds(when_false),
        }
    }
}

pub use target_vocabulary::TargetDescriptorOrigin as LegalizedDescriptorOrigin;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LegalizedScalarReturnValue {
    Unit,
    SharedDescriptor {
        place: semantic_vocabulary::PlaceId,
    },
    StructuralParameter {
        place: semantic_vocabulary::PlaceId,
    },
    Structural {
        source: LegalizedStructuralCaseSource,
    },
    Value {
        value: ValueId,
        scalar_type: ClosedScalarType,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegalizedScalarReturn {
    pub edge: EdgeId,
    pub value: LegalizedScalarReturnValue,
    pub work: std::sync::Arc<[WorkSettlement]>,
    pub effect: EffectLink,
    pub ownership: std::sync::Arc<[OwnershipEvent]>,
}

impl LegalizedScalarSuccessor {
    pub fn structural_binding(
        &self,
        parameter: PlaceId,
    ) -> Option<&operation_operands::values::AbstractStructuralBinding> {
        self.structural_bindings
            .iter()
            .map(|binding| &binding.semantic)
            .find(|binding| binding.parameter == parameter)
    }
}

#[cfg(test)]
mod operand_visitor_tests {
    use super::*;
    use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
    use semantic_vocabulary::{CallableContractId, IntegerSign, PlaceId};

    fn dummy_call(
        target: target_vocabulary::AbstractCallTarget,
        argument: Option<ValueId>,
    ) -> LegalizedScalarCall {
        let u64_ty =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let shape = calling_conventions::ValueShape::for_closed_scalar(u64_ty).unwrap();
        let call_plan = evaluate_call_plan(
            CallingPolicy::Aapcs64,
            &CallSignature {
                parameters: if argument.is_some() {
                    vec![shape]
                } else {
                    Vec::new()
                },
                result: None,
            },
        )
        .unwrap();
        let placement = call_plan.parameters.first().cloned();
        LegalizedScalarCall {
            suspension_crossing: None,
            descriptor_origins: std::sync::Arc::from([]),
            access_bindings: std::sync::Arc::from([]),
            source: target_vocabulary::NativeCallOrigin::Authored,
            target,
            call_plan,
            arguments: argument
                .into_iter()
                .map(|value| LegalizedScalarArgument::Scalar {
                    source: operation_operands::values::AbstractResult {
                        value,
                        scalar_type: u64_ty.into(),
                    },
                    placement: placement.clone().unwrap(),
                })
                .collect(),
            result_placement: None,
            structural_result: None,
            claim_transfers: std::sync::Arc::from([]),
            requirement_obligations: std::sync::Arc::from([]),
            crash_continuations: std::sync::Arc::from([]),
        }
    }

    #[test]
    fn an_instruction_is_smaller_than_the_installation_call_pair() {
        assert!(size_of::<LegalizedScalarInstruction>() < size_of::<[LegalizedScalarCall; 2]>());
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn instruction_and_terminator_slots_exclude_large_call_payloads() {
        assert!(size_of::<LegalizedScalarInstruction>() < size_of::<LegalizedScalarCall>());
        assert!(
            size_of::<LegalizedScalarTerminator>()
                < size_of::<(
                    LegalizedScalarCall,
                    operation_operands::values::AbstractFunctionResult,
                )>()
        );
    }

    #[test]
    fn references_value_tracks_invoke_callable_selector_cleanup_calls_and_install_calls() {
        let callee_val = ValueId::new(10).unwrap();
        let cleanup_argument = ValueId::new(11).unwrap();
        let install_argument = ValueId::new(12).unwrap();
        let work_argument = ValueId::new(13).unwrap();
        let unused_val = ValueId::new(99).unwrap();

        let invoke_term = LegalizedScalarTerminator::InvokeNoNormal {
            psi_edge: EdgeId::new(1).unwrap(),
            call: std::sync::Arc::new(dummy_call(
                target_vocabulary::AbstractCallTarget::Callable {
                    callee: callee_val,
                    contract: CallableContractId::new(1).unwrap(),
                },
                None,
            )),
            declared_result: operation_operands::values::AbstractFunctionResult::Unit,
            work: Vec::new().into(),
            effect: EffectLink {
                input: 0,
                output: 1,
            },
            ownership: Vec::new().into(),
        };
        assert!(invoke_term.references_value(callee_val));
        assert!(!invoke_term.references_value(unused_val));

        let cleanup_term = LegalizedScalarTerminator::ReturnCleanup {
            returned: LegalizedScalarReturn {
                edge: EdgeId::new(2).unwrap(),
                value: LegalizedScalarReturnValue::Unit,
                work: Vec::new().into(),
                effect: EffectLink {
                    input: 1,
                    output: 2,
                },
                ownership: Vec::new().into(),
            },
            calls: vec![(
                target_vocabulary::CallSiteOwner::CleanupAction {
                    edge: EdgeId::new(2).unwrap(),
                    action_ordinal: 0,
                },
                dummy_call(
                    target_vocabulary::AbstractCallTarget::Machine(MachineId::new(2).unwrap()),
                    Some(cleanup_argument),
                ),
            )]
            .into(),
        };
        assert!(cleanup_term.references_value(cleanup_argument));
        assert!(!cleanup_term.references_value(unused_val));

        let install_instruction = LegalizedScalarInstruction {
            operation: OperationId::new(5).unwrap(),
            result: None,
            kind: LegalizedScalarInstructionKind::InstallStaticInterrupt {
                boundary: BoundaryMachineId::new(1).unwrap(),
                arguments: std::sync::Arc::from([]),
                indices: std::sync::Arc::from([]),
                calls: std::sync::Arc::new([
                    dummy_call(
                        target_vocabulary::AbstractCallTarget::Machine(MachineId::new(3).unwrap()),
                        Some(install_argument),
                    ),
                    dummy_call(
                        target_vocabulary::AbstractCallTarget::Machine(MachineId::new(4).unwrap()),
                        Some(work_argument),
                    ),
                ]),
            },
            work: Vec::new().into(),
            effect: EffectLink {
                input: 2,
                output: 3,
            },
            ownership: Vec::new().into(),
        };
        assert!(install_instruction.references_value(install_argument));
        assert!(install_instruction.references_value(work_argument));
        assert!(!install_instruction.references_value(unused_val));

        let read_instruction = LegalizedScalarInstruction {
            operation: OperationId::new(6).unwrap(),
            result: None,
            kind: LegalizedScalarInstructionKind::StructuralScalarFieldRead {
                source: terminal_psi::StructuralArgument {
                    place: PlaceId::new(1).unwrap(),
                    access: terminal_psi::StructuralAccess::SharedBorrow,
                    path: vec![terminal_psi::StructuralPathSegment::RuntimeIndex {
                        index: cleanup_argument,
                        obligation: ObligationId::new(1).unwrap(),
                    }]
                    .into(),
                },
                case: None,
                field: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
            },
            work: Vec::new().into(),
            effect: EffectLink {
                input: 3,
                output: 4,
            },
            ownership: Vec::new().into(),
        };
        assert!(read_instruction.references_value(cleanup_argument));
        assert!(!read_instruction.references_value(unused_val));
    }
}
