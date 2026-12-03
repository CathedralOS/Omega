#![forbid(unsafe_code)]

/*
The records a target program is made of, without the program.

Native stage 04 lowers to target operations, then prepares the execution plan from
them; instruction selection and every later form carry many of the same
records (call contracts and argument sources, boundary realizations, call-site
owners, structural homes, value expressions). They are defined here, apart
from `TargetOperationPlan` and its control graph in `target-operations`, so a
later form can use the same record types without depending on the working
target-operation graph.

Prepared, selected and physical forms also share structural contracts, closed
scalar operands and function calling contracts here. Their canonical encoders
belong with these records; this crate contains no prepared instruction graph.
*/

pub use calling_conventions::MachineRegister;
pub use operation_evidence::completion_claims::CompletionClaimSource;
pub use operation_operands::values::{AbstractResult, ValueBinding};

pub mod calling;
pub mod facts;
pub mod operations;

pub use calling::{boundary, call_contracts, calls, function_abi};
pub use facts::{code_catalogs, execution_facts, provenance};
pub use operations::{arithmetic, case_slots, operation_records, scalar_operands, storage, values};

pub use boundary::{
    AccessorScalarAccessRealization, BoundaryByteSequenceArgument, BoundaryExecutionBinding,
    BoundaryRealization, BoundaryScalarArgument, BoundarySettlementBinding,
    BoundarySettlementRealization, ClaimCompletionOnlyRealization, CompilerBuiltinExecution,
    CompilerImport, DirectPortReadU8Realization, ExternalCompletionBinding,
    ExternalExecutionBinding, ForeignCallOperands, HostedExitProcessI32Realization,
    HostedReadByteRealization, HostedWriteByteI32Realization, IeeeFloatArithmeticOperation,
    IeeeFloatBinaryOperation, IeeeFloatIntegerCarrier, IeeeFloatRoundingDirection,
    IeeeFloatToIntegerDomain, LinuxWriteLineRealization, MetadataOnlyPortRealization,
    NativeBindingExecution, NativeBindingStack, NearestIeeeFloatArithmeticRealization,
    NormalizedForeignCallBinding, NormalizedForeignCallMechanism, NormalizedForeignExecution,
    NormalizedForeignScalarArgument, NormalizedForeignStructuralArgument,
    NormalizedSystemCallBinding, ProviderExecutionBinding, ProviderPlanReportIdentity,
    TableBindingSource, conventional_atomic_once_layout, conventional_atomic_once_layout_closed,
    conventional_float_class_layout,
};
pub use calling::fixed_activation::{
    FixedActivationAction, FixedActivationBinding, FixedActivationCall, FixedCallFrame, FixedCase,
    FixedField,
};
pub use calls::{
    MixedStructuralScalarFunctionAbi, NativeCallTarget, ScalarAbiValue, ScalarFunctionAbi,
    TargetAccessCallAssociation, TargetAccessCallBinding, TargetAccessInterpretation,
    TargetAccessViewInput, TargetBoundaryResult, TargetCallResult, TargetDescriptorOrigin,
    TargetNativeCallbackArgument, TargetStructuralResultContract, TargetUnitScalarArgumentSource,
    TargetUnitScalarCallArgument, selector_carrier_type,
};
pub use case_slots::TargetCasePointerSlot;
pub use operation_records::{
    NativeCallOrigin, TargetFloatResultPolicy, TargetInstallationCall,
    TargetStructuralRuntimeIndex, atomic_storage_integer_type, atomic_storage_integer_type_closed,
};
pub use operations::descriptor_input::DescriptorInputGuard;
pub use provenance::{
    CallSiteOwner, InstallationCallRole, ProgramEntryOrigin, TerminalPsiProvenance,
};
pub use storage::{
    ScalarParameterLocation, TargetStructuralHomeLayout, TargetStructuralHomeOrigin,
    TargetStructuralHomeRequirement, TargetUnitScalarHomeRequirement,
    TargetUnitWriteOnlyPrimitiveStoreSource,
};
pub use values::{
    ReferenceRoot, TargetBooleanExpression, TargetByteView, TargetElementView,
    TargetElementViewRegion, TargetIntegerExpression, TargetReferenceOrigin,
    TargetReferenceOriginBase, TargetReferenceResult, TargetScalarBlockValue,
    TargetScalarExpression, TargetScalarImmediate, TargetStructuralArgument,
    TargetStructuralArgumentSource, TargetStructuralParameter, TargetViewExtent,
};

pub use arithmetic::{SaturatingCarrier, SaturatingOperation, TrappingForm, TrappingOperation};
pub use call_contracts::{
    LegalizedBoundarySettlement, LegalizedCallUnitParameter, LegalizedStructuralContract,
};
pub use calling::call_validation::{LegalizedCallSourceError, LegalizedScalarCallShapeError};
pub use execution_facts::{NativeExecutionFacts, NativeExecutionFactsError, NativeExecutionRoots};
pub use function_abi::LegalizedFunctionAbi;
pub use scalar_operands::{
    LegalizedDescriptorOrigin, LegalizedNormalizedForeignCall, LegalizedRuntimeIndexOperand,
    LegalizedScalarArgument, LegalizedScalarCall, LegalizedStructuralCasePayload,
    LegalizedValueDefinition,
};
#[path = "publication/publication.rs"]
pub mod publication;
pub(crate) use ::wire::codec_bytes;
pub use code_catalogs::NativeCodeCatalogs;
pub use publication::{NativeByteLiteral, NativeFunctionPublication, NativePublicationFacts};
#[path = "identity/identity.rs"]
pub mod identity;
pub use identity::{
    encode_access_call_bindings, encode_call_binding, encode_call_plan, encode_external_execution,
    encode_hosted_read_byte_identity, encode_integer, encode_locator,
    encode_machine_function_identity, encode_native_callback_argument, encode_placement,
    encode_provider_execution, encode_register, encode_scalar_type, encode_shape, encode_work,
};
