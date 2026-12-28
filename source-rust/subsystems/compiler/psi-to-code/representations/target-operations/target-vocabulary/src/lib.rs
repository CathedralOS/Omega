#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// `target-vocabulary` holds the shared record types that make up a target-lowered
// program, without the program graph itself. Native stage 04 lowers Terminal Psi
// to target operations and then prepares execution plans from them; instruction
// selection and every later native form (prepared, selected, and physical) reuse
// these exact records — calling contracts, argument sources, boundary realizations,
// call-site owners, structural homes, value expressions, sealed publication rosters,
// and their canonical byte encoders. Defining them here lets every downstream stage
// share one vocabulary and one canonical encoding without taking a dependency on
// the mutable target-operation graph in `target-operations`.

// Scope boundary: this crate intentionally contains no `TargetOperationPlan`, no
// target-operation control-flow graph, and no prepared instruction graph. Those
// graph containers live in `target-operations` and the downstream lowering crates.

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
    HostedWriteByteI32Realization, IeeeFloatArithmeticOperation, IeeeFloatBinaryOperation,
    IeeeFloatIntegerCarrier, IeeeFloatRoundingDirection, IeeeFloatToIntegerDomain,
    LinuxWriteLineRealization, MetadataOnlyPortRealization, NativeBindingExecution,
    NativeBindingStack, NearestIeeeFloatArithmeticRealization, NormalizedForeignCallBinding,
    NormalizedForeignCallMechanism, NormalizedForeignExecution, NormalizedForeignScalarArgument,
    NormalizedForeignStructuralArgument, NormalizedSystemCallBinding, ProviderExecutionBinding,
    ProviderPlanReportIdentity, TableBindingSource, conventional_atomic_once_layout_closed,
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
    TargetNativeCallbackArgument, TargetStructuralCallResult, TargetStructuralResultContract,
    TargetUnitScalarArgumentSource, TargetUnitScalarCallArgument, selector_carrier_type,
};
pub use case_slots::TargetCasePointerSlot;
pub use operation_records::{
    NativeCallOrigin, TargetFloatResultPolicy, TargetInstallationCall,
    TargetStructuralRuntimeIndex, atomic_storage_integer_type, atomic_storage_integer_type_closed,
};
pub use operations::descriptor_input::DescriptorInputGuard;
pub use provenance::{CallSiteOwner, InstallationCallRole, TerminalPsiProvenance};
pub use storage::{
    ScalarParameterLocation, TargetStructuralHomeLayout, TargetStructuralHomeOrigin,
    TargetStructuralHomeRequirement, TargetUnitScalarHomeRequirement,
    TargetUnitWriteOnlyPrimitiveStoreSource,
};
pub use values::{
    CoreResidentAddressSource, CoreResidentValueSource, PointerSlot, ReferenceRoot,
    StructuralArgumentDerivation, TargetBooleanExpression, TargetBooleanOperand, TargetByteView,
    TargetElementView, TargetElementViewRegion, TargetIntegerExpression, TargetIntegerOperand,
    TargetReferenceOrigin, TargetReferenceOriginBase, TargetReferenceResult,
    TargetScalarBlockValue, TargetScalarExpression, TargetScalarImmediate,
    TargetStructuralArgument, TargetStructuralArgumentSource, TargetStructuralParameter,
    TargetViewExtent,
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
    encode_integer, encode_locator, encode_machine_function_identity,
    encode_native_callback_argument, encode_placement, encode_provider_execution, encode_register,
    encode_scalar_type, encode_shape, encode_work,
};

mod entry_signature;
pub mod foreign_calls;
mod physical_contract;
pub mod program_entry;
pub mod provider_plans;
pub use entry_signature::{ProgramEntryExtentFieldRole, ProgramEntryResultSignature};
pub use entry_signature::{ProgramEntryExtentValueLayout, SelectedProgramEntrySignature};
pub use entry_signature::{ProgramEntrySignatureIdentity, ProgramEntryVisibleParameterSignature};
pub use physical_contract::ProgramEntryPhysicalContractPlan;
pub use target::ProgramStorageEntryRootRole;
