// Defines `FunctionFragmentObjectArtifactError`, its `Display` formatting, and `From`
// conversions from `installation_admission` and `published_object` error types.

use std::sync::Arc;

#[derive(Debug)]
pub enum FunctionFragmentObjectArtifactError {
    PhysicalSourceObservation(Arc<str>),
    CallableInvocation {
        detail: Arc<str>,
    },
    Source(published_object::RelocationFreeObjectContainerError),
    Unsupported(&'static str),
    UnaccountedOperation {
        machine: semantic_vocabulary::MachineId,
        operation_ordinal: usize,
        operation_description: Arc<str>,
    },
    Mismatch(&'static str),
    PrivateEntryRecipeConflict {
        identity: function_identity::MachineFunctionIdentity,
        detail: Arc<str>,
    },
    InstalledRelativeBranches {
        machine: semantic_vocabulary::MachineId,
        source: Arc<str>,
    },
    InstalledFaultSurface {
        machine: semantic_vocabulary::MachineId,
        instruction: selected_instructions::SelectedInstructionId,
        detail: Arc<str>,
    },
    InstalledMemorySource {
        machine: semantic_vocabulary::MachineId,
        operation: Option<semantic_vocabulary::OperationId>,
        reason: &'static str,
    },
    InstallationHelperReference {
        machine: semantic_vocabulary::MachineId,
        operation: semantic_vocabulary::OperationId,
        detail: Arc<str>,
    },
    InstallationResultDefinition {
        machine: semantic_vocabulary::MachineId,
        operation: semantic_vocabulary::OperationId,
        detail: Arc<str>,
    },
    StructuralSourceHome {
        machine: semantic_vocabulary::MachineId,
        place: semantic_vocabulary::PlaceId,
        reason: &'static str,
    },
    InstallationBacking {
        machine: semantic_vocabulary::MachineId,
        operation: semantic_vocabulary::OperationId,
        argument: Option<usize>,
        reason: &'static str,
        detail: Option<Arc<str>>,
    },
    PrivateFunctions(crate::ObjectStackError),
    ForeignCalls(published_object::ForeignCallPlacementError),
    NativeEntryBridge(physical_recipes::native_entry_bridge::NativeEntryBridgeError),
    PhysicalEntry(diagnostics::Diagnostic),
    NativeCodeLayout(machine_code::code_layout::NativeCodeLayoutError),
    Overflow,
}

impl std::fmt::Display for FunctionFragmentObjectArtifactError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::PhysicalSourceObservation(detail) => formatter.write_str(detail),
            Self::CallableInvocation { detail } => {
                write!(formatter, "callable invocation custody: {detail}")
            }
            Self::Source(error) => write!(formatter, "shared object replay: {error}"),
            Self::NativeEntryBridge(error) => write!(formatter, "native entry transport: {error}"),
            Self::PhysicalEntry(error) => error.fmt(formatter),
            Self::Unsupported(reason) | Self::Mismatch(reason) => formatter.write_str(reason),
            Self::PrivateEntryRecipeConflict { identity, detail } => write!(
                formatter,
                "private entry has conflicting original admission recipes for {identity:?}: {detail}"
            ),
            Self::InstalledRelativeBranches { machine, source } => write!(
                formatter,
                "installed handler {machine:?} relative control: {source}",
            ),
            Self::InstalledFaultSurface {
                machine,
                instruction,
                detail,
            } => write!(
                formatter,
                "installed handler {machine:?} instruction {instruction:?} has no software-fault exclusion: {detail}"
            ),
            Self::InstalledMemorySource {
                machine,
                operation,
                reason,
            } => write!(
                formatter,
                "installed handler {machine:?} operation {operation:?} has no closed RAM source: {reason}"
            ),
            Self::InstallationHelperReference {
                machine,
                operation,
                detail,
            } => write!(
                formatter,
                "installation checked helper receives a different runtime reference at {machine:?}/{operation:?}: {detail}",
            ),
            Self::InstallationResultDefinition {
                machine,
                operation,
                detail,
            } => write!(
                formatter,
                "installation refusal result is not preserved at {machine:?}/{operation:?}: {detail}",
            ),
            Self::StructuralSourceHome {
                machine,
                place,
                reason,
            } => write!(
                formatter,
                "structural source home at {machine:?}/{place:?}: {reason}",
            ),
            Self::InstallationBacking {
                machine,
                operation,
                argument,
                reason,
                detail,
            } => {
                write!(
                    formatter,
                    "installation activation backing at {machine:?}/{operation:?}, operand {argument:?}: {reason}"
                )?;
                if let Some(detail) = detail {
                    write!(formatter, "; {detail}")?;
                }
                Ok(())
            }
            Self::UnaccountedOperation {
                machine,
                operation_ordinal,
                operation_description,
            } => write!(
                formatter,
                "shared function {machine:?} contains an unaccounted operation at ordinal {operation_ordinal}: {operation_description}",
            ),
            Self::PrivateFunctions(error) => {
                write!(formatter, "compiler-private function custody: {error}")
            }
            Self::ForeignCalls(error) => {
                write!(formatter, "foreign-call custody: {error}")
            }
            Self::NativeCodeLayout(error) => {
                write!(formatter, "selected native instruction geometry: {error:?}")
            }
            Self::Overflow => {
                formatter.write_str("shared object coordinate exceeds supported size")
            }
        }
    }
}
impl From<installation_admission::cpu::Error> for FunctionFragmentObjectArtifactError {
    fn from(error: installation_admission::cpu::Error) -> Self {
        use installation_admission::cpu::Error as Source;
        match error {
            Source::Mismatch(reason) => Self::Mismatch(reason),
            Source::Unsupported(reason) => Self::Unsupported(reason),
            Source::SelectedOperand(reason) => reason.into(),
        }
    }
}

impl From<installation_admission::selected::Error> for FunctionFragmentObjectArtifactError {
    fn from(error: installation_admission::selected::Error) -> Self {
        use installation_admission::selected::Error as Source;
        match error {
            Source::Mismatch(reason) => Self::Mismatch(reason),
        }
    }
}
impl std::error::Error for FunctionFragmentObjectArtifactError {}

impl From<installation_admission::ram::Error> for FunctionFragmentObjectArtifactError {
    fn from(error: installation_admission::ram::Error) -> Self {
        match error {
            installation_admission::ram::Error::Mismatch(reason) => Self::Mismatch(reason),
            installation_admission::ram::Error::InstalledMemorySource {
                machine,
                operation,
                reason,
            } => Self::InstalledMemorySource {
                machine,
                operation,
                reason,
            },
        }
    }
}

impl From<published_object::BodyObjectError> for FunctionFragmentObjectArtifactError {
    fn from(error: published_object::BodyObjectError) -> Self {
        use published_object::BodyObjectError;
        match error {
            BodyObjectError::Mismatch(reason) => Self::Mismatch(reason),
            BodyObjectError::Unsupported(reason) => Self::Unsupported(reason),
            BodyObjectError::Overflow => Self::Overflow,
            BodyObjectError::NativeCodeLayout(error) => Self::NativeCodeLayout(error),
            BodyObjectError::ForeignCalls(error) => Self::ForeignCalls(error),
        }
    }
}
