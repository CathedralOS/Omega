// Defines task activation origins, frame/crossing demands, and canonical
// `ActivationStorage` operand matching for scheduled and caller-owned activations.
use crate::TerminalIdentityIndex;
use semantic_vocabulary::{ScalarType, StructuralTypeId};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TerminalTaskStartOperation {
    Start,
    TryStart,
}

/// Who owns execution is separate from the frames that must survive a park.
/// Only scheduled tasks select a TaskRuntime provider.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalActivationOrigin {
    TaskRuntime(TerminalTaskRuntimeSelection),
    Caller(TerminalPreparedActivationEntry),
}

impl TerminalActivationOrigin {
    pub const fn storage(&self) -> TerminalActivationStorage {
        match self {
            Self::TaskRuntime(selection) => selection.storage,
            Self::Caller(entry) => entry.storage,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalTaskRuntimeSelection {
    pub operation: TerminalTaskStartOperation,
    pub requirement_callable_identity: TerminalIdentityIndex,
    pub requirement_owner_path: TerminalIdentityIndex,
    pub requirement_owner_package: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub requirement_in_scope: bool,
    pub authored_requirement_identity: TerminalIdentityIndex,
    pub storage: TerminalActivationStorage,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TerminalPreparedActivationEntry {
    pub preparation: semantic_vocabulary::BoundaryMachineId,
    pub entry_machine: semantic_vocabulary::MachineId,
    pub storage: TerminalActivationStorage,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TerminalActivationStorage {
    Fixed,
    Split,
}

struct CachedActivationStorage {
    canonical_value: Option<application_identity::const_value::CanonicalConstValue>,
    application_key: Option<std::sync::Arc<str>>,
    index_key: Option<std::sync::Arc<str>>,
    const_name_operand: std::sync::Arc<str>,
}

impl TerminalActivationStorage {
    // Cache the canonical `ActivationStorage` identity strings once per variant
    // so repeated operand and core-argument checks avoid re-encoding.
    fn cached(self) -> &'static CachedActivationStorage {
        static FIXED: std::sync::OnceLock<CachedActivationStorage> = std::sync::OnceLock::new();
        static SPLIT: std::sync::OnceLock<CachedActivationStorage> = std::sync::OnceLock::new();
        let slot = match self {
            Self::Fixed => &FIXED,
            Self::Split => &SPLIT,
        };
        slot.get_or_init(|| {
            use application_identity::const_value::{
                CanonicalConstValue, DecodedCanonicalConstValue,
            };
            use application_identity::type_identity::{
                encoding::{atom, compound},
                vocabulary::{IndexForm, Label, TypeForm},
            };
            let name = Self::core_name("ActivationStorage");
            let carrier = compound(TypeForm::Named, [atom(Label::Name, &name)]);
            let value = DecodedCanonicalConstValue::Variant {
                type_name: "ActivationStorage".into(),
                case_name: self.case_name().into(),
                fields: Vec::new(),
            };
            let canonical_value = CanonicalConstValue::from_decoded_in_type(&carrier, &value, "");
            let application_key = canonical_value
                .as_ref()
                .and_then(|value| value.application_identity())
                .map(std::sync::Arc::from);
            let index_key = canonical_value
                .as_ref()
                .and_then(|value| value.index_identity())
                .map(std::sync::Arc::from);
            let case = Self::core_name(&format!("ActivationStorage::{}", self.case_name()));
            let const_name_operand = std::sync::Arc::from(atom(IndexForm::ConstName, &case));
            CachedActivationStorage {
                canonical_value,
                application_key,
                index_key,
                const_name_operand,
            }
        })
    }

    /// Close the same core enum value the source supplies to the plan binder.
    /// Neither a display spelling nor a case of another enum selects storage.
    pub fn from_core_argument(argument: &str) -> Option<Self> {
        [Self::Fixed, Self::Split]
            .into_iter()
            .find(|mode| mode.cached().application_key.as_deref() == Some(argument))
    }

    pub fn decode_core_argument(
        argument: &str,
    ) -> Option<(Self, application_identity::const_value::CanonicalConstValue)> {
        [Self::Fixed, Self::Split].into_iter().find_map(|mode| {
            let cached = mode.cached();
            (cached.application_key.as_deref() == Some(argument))
                .then(|| cached.canonical_value.clone().map(|value| (mode, value)))
                .flatten()
        })
    }

    fn case_name(self) -> &'static str {
        match self {
            Self::Fixed => "Fixed",
            Self::Split => "Split",
        }
    }

    fn core_name(path: &str) -> String {
        use application_identity::type_identity::{
            encoding::{atom, bare, compound},
            vocabulary::{Label, NameForm, OwnerForm},
        };
        compound(
            NameForm::Nominal,
            [bare(OwnerForm::Toolchain), atom(Label::Path, path)],
        )
    }

    /// A source type can name the core case directly or carry its evaluated
    /// value after constant substitution. Both must designate this exact case.
    pub fn matches_type_operand(self, operand: &str) -> bool {
        let cached = self.cached();
        operand == cached.const_name_operand.as_ref()
            || cached.index_key.as_deref() == Some(operand)
    }

    /// The storage binder is a typed enum constant. A commitment to a machine
    /// application includes its checked carrier and encoded value, not a key
    /// printed for a requirement's operands.
    pub fn canonical_value(self) -> Option<application_identity::const_value::CanonicalConstValue> {
        self.cached().canonical_value.clone()
    }
}

impl TerminalPreparedActivationEntry {
    /// The checked prepare application, not a service name or the program's
    /// root entry, determines which child this code ID is allowed to start.
    /// This checks the link only; it neither admits a plan nor grants backing.
    pub fn selected_body(self, module: &crate::TerminalModule) -> Option<&crate::TerminalMachine> {
        let binding = module
            .boundary_machine(self.preparation)?
            .declaration
            .as_ref()?;
        if binding.execution
            != crate::CheckedBoundaryExecution::OwnedActivation(
                language_core::sealed_intrinsics::ActivationOperation::Prepare,
            )
        {
            return None;
        }
        let [
            crate::ClosedReachArgument::Type(_),
            crate::ClosedReachArgument::Type(_),
            entry @ crate::ClosedReachArgument::Machine { .. },
            crate::ClosedReachArgument::Const(plan),
        ] = binding.method_arguments.as_slice()
        else {
            return None;
        };
        if TerminalActivationStorage::from_core_argument(module.identities.text(*plan)?)?
            != self.storage
        {
            return None;
        }
        entry.checked_body(module, self.entry_machine)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TerminalTaskValueType {
    Unit,
    Scalar(ScalarType),
    Structural(StructuralTypeId),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalTaskSignatureValue {
    pub value_type: TerminalTaskValueType,
    pub normalized_identity: TerminalIdentityIndex,
    pub is_mutable: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TerminalTaskCarryStorage {
    Persistent,
    Parameter,
    Local,
    CallArgument,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalTaskLiveCarry {
    pub place: u64,
    pub value_type: u64,
    pub storage: TerminalTaskCarryStorage,
    pub claims: Vec<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalTaskSuspensionCrossing {
    pub identity: u64,
    pub live_carry: Vec<TerminalTaskLiveCarry>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalTaskResidentValue {
    pub value_type: TerminalTaskValueType,
    pub normalized_identity: TerminalIdentityIndex,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalTaskFrameState {
    pub state: TerminalIdentityIndex,
    pub resident: Vec<TerminalTaskResidentValue>,
    pub crossing_arguments: Vec<Vec<TerminalTaskResidentValue>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalTaskFrameCall {
    pub callee: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TerminalTaskUnresolvedCallKind {
    UnresolvedTarget,
    NonCheckedSupply,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalTaskUnresolvedCall {
    pub state: TerminalIdentityIndex,
    pub statement_index: u32,
    pub call_ordinal: u32,
    pub kind: TerminalTaskUnresolvedCallKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalTaskFrame {
    pub identity: u64,
    pub machine_callable_identity: TerminalIdentityIndex,
    pub entry: TerminalIdentityIndex,
    pub may_suspend: bool,
    pub states: Vec<TerminalTaskFrameState>,
    pub calls: Vec<TerminalTaskFrameCall>,
    pub unresolved_calls: Vec<TerminalTaskUnresolvedCall>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalTaskActivationDemand {
    pub origin: TerminalActivationOrigin,
    pub report_fingerprint: u64,
    pub machine_callable_identity: TerminalIdentityIndex,
    pub entry: TerminalIdentityIndex,
    pub entry_report_fingerprint: u64,
    pub contract_report_fingerprint: u64,
    pub specialization_commitment: [u8; 32],
    pub specialization_report_fingerprint: u64,
    pub may_suspend: bool,
    pub may_block: bool,
    pub cancellation_required: bool,
    pub signature_arguments: Vec<TerminalTaskSignatureValue>,
    pub signature_outcome: TerminalTaskSignatureValue,
    pub root_frame: u64, // Matches one entry's `identity` in `frames`.
    pub frames: Vec<TerminalTaskFrame>,
    pub crossings: Vec<TerminalTaskSuspensionCrossing>,
}

impl TerminalTaskActivationDemand {
    pub const fn storage(&self) -> TerminalActivationStorage {
        self.origin.storage()
    }
}
