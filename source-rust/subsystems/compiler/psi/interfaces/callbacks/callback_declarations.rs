// Arena-backed callback declaration roster, contract envelopes, entry resource fingerprints, and fail-closed defaults.

use std::sync::Arc;

use crate::{CheckedMachineDeclaration, NominalDeclarationIdentity};
use application_identity::callback_declarations::CallbackDeclaration;
use application_identity::callback_declarations::CallbackRegistrationDeclaration;
use arena::{Arena, Handle};

pub type CallbackUseId = Handle<CallbackUseDeclaration>;
pub type CallbackRequirementId = Handle<CallbackRequirementDeclaration>;

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CallbackDeclarationRoster {
    pub uses: Arena<CallbackUseDeclaration>,
    pub requirements: Arena<CallbackRequirementDeclaration>,
}

// `Result<..., Arc<str>>` fields default to explicit `Err` diagnostics in `Default`
// so an unpopulated callback requirement fails closed during validation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallbackRequirementDeclaration {
    pub owner: Result<NominalDeclarationIdentity, Arc<str>>,
    pub member: Result<NominalDeclarationIdentity, Arc<str>>,
    pub callable: Result<Arc<str>, Arc<str>>,
    pub is_boundary: bool,
}

impl Default for CallbackRequirementDeclaration {
    fn default() -> Self {
        Self {
            owner: Err("callback requirement has no declaration owner".into()),
            member: Err("callback requirement has no declaration member".into()),
            callable: Err("callback requirement has no callable identity".into()),
            is_boundary: false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CallbackContractEnvelope {
    pub report_fingerprint: u64,
    pub commitment: [u8; 32],
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CallbackContractRefinement {
    pub published: CallbackContractEnvelope,
    pub actual: CallbackContractEnvelope,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallbackEntryResources {
    pub machine: Result<NominalDeclarationIdentity, Arc<str>>,
    pub entry: Result<NominalDeclarationIdentity, Arc<str>>,
    pub contract: CallbackContractEnvelope,
    pub stack_report_fingerprint: u64,
    pub logical_work_report_fingerprint: u64,
    pub machine_state_report_fingerprint: u64,
    pub envelope_report_fingerprint: u64,
}

impl Default for CallbackEntryResources {
    fn default() -> Self {
        Self {
            machine: Err("callback entry has no machine declaration".into()),
            entry: Err("callback entry has no entry declaration".into()),
            contract: CallbackContractEnvelope::default(),
            stack_report_fingerprint: 0,
            logical_work_report_fingerprint: 0,
            machine_state_report_fingerprint: 0,
            envelope_report_fingerprint: 0,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallbackUseDeclaration {
    pub application_index: u32, // Links this use record to its corresponding `TerminalCallbackApplication`.
    pub static_machine_ordinal: u32, // Static-machine parameter slot on the registrar.
    pub registration: Result<CallbackRegistrationDeclaration, Arc<str>>, // Defaults to `Err` so missing registrations fail closed.
    pub registration_declaration: Result<NominalDeclarationIdentity, Arc<str>>,
    pub requirement: CallbackRequirementId, // Arena handle into `CallbackDeclarationRoster::requirements`.
    pub requirement_overload: Arc<str>,
    pub published: CallbackContractEnvelope,
    pub actual: CallbackContractEnvelope,
    pub refinement: CallbackContractRefinement,
    pub entry: Option<CallbackEntryResources>, // Present when the callback has a checked entry with resource envelopes.
    pub selected_declaration: Result<CheckedMachineDeclaration, Arc<str>>,
    pub selected_entry: Result<NominalDeclarationIdentity, Arc<str>>,
}

impl Default for CallbackUseDeclaration {
    fn default() -> Self {
        Self {
            application_index: 0,
            static_machine_ordinal: 0,
            registration: Err("callback use has no registration declaration".into()),
            registration_declaration: Err("callback use has no registration owner".into()),
            requirement: Handle::default(),
            requirement_overload: Arc::from(""),
            published: CallbackContractEnvelope::default(),
            actual: CallbackContractEnvelope::default(),
            refinement: CallbackContractRefinement::default(),
            entry: None,
            selected_declaration: Err("callback use has no selected declaration".into()),
            selected_entry: Err("callback use has no selected entry".into()),
        }
    }
}

impl CallbackDeclarationRoster {
    pub fn declaration<'a>(&self, usage: &'a CallbackUseDeclaration) -> CallbackDeclaration<'a> {
        CallbackDeclaration {
            registration: usage.registration.clone().map_err(|err| err.to_string()),
            satisfaction_is_boundary: self.requirements.get(usage.requirement).is_boundary,
            has_checked_entry: usage.entry.is_some(),
            requirement_overload: &usage.requirement_overload,
        }
    }
}
