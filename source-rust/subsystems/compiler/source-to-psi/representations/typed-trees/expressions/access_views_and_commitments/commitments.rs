use crate::source_state::{data, types};
use arena::HandleSpan;

#[macro_export]
macro_rules! digest_commitment {
($(#[$attr:meta])* $name:ident) => {
    $(#[$attr])*
    #[derive(record_storage::Record)]
    pub struct $name([u8; 32]);

    impl $name {
        pub const fn from_digest(digest: [u8; 32]) -> Self {
            Self(digest)
        }

        pub const fn as_bytes(self) -> [u8; 32] {
            self.0
        }

        pub fn is_zero(self) -> bool {
            self.0 == [0; 32]
        }
    }
};
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct MachineSpecialization {
    pub template: symbols::SymbolHandle,
    pub template_parameters: HandleSpan<data::TypeParameter>,
    pub binding_application:
        crate::source_state::static_applications::StaticMachineApplicationHandle,
    pub instance: symbols::SymbolHandle,
    pub states: HandleSpan<CapturedMachineState>,
    pub conformance_arguments: Vec<symbols::SymbolHandle>,
    pub conformance_applications: Vec<ClosedConformanceApplication>,
    pub operand_region_formals: Vec<crate::source_state::type_identity::LifetimeParameterIdentity>,
}

#[derive(Debug, Clone, Default, record_storage::Record)]
pub struct ClosedConformanceApplication {
    pub declaration: symbols::SymbolHandle,
    pub trait_scope: crate::source_state::trait_definition::RetainedTraitScope,
    pub callable_application:
        crate::source_state::static_applications::StaticMachineApplicationHandle,
    pub arguments: Box<[crate::source_state::expression::StaticMachineArgument]>,
    pub lifetime_arguments: Vec<String>,
    pub type_arguments: Vec<String>,
    pub const_arguments: Vec<ClosedConformanceConstArgument>,
    pub machine_arguments: Vec<symbols::SymbolHandle>,
    pub trait_definition: symbols::SymbolHandle,
    pub trait_lifetime_arguments: Vec<String>,
    pub trait_arguments: Vec<String>,
    pub rows: Vec<ClosedConformanceRowIdentity>,
    pub report_fingerprint: u64,
    pub commitment: ClosedConformanceApplicationCommitment,
    pub identity_encoding: std::sync::Arc<[u8]>,
}

impl ClosedConformanceApplication {
    pub(crate) fn seal_encoding(&mut self, encoding: String) {
        use sha2::{Digest, Sha256};
        let mut fingerprint = wire::fnv1a::Fnv1a::new();
        fingerprint.string_framed(&encoding);
        let mut digest = Sha256::new();
        digest.update(b"OMEGA-TYPED-CONFORMANCE-APPLICATION\0");
        digest.update(encoding.as_bytes());
        self.report_fingerprint = fingerprint.finish();
        self.commitment =
            ClosedConformanceApplicationCommitment::from_digest(digest.finalize().into());
        self.identity_encoding = std::sync::Arc::from(encoding.into_bytes());
    }

    pub(crate) fn same_selection_metadata(&self, other: &Self) -> bool {
        self.declaration == other.declaration
            && self.lifetime_arguments == other.lifetime_arguments
            && self.type_arguments == other.type_arguments
            && self.const_arguments == other.const_arguments
            && self.machine_arguments == other.machine_arguments
            && self.trait_definition == other.trait_definition
            && self.trait_lifetime_arguments == other.trait_lifetime_arguments
            && self.trait_arguments == other.trait_arguments
            && self.rows == other.rows
            && self.report_fingerprint == other.report_fingerprint
            && self.commitment == other.commitment
            && self.identity_encoding == other.identity_encoding
    }
}

impl PartialEq for ClosedConformanceApplication {
    fn eq(&self, other: &Self) -> bool {
        self.arguments == other.arguments && self.same_selection_metadata(other)
    }
}

impl Eq for ClosedConformanceApplication {}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum ClosedConformanceConstArgument {
    Evaluated {
        parameter_carrier: types::TypeReferenceHandle,
        declared_carrier: types::TypeReferenceHandle,
        value: application_identity::const_value::CanonicalConstIdentity,
    },
    CallerExpression {
        parameter_carrier: types::TypeReferenceHandle,
        expression: types::TypeReferenceHandle,
    },
    CallerBinder {
        parameter_carrier: types::TypeReferenceHandle,
        binder: symbols::SymbolHandle,
        binder_carrier: types::TypeReferenceHandle,
    },
}

digest_commitment! {
    #[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
    ClosedConformanceApplicationCommitment
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ClosedConformanceRowIdentity {
    pub declaring_trait: symbols::SymbolHandle,
    pub requirement: symbols::SymbolHandle,
    pub realization_machine: symbols::SymbolHandle,
    pub realization_state: symbols::SymbolHandle,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClosedConformanceApplicationSite {
    Invocation {
        specialization: usize,
        application: usize,
    },
    Occurrence(crate::source_state::static_applications::StaticMachineApplicationHandle),
    TraitArgument(arena::Handle<TraitImplementationApplication>),
    ProductOperand(arena::Handle<crate::source_state::product_operand::ProductOperandApplication>),
    DataArgument(arena::Handle<DataImplementationApplication>),
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TraitImplementationApplication {
    pub source_scope: crate::source_state::trait_definition::RetainedTraitScope,
    pub parameter: symbols::SymbolHandle,
    pub argument: types::TypeReferenceHandle,
    pub supplying_application:
        crate::source_state::static_applications::StaticMachineApplicationHandle,
    pub application: ClosedConformanceApplication,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct DataImplementationApplication {
    pub source_application: types::TypeReferenceHandle,
    pub lexical_owner: symbols::SymbolHandle,
    pub parameter: symbols::SymbolHandle,
    pub argument: types::TypeReferenceHandle,
    pub supplying_application:
        crate::source_state::static_applications::StaticMachineApplicationHandle,
    pub application: ClosedConformanceApplication,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct CapturedMachineApplication {
    /// All demanded owned members and their lexical declarations at this map tuple.
    pub declarations: Vec<CapturedMachineDeclaration>,
    pub supplying_application:
        crate::source_state::static_applications::StaticMachineApplicationHandle,
    /// The exact lexical call when the map was supplied by an expression.
    pub supplying_call: crate::source_state::expression::ExpressionHandle,
    pub conformance_application: ClosedConformanceApplication,
    /// A demanded member with its own static parameters
    /// (`forward<const Count: u64>`) closed at one call's own arguments.
    pub closed_members: Vec<CapturedMemberClosure>,
}

/// The machine stage 04 generated from a captured member copy for the own
/// static arguments of one named call (`Selected::<3u64>::forward::<17u64>`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct CapturedMemberClosure {
    /// The named call's authored application, which keeps its own arguments.
    pub application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    /// The application that closed the copy; it binds the copy's own
    /// parameters to the call's arguments.
    pub closing: crate::source_state::static_applications::StaticMachineApplicationHandle,
    /// The copied member the arguments close.
    pub instance: symbols::SymbolHandle,
    /// The generated machine for those arguments.
    pub closed: symbols::SymbolHandle,
}

impl CapturedMachineApplication {
    /// The closed copy for a named call's own static arguments, if stage 04
    /// generated one for this member.
    pub fn closed_member(
        &self,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
        instance: symbols::SymbolHandle,
    ) -> Option<symbols::SymbolHandle> {
        self.closed_members
            .iter()
            .find(|closure| closure.application == application && closure.instance == instance)
            .map(|closure| closure.closed)
    }

    pub fn binding_application(
        &self,
    ) -> crate::source_state::static_applications::StaticMachineApplicationHandle {
        self.conformance_application.callable_application
    }

    pub fn declaration(
        &self,
        template: symbols::SymbolHandle,
    ) -> Result<Option<&CapturedMachineDeclaration>, &'static str> {
        let mut matching = self
            .declarations
            .iter()
            .filter(|body| body.template == template);
        let result = matching.next();
        if matching.next().is_some() {
            return Err("map application repeats a captured declaration");
        }
        Ok(result)
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct CapturedMachineDeclaration {
    pub template: symbols::SymbolHandle,
    pub instance: symbols::SymbolHandle,
    pub normalized_template_identity: String,
    pub states: HandleSpan<CapturedMachineState>,
    pub parameters: Vec<(symbols::SymbolHandle, symbols::SymbolHandle)>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct CapturedMachineState {
    pub template: symbols::SymbolHandle,
    pub instance: symbols::SymbolHandle,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct StaticRequirementDispatch {
    pub evidence_parameter: symbols::SymbolHandle,
    pub declaring_trait: symbols::SymbolHandle,
    pub requirement: symbols::SymbolHandle,
    pub realization_machine: symbols::SymbolHandle,
    pub realization_state: symbols::SymbolHandle,
}
