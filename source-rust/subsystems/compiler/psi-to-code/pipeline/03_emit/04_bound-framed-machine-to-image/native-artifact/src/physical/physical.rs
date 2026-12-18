// We define the native physical evidence model and its scoped constructors.
// `projection` distills an optimized abstract plan and D29 coverage into a
// `NativeOptimizationProjection` of surviving operator and boundary occurrences,
// wrapped in a `ValidatedOptimizedNativePhysicalEvidenceScope` (with an
// optional `FragmentPublicationBinding` when emitted via fragment publication).
// `derivation` then maps every surviving occurrence to a `NativePhysicalChild`
// pairing its semantic parent (`PhysicalChildParent`), three-tier byte spans
// (`machine_spans`, `object_spans`, `final_image_spans`), content digests, and
// `PhysicalRelocationDisposition`, plus any separately linked
// `PrivatePhysicalEvidence` namespaces. Anything that cannot be proven surfaces
// explicitly as a `NativePhysicalEvidenceGap` instead of being silently dropped.

// Every record field in this module stays private and constructors remain
// module-private or `pub(crate)` so replay paths and external crates can read
// evidence or unpack `NativePhysicalChildParts`, but cannot manufacture
// optimizer projections, scopes, or derived physical custody outside our
// validated derivation pipeline.

pub(crate) mod derivation;
mod fragment_publication;
mod originals;
pub use originals::{NativePhysicalOriginals, PrivatePhysicalOriginal};
pub(crate) mod identity_bytes;
#[path = "operator_applications/operator_applications.rs"]
mod operator_applications;
mod projection;

use crate::NativeSelectedProviderPlanDigest;
use boundary_applications::OperatorApplicationCoverageRef;
pub use derivation::NativePhysicalEvidenceDerivation;
pub(crate) use derivation::derive_physical_evidence;
pub(crate) use fragment_publication::derive_scope as derive_fragment_publication_scope;
use optimization_core::{
    NativeOptimizationProjectionIdentity, OptimizationSelectionIdentity, OptimizationUnitIdentity,
    OptimizedBoundaryOccurrenceIdentity, OptimizedOperatorOccurrenceIdentity,
};
use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId, ServiceId};
use target::NativeTarget;
use target_vocabulary::{
    BoundaryRealization, BoundaryScalarArgument, CallSiteOwner, NormalizedForeignCallBinding,
    ProviderExecutionBinding,
};
use terminal_psi::TerminalPsiIdentity;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NativeByteSpan {
    offset: usize, // Byte offset within the owning function, object `.text`, or final image.
    byte_count: usize, // Exact byte length of the covered instruction interval.
}

impl NativeByteSpan {
    pub const fn from_replayed_parts(offset: usize, byte_count: usize) -> Self {
        Self { offset, byte_count }
    }

    pub const fn offset(self) -> usize {
        self.offset
    }

    pub const fn byte_count(self) -> usize {
        self.byte_count
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum NativeCompilerBuiltinCatalogIdentity {
    HostedV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OptimizedBoundaryOccurrence {
    terminal: TerminalPsiIdentity, // Owning Terminal Psi module identity.
    machine: MachineId,            // Machine containing this boundary invocation.
    invocation_site: semantic_vocabulary::InvocationSite, // Exact call, completion, invoke, or cleanup site.
    boundary: BoundaryMachineId, // Target boundary machine invoked at `invocation_site`.
    operation_ordinal: usize,    // Index in the machine's post-optimization source-occurrence list.
    identity: OptimizedBoundaryOccurrenceIdentity, // Canonical identity derived from authority + site coordinates.
}

impl OptimizedBoundaryOccurrence {
    pub const fn terminal(&self) -> TerminalPsiIdentity {
        self.terminal
    }

    pub const fn machine(&self) -> MachineId {
        self.machine
    }

    pub const fn operation(&self) -> Option<OperationId> {
        self.invocation_site.operation()
    }

    pub const fn invocation_site(&self) -> semantic_vocabulary::InvocationSite {
        self.invocation_site
    }

    pub const fn boundary(&self) -> BoundaryMachineId {
        self.boundary
    }

    pub const fn operation_ordinal(&self) -> usize {
        self.operation_ordinal
    }

    pub const fn identity(&self) -> OptimizedBoundaryOccurrenceIdentity {
        self.identity
    }

    pub fn label(&self) -> String {
        format!(
            "boundary occurrence on machine {} site {} boundary {} ordinal {}",
            self.machine, self.invocation_site, self.boundary, self.operation_ordinal
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OptimizedOperatorOccurrence {
    terminal: TerminalPsiIdentity, // Owning Terminal Psi module identity.
    machine: MachineId,            // Machine containing this surviving D29 operator.
    operation: OperationId,        // Module-wide unique Terminal operation ID for this D29 demand.
    operation_ordinal: usize, // Index in the machine's post-optimization source-occurrence list.
    identity: OptimizedOperatorOccurrenceIdentity, // Canonical identity derived from authority + operation coordinates.
}

impl OptimizedOperatorOccurrence {
    pub const fn machine(&self) -> MachineId {
        self.machine
    }

    pub const fn operation(&self) -> OperationId {
        self.operation
    }

    pub const fn operation_ordinal(&self) -> usize {
        self.operation_ordinal
    }

    pub const fn identity(&self) -> OptimizedOperatorOccurrenceIdentity {
        self.identity
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeOptimizationProjection {
    terminal: TerminalPsiIdentity, // Terminal Psi identity shared by every retained occurrence.
    operator_occurrences: Vec<OptimizedOperatorOccurrence>, // Surviving D29 operator occurrences; must be unique.
    boundary_occurrences: Vec<OptimizedBoundaryOccurrence>, // Surviving boundary occurrences; must be unique.
    identity: NativeOptimizationProjectionIdentity, // Canonical commitment over authority, coverage, and both rosters.
}

impl NativeOptimizationProjection {
    pub const fn terminal(&self) -> TerminalPsiIdentity {
        self.terminal
    }

    pub(crate) fn boundary_occurrences(&self) -> &[OptimizedBoundaryOccurrence] {
        &self.boundary_occurrences
    }

    pub(crate) fn operator_occurrences(&self) -> &[OptimizedOperatorOccurrence] {
        &self.operator_occurrences
    }

    pub const fn identity(&self) -> NativeOptimizationProjectionIdentity {
        self.identity
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedOptimizedNativePhysicalEvidenceScope {
    selection: OptimizationSelectionIdentity, // Validated optimization pass selection identity.
    final_unit: OptimizationUnitIdentity, // Post-optimization unit identity bound to `projection`.
    boundary_application_coverage: [u8; 32], // Digest of the validated D29 boundary-application coverage.
    projection: NativeOptimizationProjection, // Surviving operator and boundary occurrence rosters.
    publication: Option<self::fragment_publication::FragmentPublicationBinding>, // Present only on fragment-published routes.
    identity: [u8; 32], // Domain-separated scope digest (re-wrapped when `publication` is attached).
}

impl ValidatedOptimizedNativePhysicalEvidenceScope {
    pub const fn projection(&self) -> &NativeOptimizationProjection {
        &self.projection
    }

    pub const fn identity(&self) -> &[u8; 32] {
        &self.identity
    }

    const fn boundary_application_coverage(&self) -> &[u8; 32] {
        &self.boundary_application_coverage
    }

    const fn fragment_publication(
        &self,
    ) -> Option<&self::fragment_publication::FragmentPublicationBinding> {
        self.publication.as_ref()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryTraitSettlement {
    occurrence: OptimizedBoundaryOccurrence,
    requirement_identity: String,
    selected_supply: NativeSelectedSupply,
    target: NativeTarget,
    role: BoundaryTraitSettlementRole,
    identity: [u8; 32],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum NativeSelectedSupply {
    FixedActivation(target_vocabulary::FixedActivationBinding),
    ProviderPlan(NativeSelectedProviderPlanDigest),
    NativeBinding([u8; 32]),
}

impl From<NativeSelectedProviderPlanDigest> for NativeSelectedSupply {
    fn from(plan: NativeSelectedProviderPlanDigest) -> Self {
        Self::ProviderPlan(plan)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum CompilerBuiltinScalarArgument {
    Immediate(BoundaryScalarArgument),
    RuntimeScalar(machine_code::ForeignCallScalarArgumentRecord),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum CompilerBuiltinResult {
    Unit,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum BoundaryTraitSettlementRole {
    CompilerBuiltin {
        catalog: NativeCompilerBuiltinCatalogIdentity,
        execution: target_vocabulary::CompilerBuiltinExecution,
        realization: BoundaryRealization,
        scalar_argument: Option<CompilerBuiltinScalarArgument>,
        result: CompilerBuiltinResult,
    },
    External {
        execution: target_vocabulary::ExternalExecutionBinding,
        realization: NormalizedForeignCallBinding,
    },
    AdmittedProviderSettlement {
        execution: ProviderExecutionBinding,
        settlement: machine_code::BoundarySettlementRecord,
        port_effect: Option<machine_code::PortEffectRecord>,
    },
    InstalledProviderInternalCall {
        boundary: BoundaryMachineId,
        provider_declaration: String,
        provider_identity: String,
        candidate_identity: String,
        call: BoundaryInternalCallCustody,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum BoundaryInternalCallCustody {
    Unit {
        owner: CallSiteOwner,
        target: MachineId,
        call_field_offset: usize,
        active_frame_bytes: u32,
        transient_bytes: u32,
        caller_live_bytes: u32,
    },
    Scalar {
        owner: CallSiteOwner,
        target: MachineId,
        call_field_offset: usize,
        caller_live_bytes: u32,
    },
}

impl BoundaryTraitSettlement {
    pub const fn identity(&self) -> &[u8; 32] {
        &self.identity
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PhysicalChildParent {
    OperatorApplicationCoverage(OperatorApplicationCoverageRef),
    BoundaryTraitSettlement(BoundaryTraitSettlement),
}

impl PhysicalChildParent {
    pub const fn identity(&self) -> [u8; 32] {
        match self {
            Self::OperatorApplicationCoverage(reference) => *reference.coverage().as_bytes(),
            Self::BoundaryTraitSettlement(settlement) => *settlement.identity(),
        }
    }

    pub const fn role_tag(&self) -> u8 {
        match self {
            Self::OperatorApplicationCoverage(_) => 1,
            Self::BoundaryTraitSettlement(_) => 2,
        }
    }

    pub(crate) fn owns_occurrence(
        &self,
        terminal: TerminalPsiIdentity,
        occurrence: NativePhysicalOccurrence,
    ) -> bool {
        match self {
            Self::OperatorApplicationCoverage(_) => {
                matches!(occurrence, NativePhysicalOccurrence::Operator(_))
            }
            Self::BoundaryTraitSettlement(settlement) => {
                settlement.occurrence.terminal() == terminal
                    && occurrence
                        == NativePhysicalOccurrence::Boundary(settlement.occurrence.identity())
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PhysicalRelocationDisposition {
    DirectInstructionBytes,
    ResolvedInternalCall,
    UnresolvedNormalizedForeignCall(NormalizedForeignCallRelocation),
    UnresolvedNormalizedForeignCallImportField(NormalizedForeignCallImportField),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NormalizedForeignCallRelocation {
    locator_identity: [u8; 32],
    boundary_plan_identity: [u8; 32],
    object_symbol: native_object::ObjectSymbolHandle,
    origin: native_object::RelocationOrigin,
    offset: usize,
    byte_width: usize,
    addend: i64,
    kind: native_object::RelocationKind,
    callbacks: Vec<NormalizedForeignCallbackRelocations>,
    final_image_symbol_identity: [u8; 32],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NormalizedForeignCallbackRelocations {
    X86_64Relative32 {
        callback_function: function_identity::MachineFunctionIdentity,
        relocation: NormalizedForeignCallbackRelocation,
    },
    Aarch64PageAddress {
        callback_function: function_identity::MachineFunctionIdentity,
        page: NormalizedForeignCallbackRelocation,
        page_offset: NormalizedForeignCallbackRelocation,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NormalizedForeignCallbackRelocation {
    object_symbol: native_object::ObjectSymbolHandle,
    origin: native_object::RelocationOrigin,
    offset: usize,
    byte_width: usize,
    addend: i64,
    kind: native_object::RelocationKind,
}

macro_rules! copied_accessors {
    ($($name:ident : $ty:ty),* $(,)?) => {
        $(
            pub const fn $name(&self) -> $ty {
                self.$name
            }
        )*
    };
}

impl NormalizedForeignCallbackRelocation {
    copied_accessors! {
        object_symbol: native_object::ObjectSymbolHandle,
        origin: native_object::RelocationOrigin,
        offset: usize,
        byte_width: usize,
        addend: i64,
        kind: native_object::RelocationKind,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NormalizedForeignCallImportField {
    locator_identity: [u8; 32],
    boundary_plan_identity: [u8; 32],
    caller: MachineId,
    invocation_site: semantic_vocabulary::InvocationSite,
    boundary: BoundaryMachineId,
    ordinal: u32,
    object_symbol: native_object::ObjectLocalSymbolId,
    offset: usize,
    byte_width: usize,
    addend: i64,
    kind: native_object::RelocationKind,
    final_image_symbol_identity: [u8; 32],
}

impl NormalizedForeignCallImportField {
    pub const fn locator_identity(&self) -> &[u8; 32] {
        &self.locator_identity
    }

    pub const fn boundary_plan_identity(&self) -> &[u8; 32] {
        &self.boundary_plan_identity
    }

    pub const fn caller(&self) -> MachineId {
        self.caller
    }

    pub const fn invocation_site(&self) -> semantic_vocabulary::InvocationSite {
        self.invocation_site
    }

    pub const fn boundary(&self) -> BoundaryMachineId {
        self.boundary
    }

    pub const fn ordinal(&self) -> u32 {
        self.ordinal
    }

    pub const fn object_symbol(&self) -> native_object::ObjectLocalSymbolId {
        self.object_symbol
    }

    pub const fn offset(&self) -> usize {
        self.offset
    }

    pub const fn byte_width(&self) -> usize {
        self.byte_width
    }

    pub const fn addend(&self) -> i64 {
        self.addend
    }

    pub const fn kind(&self) -> native_object::RelocationKind {
        self.kind
    }

    pub const fn final_image_symbol_identity(&self) -> &[u8; 32] {
        &self.final_image_symbol_identity
    }
}

impl NormalizedForeignCallRelocation {
    pub const fn locator_identity(&self) -> &[u8; 32] {
        &self.locator_identity
    }

    pub const fn boundary_plan_identity(&self) -> &[u8; 32] {
        &self.boundary_plan_identity
    }

    copied_accessors! {
        object_symbol: native_object::ObjectSymbolHandle,
        origin: native_object::RelocationOrigin,
        offset: usize,
        byte_width: usize,
        addend: i64,
        kind: native_object::RelocationKind,
    }

    pub fn callbacks(&self) -> &[NormalizedForeignCallbackRelocations] {
        &self.callbacks
    }

    pub const fn final_image_symbol_identity(&self) -> &[u8; 32] {
        &self.final_image_symbol_identity
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum NativePhysicalOccurrence {
    Operator(OptimizedOperatorOccurrenceIdentity),
    Boundary(OptimizedBoundaryOccurrenceIdentity),
}

impl NativePhysicalOccurrence {
    pub const fn identity(self) -> [u8; 32] {
        match self {
            Self::Operator(identity) => identity.bytes(),
            Self::Boundary(identity) => identity.bytes(),
        }
    }

    pub const fn role_tag(self) -> u8 {
        match self {
            Self::Operator(_) => 1,
            Self::Boundary(_) => 2,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativePhysicalChild(NativePhysicalChildParts);

impl NativePhysicalChild {
    pub const fn parent(&self) -> &PhysicalChildParent {
        &self.0.parent
    }

    pub const fn projection(&self) -> NativeOptimizationProjectionIdentity {
        self.0.projection
    }

    pub const fn occurrence(&self) -> NativePhysicalOccurrence {
        self.0.occurrence
    }

    pub(crate) fn machine_spans(&self) -> &[NativeByteSpan] {
        &self.0.machine_spans
    }

    pub(crate) fn object_spans(&self) -> &[NativeByteSpan] {
        &self.0.object_spans
    }

    pub(crate) fn final_image_spans(&self) -> &[NativeByteSpan] {
        &self.0.final_image_spans
    }

    pub const fn identity(&self) -> &[u8; 32] {
        &self.0.identity
    }

    pub fn into_parts(self) -> NativePhysicalChildParts {
        self.0
    }

    pub fn from_replayed_parts(parts: NativePhysicalChildParts) -> Self {
        parts.into()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativePhysicalEvidence {
    projection: NativeOptimizationProjection, // Exact surviving occurrence roster covered by `children`.
    children: Vec<NativePhysicalChild>, // One-to-one bijection with `projection`'s surviving occurrences.
    private_functions: Vec<PrivatePhysicalEvidence>, // Linked private-namespace bodies verified in their own scopes.
    identity: [u8; 32], // Canonical commitment over projection, children, and private functions.
}

/// A separately emitted namespace linked into this image. Machine and object
/// spans name that body's storage; final-image spans name the containing image.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrivatePhysicalEvidence {
    function: function_identity::MachineFunctionIdentity,
    text_offset: usize,
    evidence: NativePhysicalEvidence,
}

impl PrivatePhysicalEvidence {
    pub const fn function(&self) -> function_identity::MachineFunctionIdentity {
        self.function
    }
    pub const fn text_offset(&self) -> usize {
        self.text_offset
    }
    pub const fn evidence(&self) -> &NativePhysicalEvidence {
        &self.evidence
    }
}

impl NativePhysicalEvidence {
    pub const fn projection(&self) -> &NativeOptimizationProjection {
        &self.projection
    }

    pub fn children(&self) -> &[NativePhysicalChild] {
        &self.children
    }

    pub fn private_functions(&self) -> &[PrivatePhysicalEvidence] {
        &self.private_functions
    }

    pub const fn identity(&self) -> &[u8; 32] {
        &self.identity
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativePhysicalChildParts {
    pub parent: PhysicalChildParent, // Semantic coverage or settlement parent authorizing this child.
    pub projection: NativeOptimizationProjectionIdentity, // Owning projection identity; must match the enclosing evidence.
    pub occurrence: NativePhysicalOccurrence, // Exact surviving operator or boundary occurrence realized here.
    pub machine_spans: Vec<NativeByteSpan>,   // Byte spans in the owning function's machine code.
    pub object_spans: Vec<NativeByteSpan>, // Byte spans in the pre-link object's `.text` section.
    pub final_image_spans: Vec<NativeByteSpan>, // Byte spans in the linked final image (shifted for private bodies).
    pub machine_bytes_digest: [u8; 32],         // Content digest of machine-code bytes.
    pub object_bytes_digest: [u8; 32],          // Content digest of pre-link object bytes.
    pub final_image_bytes_digest: [u8; 32],     // Content digest of final-image bytes.
    pub relocation: PhysicalRelocationDisposition, // Direct bytes, resolved internal call, or unresolved foreign relocation.
    pub identity: [u8; 32], // Domain-separated commitment over all fields above.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NativePhysicalEvidenceGapSubject {
    UncoveredPrivateFunction {
        function: function_identity::MachineFunctionIdentity,
    },
    ForeignCallSiteOwner {
        machine: MachineId,
        owner: CallSiteOwner,
    },
    UnsupportedSettlementRealization {
        occurrence: OptimizedBoundaryOccurrence,
    },
    UnsupportedNormalizedForeignCall {
        occurrence: OptimizedBoundaryOccurrence,
    },
    UnrealizedBoundaryOccurrence {
        occurrence: OptimizedBoundaryOccurrence,
    },
    UnsupportedOperatorSpan {
        occurrence: OptimizedOperatorOccurrence,
    },
    UnownedPortEffect {
        machine: MachineId,
        psi_operation: OperationId,
        service: ServiceId,
        port: u16,
        value: u8,
        operation_ordinal: usize,
        code_offset: usize,
        byte_count: usize,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NativePhysicalEvidenceGap {
    subject: NativePhysicalEvidenceGapSubject,
    identity: [u8; 32],
}

impl NativePhysicalEvidenceGap {
    pub const fn subject(&self) -> NativePhysicalEvidenceGapSubject {
        self.subject
    }

    pub const fn occurrence(&self) -> Option<NativePhysicalOccurrence> {
        match self.subject {
            NativePhysicalEvidenceGapSubject::UncoveredPrivateFunction { .. } => None,
            NativePhysicalEvidenceGapSubject::ForeignCallSiteOwner { .. }
            | NativePhysicalEvidenceGapSubject::UnownedPortEffect { .. } => None,
            NativePhysicalEvidenceGapSubject::UnsupportedSettlementRealization { occurrence }
            | NativePhysicalEvidenceGapSubject::UnsupportedNormalizedForeignCall { occurrence }
            | NativePhysicalEvidenceGapSubject::UnrealizedBoundaryOccurrence { occurrence } => {
                Some(NativePhysicalOccurrence::Boundary(occurrence.identity()))
            }
            NativePhysicalEvidenceGapSubject::UnsupportedOperatorSpan { occurrence } => {
                Some(NativePhysicalOccurrence::Operator(occurrence.identity()))
            }
        }
    }

    pub const fn identity(&self) -> &[u8; 32] {
        &self.identity
    }
}

impl std::fmt::Display for NativePhysicalEvidenceGap {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.subject {
            NativePhysicalEvidenceGapSubject::UncoveredPrivateFunction { function } => {
                write!(
                    formatter,
                    "private function {function:?} requires its own physical occurrence projection"
                )
            }
            NativePhysicalEvidenceGapSubject::ForeignCallSiteOwner { machine, owner } => {
                match owner {
                    CallSiteOwner::Operation(operation) => write!(
                        formatter,
                        "normalized foreign call on machine {machine} is owned by operation {operation}"
                    ),
                    CallSiteOwner::InvokeNoNormal(edge) => write!(
                        formatter,
                        "normalized foreign call on machine {machine} incorrectly names module invocation edge {edge}"
                    ),
                    CallSiteOwner::ExternalCompletion(edge) => write!(
                        formatter,
                        "normalized foreign call on machine {machine} is owned by completion edge {edge}"
                    ),
                    CallSiteOwner::Installation { operation, role } => write!(
                        formatter,
                        "normalized foreign call on machine {machine} incorrectly names installation helper {role:?} on operation {operation}"
                    ),
                    CallSiteOwner::CleanupAction {
                        edge,
                        action_ordinal,
                    } => write!(
                        formatter,
                        "normalized foreign call on machine {machine} is owned by cleanup action {action_ordinal} on edge {edge}"
                    ),
                }
            }
            NativePhysicalEvidenceGapSubject::UnsupportedSettlementRealization { occurrence } => {
                write!(
                    formatter,
                    "{} has no supported settlement realization",
                    occurrence.label()
                )
            }
            NativePhysicalEvidenceGapSubject::UnsupportedNormalizedForeignCall { occurrence } => {
                write!(
                    formatter,
                    "{} declined the normalized-foreign child derivation",
                    occurrence.label()
                )
            }
            NativePhysicalEvidenceGapSubject::UnrealizedBoundaryOccurrence { occurrence } => {
                write!(
                    formatter,
                    "{} retained no supported boundary realization",
                    occurrence.label()
                )
            }
            NativePhysicalEvidenceGapSubject::UnsupportedOperatorSpan { occurrence } => {
                write!(
                    formatter,
                    "operator occurrence on machine {} operation {} ordinal {} has no supported physical span",
                    occurrence.machine(),
                    occurrence.operation(),
                    occurrence.operation_ordinal(),
                )
            }
            NativePhysicalEvidenceGapSubject::UnownedPortEffect {
                machine,
                psi_operation,
                service,
                port,
                value,
                operation_ordinal,
                ..
            } => write!(
                formatter,
                "privileged port effect on machine {machine} operation {psi_operation} service {service} port {port} value {value} ordinal {operation_ordinal} was consumed by no MetadataOnlyPort settlement"
            ),
        }
    }
}

impl From<NativePhysicalChildParts> for NativePhysicalChild {
    fn from(parts: NativePhysicalChildParts) -> Self {
        Self(parts)
    }
}

pub(crate) fn native_byte_span(offset: usize, byte_count: usize) -> NativeByteSpan {
    NativeByteSpan::from_replayed_parts(offset, byte_count)
}

pub(crate) fn sole_terminal_operation(
    module: &terminal_psi::TerminalModule,
    machine: MachineId,
    operation: OperationId,
) -> Option<&terminal_psi::Operation> {
    let mut matching = module
        .machine(machine)?
        .operations()
        .filter(|row| row.id == operation);
    let (Some(operation), None) = (matching.next(), matching.next()) else {
        return None;
    };
    Some(operation)
}

pub(crate) fn normalized_foreign_call_relocation(
    locator_identity: [u8; 32],
    boundary_plan_identity: [u8; 32],
    object_symbol: native_object::ObjectSymbolHandle,
    origin: native_object::RelocationOrigin,
    offset: usize,
    byte_width: usize,
    addend: i64,
    kind: native_object::RelocationKind,
    callbacks: Vec<NormalizedForeignCallbackRelocations>,
    final_image_symbol_identity: [u8; 32],
) -> NormalizedForeignCallRelocation {
    NormalizedForeignCallRelocation {
        locator_identity,
        boundary_plan_identity,
        object_symbol,
        origin,
        offset,
        byte_width,
        addend,
        kind,
        callbacks,
        final_image_symbol_identity,
    }
}

pub(crate) fn normalized_foreign_call_import_field(
    locator_identity: [u8; 32],
    boundary_plan_identity: [u8; 32],
    caller: MachineId,
    invocation_site: semantic_vocabulary::InvocationSite,
    boundary: BoundaryMachineId,
    ordinal: u32,
    object_symbol: native_object::ObjectLocalSymbolId,
    offset: usize,
    byte_width: usize,
    addend: i64,
    kind: native_object::RelocationKind,
    final_image_symbol_identity: [u8; 32],
) -> NormalizedForeignCallImportField {
    NormalizedForeignCallImportField {
        locator_identity,
        boundary_plan_identity,
        caller,
        invocation_site,
        boundary,
        ordinal,
        object_symbol,
        offset,
        byte_width,
        addend,
        kind,
        final_image_symbol_identity,
    }
}

fn normalized_foreign_callback_relocation(
    object_symbol: native_object::ObjectSymbolHandle,
    origin: native_object::RelocationOrigin,
    offset: usize,
    byte_width: usize,
    addend: i64,
    kind: native_object::RelocationKind,
) -> NormalizedForeignCallbackRelocation {
    NormalizedForeignCallbackRelocation {
        object_symbol,
        origin,
        offset,
        byte_width,
        addend,
        kind,
    }
}

fn optimized_boundary_occurrence(
    terminal: TerminalPsiIdentity,
    machine: MachineId,
    invocation_site: impl Into<semantic_vocabulary::InvocationSite>,
    boundary: BoundaryMachineId,
    operation_ordinal: usize,
    identity: OptimizedBoundaryOccurrenceIdentity,
) -> OptimizedBoundaryOccurrence {
    OptimizedBoundaryOccurrence {
        terminal,
        machine,
        invocation_site: invocation_site.into(),
        boundary,
        operation_ordinal,
        identity,
    }
}

fn optimized_operator_occurrence(
    terminal: TerminalPsiIdentity,
    machine: MachineId,
    operation: OperationId,
    operation_ordinal: usize,
    identity: OptimizedOperatorOccurrenceIdentity,
) -> OptimizedOperatorOccurrence {
    OptimizedOperatorOccurrence {
        terminal,
        machine,
        operation,
        operation_ordinal,
        identity,
    }
}

fn native_optimization_projection(
    terminal: TerminalPsiIdentity,
    operator_occurrences: Vec<OptimizedOperatorOccurrence>,
    boundary_occurrences: Vec<OptimizedBoundaryOccurrence>,
    identity: NativeOptimizationProjectionIdentity,
) -> NativeOptimizationProjection {
    NativeOptimizationProjection {
        terminal,
        operator_occurrences,
        boundary_occurrences,
        identity,
    }
}

fn validated_optimized_native_physical_evidence_scope(
    selection: OptimizationSelectionIdentity,
    final_unit: OptimizationUnitIdentity,
    boundary_application_coverage: [u8; 32],
    projection: NativeOptimizationProjection,
    identity: [u8; 32],
) -> ValidatedOptimizedNativePhysicalEvidenceScope {
    ValidatedOptimizedNativePhysicalEvidenceScope {
        selection,
        final_unit,
        boundary_application_coverage,
        projection,
        publication: None,
        identity,
    }
}

fn validated_fragment_native_physical_evidence_scope(
    mut scope: ValidatedOptimizedNativePhysicalEvidenceScope,
    publication: self::fragment_publication::FragmentPublicationBinding,
    identity: [u8; 32],
) -> ValidatedOptimizedNativePhysicalEvidenceScope {
    scope.publication = Some(publication);
    scope.identity = identity;
    scope
}

fn native_physical_evidence(
    projection: NativeOptimizationProjection,
    children: Vec<NativePhysicalChild>,
    identity: [u8; 32],
) -> NativePhysicalEvidence {
    NativePhysicalEvidence {
        projection,
        children,
        private_functions: Vec::new(),
        identity,
    }
}

pub(crate) fn native_physical_evidence_gap(
    subject: NativePhysicalEvidenceGapSubject,
    identity: [u8; 32],
) -> NativePhysicalEvidenceGap {
    NativePhysicalEvidenceGap { subject, identity }
}
