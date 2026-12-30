// Support module for `tables`: retains abstract interface ceilings, static
// callable signatures, provider/conformance checking questions, and core
// collection operation contracts alongside the lowered program so the checker
// can judge them without reopening typed source.

use arena::IdTable;
use semantic_vocabulary::{
    BoundaryMachineId, CallableCrashPolicy, MachineId, PackageKeyIdentity, Proposition, ScalarType,
    ServiceId, StructuralTypeId, ValueId,
};
use symbols::SymbolHandle;
use terminal_psi::{
    CrashRouteBucket, ExternalProviderConformance, TerminalCallableEnvelope,
    TerminalCallableInvocation, TerminalCallableTermination,
};

use crate::values::RigidType;

/// The part of a machine’s published contract exceeded by a call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CeilingAxis {
    Reach,
    Entries,
    Suspension,
    Blocking,
    Termination,
}
impl CeilingAxis {
    pub const ALL: [Self; 5] = [
        Self::Reach,
        Self::Entries,
        Self::Suspension,
        Self::Blocking,
        Self::Termination,
    ];
}

/// What a header says on one ceiling axis: service reach (`reaches`) or
/// synchronous entry (`invokes`). Both are a set of service identities that
/// bounds what the machine's calls contribute, published to callers, so one
/// type, one derivation (`outcome`) and one judgment serve both.
/// `wiki/spec/language/effects.md`: "A present clause is an upper bound, not
/// an assertion of exact equality and not an additive contribution", and
/// "Omission requests inference and is distinct from an explicit empty
/// clause."
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ceiling {
    Inferred,
    Authored(Vec<ServiceId>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RequirementCeilings {
    pub reaches: Ceiling,
    pub invokes: Ceiling,
    /// The actual abstract header's known operational limits. This remains
    /// separate from executable machine envelopes, including when reach is open.
    pub envelope: Option<StaticCallableEnvelope>,
    /// Source-only bounds; None still requires inference, not a false promise.
    pub suspension: Option<bool>,
    pub blocking: Option<bool>,
    pub termination: TerminalCallableTermination,
}

#[derive(Debug, Clone, Default)]
pub struct ServiceReach {
    pub ceilings: IdTable<MachineId, Option<Vec<ServiceId>>>,
    /// Diagnostic names in the module's service order; never semantic keys.
    pub names: Vec<Box<str>>,
}

/// What the machine's header says about crashing.
/// `wiki/spec/language/effects.md`: "On a public checked body omitted
/// `crashes` means no crash route, exactly as `crashes none`. Private checked
/// bodies may omit any of the three to request inference."
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CrashCeiling {
    Authored(Vec<CrashRouteBucket>),
    Inferred,
    DeclaredNone,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableHeader {
    pub scalar_parameters: Vec<terminal_psi::ValueDeclaration>,
    pub parameter_order: Vec<terminal_psi::BoundaryParameterKind>,
    pub structural_parameters: Vec<terminal_psi::StructuralParameterDeclaration>,
    pub result: terminal_psi::TerminalMachineResult,
    pub proof: terminal_psi::MachineContract,
    pub crash_policy: CallableCrashPolicy,
}

/// A generic template can have an open callback dependency while its complete
/// source contract remains known. This declaration commits that checking
/// contract; it does not authorize an executable machine or a finite reach row.
#[derive(Debug, Clone)]
pub struct GenericCallableDeclaration {
    pub machine: MachineId,
    pub envelope: StaticCallableEnvelope,
    pub declaration: terminal_psi::CheckedMachineDeclaration,
    pub base_contract: [u8; 32],
    pub reach: terminal_psi::static_reach::StaticReachTerm,
    pub suspension: terminal_psi::ContractDependency<bool, Vec<u32>>,
    pub blocking: terminal_psi::ContractDependency<bool, Vec<u32>>,
    pub crashes: [terminal_psi::ContractDependency<bool, Vec<u32>>; 2],
    pub termination: terminal_psi::ContractDependency<bool, Vec<u32>>,
    pub write_frame: terminal_psi::ClosedWriteFrameDependency,
    pub projections: Vec<GenericCallbackDependency>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GenericCallbackDependency {
    pub parameter: u32,
    pub requirement: MachineId,
    pub member: terminal_psi::TerminalIdentityIndex,
}

/// A native declaration remains a header, never a fabricated executable body.
/// The source/state handles only associate questions from the same preparation;
/// every semantic check reads the canonical headers and conformance below.
#[derive(Debug, Clone)]
pub struct ExternalProviderCandidate {
    pub source: SymbolHandle,
    pub state: SymbolHandle,
    pub requirement: BoundaryMachineId,
    pub required: CallableHeader,
    pub supplied: CallableHeader,
    pub required_envelope: TerminalCallableEnvelope,
    pub supplied_envelope: TerminalCallableEnvelope,
    pub conformance: ExternalProviderConformance,
    pub completion: semantic_vocabulary::BoundaryCompletion,
    pub native_boundary: Option<BoundaryMachineId>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StaticServiceCeiling {
    Open,
    Closed(Vec<ServiceId>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StaticCallableEnvelope {
    pub service_reach: StaticServiceCeiling,
    pub invocations: Vec<TerminalCallableInvocation>,
    pub suspends: bool,
    pub blocks: bool,
    pub termination: TerminalCallableTermination,
}

/// The carrier of one already-formed static interface slot. This describes the
/// logical proof namespace, not a runtime ABI. Conformance headers retain their
/// full canonical parameter/result qualifications separately.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StaticValueType {
    Scalar(ScalarType),
    Record(StructuralTypeId),
    Rigid(RigidType),
}

impl StaticValueType {
    pub const fn scalar(self) -> Option<ScalarType> {
        match self {
            Self::Scalar(scalar) => Some(scalar),
            Self::Record(_) | Self::Rigid(_) => None,
        }
    }

    pub const fn is_value(self) -> bool {
        matches!(self, Self::Scalar(_) | Self::Rigid(_))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StaticBorrowed {
    pub proof_scalars: Vec<ScalarType>,
    pub position: usize,
    pub access: language_core::ReferenceAccess,
}

#[derive(Debug, Clone)]
pub struct StaticSignature {
    pub parameters: Vec<StaticValueType>,
    pub erased: Vec<usize>, // Sorted parameter positions; searched via `binary_search`.
    pub borrowed: Vec<StaticBorrowed>, // Sorted by `StaticBorrowed::position`; searched via `binary_search_by_key`.
    pub result: Option<StaticValueType>,
    pub requires: Vec<Proposition>,
    pub ensures: Vec<Proposition>,
    pub crashes: CrashCeiling,
}

impl StaticSignature {
    pub fn is_erased(&self, position: usize) -> bool {
        self.erased.binary_search(&position).is_ok()
    }

    pub fn borrowed(&self, position: usize) -> Option<&StaticBorrowed> {
        self.borrowed
            .binary_search_by_key(&position, |borrowed| borrowed.position)
            .ok()
            .and_then(|position| self.borrowed.get(position))
    }

    pub fn is_place(&self, position: usize) -> bool {
        !self.is_erased(position)
            && (self.borrowed(position).is_some()
                || matches!(
                    self.parameters.get(position),
                    Some(StaticValueType::Record(_))
                ))
    }

    /// Declarative predicates use their formal lanes for scalar values and storage
    /// places. Compare both phases and their storage bindings before treating a
    /// boundary's published predicates as covered by the source signature.
    pub fn validate_boundary_predicates(
        &self,
        boundary: &terminal_psi::BoundaryMachineDeclaration,
    ) -> Result<(), &'static str> {
        use language_core::ReferenceAccess;
        use terminal_psi::{BoundaryParameterKind, StructuralAccess};

        if self.requires != boundary.scalar_requires {
            return Err("the declared input predicates");
        }
        if self.ensures != boundary.scalar_ensures {
            return Err("the declared normal-return predicates");
        }
        if self.requires.is_empty() && self.ensures.is_empty() {
            return Ok(());
        }
        if !self.erased.is_empty()
            || !boundary.has_valid_parameter_order()
            || self.parameters.len() != boundary.parameter_order.len()
        {
            return Err("the predicate's original parameter positions and borrow modes");
        }
        let mut borrowed_cursor = 0usize;
        let mut structural_lane = 0usize;
        for (position, &kind) in boundary.parameter_order.iter().enumerate() {
            while borrowed_cursor < self.borrowed.len()
                && self.borrowed[borrowed_cursor].position < position
            {
                borrowed_cursor += 1;
            }
            let borrowed = self
                .borrowed
                .get(borrowed_cursor)
                .filter(|formal| formal.position == position);
            let is_place = borrowed.is_some()
                || matches!(self.parameters[position], StaticValueType::Record(_));
            let expected_structural = kind == BoundaryParameterKind::Structural;
            if is_place != expected_structural {
                return Err("the predicate's original parameter positions and borrow modes");
            }
            if expected_structural {
                let Some(formal) = boundary.structural_parameters.get(structural_lane) else {
                    return Err("the predicate's original parameter positions and borrow modes");
                };
                let access = match borrowed.map(|formal| formal.access) {
                    None => StructuralAccess::Owned,
                    Some(ReferenceAccess::Shared) => StructuralAccess::SharedBorrow,
                    Some(ReferenceAccess::Mutable) => StructuralAccess::MutableBorrow,
                    Some(ReferenceAccess::WriteOnly) => StructuralAccess::WriteOnlyBorrow,
                };
                if formal.position as usize != structural_lane
                    || formal.place.get() != u64::from(formal.position) + 1
                    || formal.access != access
                {
                    return Err("the predicate's original parameter positions and borrow modes");
                }
                structural_lane += 1;
            }
        }
        if structural_lane != boundary.structural_parameters.len() {
            return Err("the predicate's original parameter positions and borrow modes");
        }
        Ok(())
    }

    pub fn formal_values(&self) -> Vec<Option<ValueId>> {
        let mut erased = self.erased.iter().copied().peekable();
        let mut borrowed = self.borrowed.iter().peekable();
        let formals = self
            .parameters
            .iter()
            .enumerate()
            .map(move |(position, value)| {
                let is_erased = erased.next_if_eq(&position).is_some();
                let borrowed_width = borrowed
                    .next_if(|formal| formal.position == position)
                    .map(|formal| formal.proof_scalars.len());
                FormalScalars::new(value.is_value(), is_erased, borrowed_width)
            });
        formal_value_columns(formals, self.result.is_some_and(StaticValueType::is_value))
    }
}

/// A source parameter's contribution to the disjoint runtime and proof value
/// declarations. A structural parameter has no scalar unless it declares
/// an erased view of its referent.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FormalScalars {
    None,
    Runtime,
    Erased(std::num::NonZeroUsize),
}

impl FormalScalars {
    pub const fn new(scalar: bool, erased: bool, borrowed_width: Option<usize>) -> Self {
        if erased {
            let width = match borrowed_width {
                Some(width) => width,
                None => scalar as usize,
            };
            match std::num::NonZeroUsize::new(width) {
                Some(width) => Self::Erased(width),
                None => Self::None,
            }
        } else if scalar && borrowed_width.is_none() {
            Self::Runtime
        } else {
            Self::None
        }
    }
}

/// Layout without referent observations, used while reading scalar signatures
/// and preparing the runtime identities of const binders.
pub fn formal_value_ids(
    formals: impl Iterator<Item = (bool, bool, bool)> + Clone,
    value_result: bool,
) -> Vec<Option<ValueId>> {
    formal_value_columns(
        formals.map(|(value, erased, borrowed)| {
            FormalScalars::new(value, erased, borrowed.then_some(0))
        }),
        value_result,
    )
}

/// Runtime formals come first, followed by the result and then the erased
/// observations in source-formal order. Each entry names its first scalar.
///
/// The first erased formal counts runtime values in a clone of the remaining
/// iterator. Callers use slice-backed cursors so that this needs no scratch
/// allocation. The total observation count must fit in the value ID space.
pub fn formal_value_columns(
    mut formals: impl Iterator<Item = FormalScalars> + Clone,
    value_result: bool,
) -> Vec<Option<ValueId>> {
    let mut output = Vec::with_capacity(formals.size_hint().0);
    let mut runtime_count = 0u64;
    let mut erased_end = None;
    while let Some(formal) = formals.next() {
        let value = match formal {
            FormalScalars::None => None,
            FormalScalars::Runtime => {
                runtime_count += 1;
                ValueId::new(runtime_count)
            }
            FormalScalars::Erased(width) => {
                // The count includes runtime slots on both sides of this formal.
                let assigned = erased_end.get_or_insert_with(|| {
                    let remaining = formals
                        .clone()
                        .filter(|shape| *shape == FormalScalars::Runtime)
                        .count();
                    runtime_count + remaining as u64 + u64::from(value_result)
                });
                let previous = *assigned;
                *assigned = previous
                    .checked_add(width.get() as u64)
                    .expect("the formal value range fits in u64");
                ValueId::new(previous + 1)
            }
        };
        output.push(value);
    }
    output
}

#[derive(Debug, Clone)]
pub struct StaticRequirementInstance {
    pub machine: MachineId,
    /// A nominal callable parameter promises this trait member independently of its shape.
    pub nominal_requirement: Option<SymbolHandle>,
    pub member: terminal_psi::TerminalIdentityIndex,
    /// Positions of borrowed inputs whose own address has a fresh invocation
    /// lifetime confined to that formal. Stored references keep their own regions.
    pub scoped_addresses: Vec<usize>,
    pub header: CallableHeader,
}

#[derive(Debug, Clone)]
pub struct StaticRequirementSchema {
    /// An actual prepared application of this logical declaration, when its
    /// header is also represented by a bodyless machine in the checking form.
    pub instance: Option<StaticRequirementInstance>,
    pub declaration: SymbolHandle,
    pub abstract_types: u32,
    /// The open signature, or `None` for a template requirement: one with
    /// binders of its own that a schema cannot state, namely its own lifetime
    /// parameters or a formal sized by its own `const` binders
    /// (`items: @[u8; Count]`). generics.md, "Publication and assumptions": its
    /// template is checked once in its own generic check form, and each use is
    /// a separate requirement instance at its actual arguments and regions. A
    /// published module never carries an open size.
    pub signature: Option<StaticSignature>,
    pub envelope: StaticCallableEnvelope,
}

#[derive(Debug, Clone)]
pub struct StaticSchemaQuestion {
    pub declaration: SymbolHandle,
    pub requirements: Vec<StaticRequirementSchema>,
    /// Source-only const values checked under this complete declared schema.
    pub bindings: Vec<StaticRecordBinding>,
}

/// The exact abstract instances whose formals introduce independent regions.
pub fn scoped_requirement_addresses<'a>(
    machines: &[terminal_psi::TerminalMachine],
    schemas: &'a [StaticSchemaQuestion],
) -> IdTable<MachineId, &'a [usize]> {
    if machines.is_empty() || schemas.is_empty() {
        return IdTable::default();
    }
    let instances = schemas
        .iter()
        .flat_map(|schema| &schema.requirements)
        .filter_map(|requirement| requirement.instance.as_ref())
        .map(|instance| (instance.machine, instance.scoped_addresses.as_slice()));
    let declared = instances.filter(|(id, _)| {
        usize::try_from(id.get() - 1)
            .ok()
            .and_then(|index| machines.get(index))
            .is_some_and(|machine| machine.id == *id)
    });
    indexed_addresses(machines.len(), declared)
}

fn indexed_addresses<'a>(
    machine_count: usize,
    instances: impl Iterator<Item = (MachineId, &'a [usize])>,
) -> IdTable<MachineId, &'a [usize]> {
    let mut rows: Vec<_> = instances.collect();
    if rows.is_empty() {
        return IdTable::default();
    }
    if rows.len() > 1 {
        rows.sort_unstable_by_key(|(machine, _)| *machine);
    }
    // Repeated ownership, even by an empty or identical instance, cannot
    // establish that an invocation's address ends at this call.
    let unique = rows
        .chunk_by(|left, right| left.0 == right.0)
        .filter_map(|group| match group {
            [row] if !row.1.is_empty() => Some(*row),
            _ => None,
        });
    IdTable::from_rows_with_gaps(unique, machine_count).unwrap_or_default()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StaticRecordBinding {
    pub parameter: SymbolHandle,
    pub owner: SymbolHandle,
    pub application: Box<str>,
    pub members: Vec<StaticRecordMember>,
    /// Each requirement of this record that a clause applies, as the clause
    /// reader read it: the carriers of its operands and of its result. A
    /// generic check form's Identity table declares each once
    /// (`crate::mathematics::IdentityTable`).
    pub applied: Vec<crate::mathematics::IdentityOperation>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StaticRecordMember {
    pub declaring_trait: SymbolHandle,
    pub requirement: SymbolHandle,
    pub signature: SymbolHandle,
    pub application: Box<str>,
    pub instances: Vec<StaticRecordRequirementInstance>,
}

impl StaticRecordBinding {
    /// Look up one already prepared logical instance; no source selection is inferred.
    pub fn instance(
        &self,
        record: &crate::program::SelectedStaticRecordOperand,
        declaring_trait: SymbolHandle,
        requirement: SymbolHandle,
        arguments: &[semantic_vocabulary::ScalarTerm],
    ) -> Option<MachineId> {
        if self.parameter != record.parameter || self.application != record.application {
            return None;
        }
        let mut matching = self
            .members
            .iter()
            .filter(|member| {
                member.declaring_trait == declaring_trait && member.requirement == requirement
            })
            .flat_map(|member| {
                let signature = record.method_application.unwrap_or(member.signature);
                member.instances.iter().filter(move |instance| {
                    instance.signature == signature && instance.arguments == arguments
                })
            });
        match (matching.next(), matching.next()) {
            (Some(instance), None) => Some(instance.machine),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StaticRecordRequirementInstance {
    pub machine: MachineId,
    pub signature: SymbolHandle,
    pub arguments: Vec<semantic_vocabulary::ScalarTerm>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StaticImplementation {
    Machine(MachineId),
    /// The caller provides the contract of this open parameter. Its eventual
    /// concrete machine is bound when that caller is itself applied.
    Parameter(terminal_psi::static_reach::StaticReachParameter),
    /// A public requirement callback contract supplying a provider method's
    /// own callback parameter contract, checked contravariantly without
    /// registering an extra call-site reach parameter on the provider body.
    Requirement(MachineId),
    Native {
        source: SymbolHandle,
        candidate: usize,
    },
}

#[derive(Debug, Clone)]
pub struct StaticConformanceQuestion {
    pub declaration: SymbolHandle,
    pub requirement: SymbolHandle,
    pub application: Box<str>,
    pub implementation: StaticImplementation,
    /// Checking formals supplied by the selected machine application after its ordinary inputs.
    pub captured_scalars: Vec<semantic_vocabulary::ScalarType>,
    pub required: CallableHeader,
    pub envelope: StaticCallableEnvelope,
    pub provider: Option<StaticProviderCandidate>,
}

#[derive(Debug, Clone)]
pub struct StaticProviderCandidate<Declaration = terminal_psi::NominalDeclarationIdentity> {
    pub boundary: BoundaryMachineId,
    pub declaration: Declaration,
    pub provider_identity: Box<str>,
    pub source_requirement: Box<str>,
    pub source_candidate: Box<str>,
    pub package: Option<PackageKeyIdentity>,
}

/// The selected core collection operation contract carried by one lowered
/// indexing, ranging, or array-view formation occurrence
/// (`wiki/spec/language/expressions.md#contract-gated-core-operations`).
///
/// Every clause in `requires` is proved through ordinary call-contract
/// substitution against the exact actuals at `point`. When the site also
/// carries a Terminal Psi proof-bearing obligation (`ByteSequenceRead`,
/// `StructuralByteSequenceFieldRead`, `ByteSequenceWrite`, `ElementViewRead`,
/// `ByteSequenceSubslice`, `ElementViewSubslice`, or a `RuntimeIndex` path
/// segment), `terminal_obligation` names that exact obligation so publication
/// seals the derived bound proof evidence without repeating proof search.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CollectionOperationContract {
    pub site: crate::obligations::ExecutionSite,
    pub primitive: language_core::sealed_intrinsics::CollectionPrimitive,
    pub terminal_obligation: Option<semantic_vocabulary::ObligationId>,
    pub point: crate::ProgramPoint,
    pub collection_place: crate::ExactPlaceId,
    pub collection_length: Option<ValueId>,
    pub extent: Option<semantic_vocabulary::ScalarTerm>,
    pub scalar_actuals: Vec<ValueId>,
    pub result_place: Option<crate::ExactPlaceId>,
    pub requires: Vec<Proposition>,
    pub ensures: Vec<Proposition>,
    pub requirement_obligations: Vec<semantic_vocabulary::ObligationId>,
}

#[cfg(test)]
mod static_record_instance_tests {
    use super::*;

    #[test]
    fn only_unique_in_roster_scopes_authorize_addresses() {
        let machine = |raw| MachineId::new(raw).unwrap();
        let positions = &[2, 4][..];
        let rows = [
            (machine(6), positions),
            (machine(1), &[][..]),
            (machine(3), positions),
            (machine(1), positions),
            (machine(3), positions),
            (machine(3), positions),
            (machine(2), positions),
        ];
        let indexed = indexed_addresses(6, rows.into_iter());
        assert_eq!(indexed.get(machine(1)), None);
        assert_eq!(indexed.get(machine(2)), Some(&positions));
        assert_eq!(indexed.get(machine(3)).copied(), Some(&[][..]));
        assert_eq!(indexed.get(machine(6)), Some(&positions));
        assert_eq!(indexed.get(machine(u64::MAX)), None);

        let malformed = [(machine(1), positions), (machine(u64::MAX), positions)];
        assert!(indexed_addresses(6, malformed.into_iter()).is_empty());
    }

    #[test]
    fn exact_static_record_instances_do_not_cross_receiver_application_or_requirement() {
        let symbol = |symbol_index| SymbolHandle::from_parts(symbol_index, 1);
        let machine = |machine_index| MachineId::new(machine_index).unwrap();
        let binding = |parameter, instance| StaticRecordBinding {
            parameter: symbol(parameter),
            owner: symbol(1),
            application: "Ops<u32>".into(),
            members: vec![StaticRecordMember {
                declaring_trait: symbol(2),
                requirement: symbol(3),
                signature: symbol(3),
                application: "Ops<u32>".into(),
                instances: vec![StaticRecordRequirementInstance {
                    machine: machine(instance),
                    signature: symbol(3),
                    arguments: Vec::new(),
                }],
            }],
            applied: Vec::new(),
        };
        let record = |parameter, application: &str| crate::program::SelectedStaticRecordOperand {
            parameter: symbol(parameter),
            application: Box::from(application),
            method_application: None,
        };
        let first = binding(4, 11);
        let mut second = binding(5, 12);
        assert_eq!(
            first.instance(&record(4, "Ops<u32>"), symbol(2), symbol(3), &[]),
            Some(machine(11))
        );
        assert_eq!(
            second.instance(&record(5, "Ops<u32>"), symbol(2), symbol(3), &[]),
            Some(machine(12))
        );
        assert_eq!(
            first.instance(&record(5, "Ops<u32>"), symbol(2), symbol(3), &[]),
            None
        );
        assert_eq!(
            first.instance(&record(4, "Ops<u64>"), symbol(2), symbol(3), &[]),
            None
        );
        assert_eq!(
            first.instance(&record(4, "Ops<u32>"), symbol(2), symbol(9), &[]),
            None
        );
        let repeated = second.members[0].instances[0].clone();
        second.members[0].instances.push(repeated);
        assert_eq!(
            second.instance(&record(5, "Ops<u32>"), symbol(2), symbol(3), &[]),
            None
        );
    }

    #[test]
    fn static_signature_preserves_interleaved_erased_fields_and_late_runtime_values() {
        let scalar = StaticValueType::Scalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        ));
        let record = StaticValueType::Record(StructuralTypeId::new(1).unwrap());
        let signature = StaticSignature {
            parameters: vec![scalar, record, record, scalar, scalar, scalar],
            erased: vec![1, 2, 4],
            borrowed: vec![StaticBorrowed {
                position: 1,
                proof_scalars: vec![
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
                    3
                ],
                access: language_core::ReferenceAccess::Shared,
            }],
            result: Some(scalar),
            requires: Vec::new(),
            ensures: Vec::new(),
            crashes: CrashCeiling::DeclaredNone,
        };
        assert_eq!(
            signature.formal_values(),
            [1, 5, 0, 2, 8, 3].map(ValueId::new)
        );
    }

    #[test]
    fn formal_columns_cross_the_32_bit_boundary_without_field_storage() {
        let mut shapes = [FormalScalars::None; 33];
        shapes[0] = FormalScalars::new(false, true, Some(u32::MAX as usize));
        shapes[1] = FormalScalars::Runtime;
        shapes[32] = FormalScalars::new(true, true, None);
        let values = formal_value_columns(shapes.into_iter(), true);
        assert_eq!(values[0], ValueId::new(3));
        assert_eq!(values[1], ValueId::new(1));
        assert!(values[2..32].iter().all(Option::is_none));
        assert_eq!(values[32], ValueId::new(4294967298));
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn erased_observations_can_use_the_last_value_id() {
        let shapes = [
            FormalScalars::new(false, true, Some(usize::MAX - 1)),
            FormalScalars::new(true, true, None),
        ];
        assert_eq!(
            formal_value_columns(shapes.into_iter(), false),
            [1, u64::MAX].map(ValueId::new)
        );
    }

    #[test]
    fn formal_value_columns_assigns_runtime_then_result_then_erased() {
        let shapes = [
            FormalScalars::new(true, false, None),
            FormalScalars::new(false, true, Some(2)),
            FormalScalars::new(true, false, Some(1)),
            FormalScalars::new(true, false, None),
            FormalScalars::new(true, true, None),
            FormalScalars::new(false, true, Some(0)),
        ];
        let value_id = |raw_value_id| ValueId::new(raw_value_id);
        assert_eq!(
            formal_value_columns(shapes.into_iter(), true),
            vec![
                value_id(1),
                value_id(4),
                None,
                value_id(2),
                value_id(6),
                None
            ]
        );
        assert_eq!(
            formal_value_columns(shapes.into_iter(), false),
            vec![
                value_id(1),
                value_id(3),
                None,
                value_id(2),
                value_id(5),
                None
            ]
        );
        assert_eq!(
            formal_value_columns(
                [FormalScalars::Runtime, FormalScalars::None].into_iter(),
                true
            ),
            vec![value_id(1), None]
        );
    }
}
