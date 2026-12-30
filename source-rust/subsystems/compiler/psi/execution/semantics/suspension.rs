// Defines suspension call sites, live-value frontiers, loan graphs, and the
// deterministic frontier commitment digest for `Psi` modules.
use crate::{StructuralAccess, StructuralArgument, StructuralPathSegment, TerminalIdentityTable};
use arena::{Arena, Handle, HandleSpan};
use semantic_vocabulary::{
    BoundaryMachineId, ClaimId, IeeeFloatFormat, IntegerCarrier, IntegerSign, MachineId,
    OperationId, ScalarType, StructuralTypeId, SuspensionCrossingId, ValueId,
};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TerminalSuspensionCallSite {
    pub operation: OperationId,
    pub crossing: SuspensionCrossingId,
    pub target: TerminalSuspensionCallTarget,
    pub frontier_commitment: [u8; 32],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalSuspensionCallPlan {
    pub operation: OperationId,
    pub crossing: SuspensionCrossingId,
    pub target: TerminalSuspensionCallTarget,
    pub live_value_count: u32, // Must match `live_values.len()`.
    pub live_values: Vec<TerminalSuspensionLiveValue>,
    pub loans: TerminalSuspensionLoans,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TerminalSuspensionLoans {
    pub occurrences: Arena<TerminalSuspensionLoan>,
    pub paths: Arena<StructuralPathSegment>,
    pub value_links: Arena<Handle<TerminalSuspensionLoan>>,
    pub supplier_links: Arena<Handle<TerminalSuspensionLoan>>,
    pub input_links: Arena<Handle<TerminalSuspensionLoan>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalSuspensionLoan {
    pub capture: TerminalSuspensionLoanCapture,
    pub backing: TerminalSuspensionLoanBacking,
    pub resource: TerminalSuspensionLoanResource,
    pub parent: Handle<TerminalSuspensionLoan>, // `Handle::invalid()` for root loans.
    pub suppliers: HandleSpan<Handle<TerminalSuspensionLoan>>, // Span into `TerminalSuspensionLoans::supplier_links`.
    pub inputs: HandleSpan<Handle<TerminalSuspensionLoan>>, // Span into `TerminalSuspensionLoans::input_links`.
    pub access: StructuralAccess,
    pub active_at_call: bool,
}

impl Default for TerminalSuspensionLoan {
    fn default() -> Self {
        Self {
            capture: Default::default(),
            backing: Default::default(),
            resource: Default::default(),
            parent: Handle::invalid(),
            suppliers: HandleSpan::empty(),
            inputs: HandleSpan::empty(),
            access: StructuralAccess::SharedBorrow,
            active_at_call: false,
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum TerminalSuspensionLoanResource {
    #[default]
    Unresolved,
    DirectRoot,
    Reborrow,
    IncomingReference,
    CompletedOutput,
    LifetimeDependency,
    OutputInput,
    DescriptorTransfer,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum TerminalSuspensionLoanCapture {
    #[default]
    Unresolved,
    Reference {
        formation: OperationId,
        carrier: semantic_vocabulary::PlaceId,
        source: semantic_vocabulary::PlaceId,
        source_access: StructuralAccess,
        source_path: HandleSpan<StructuralPathSegment>,
    },
    RetainedValue {
        live_value: u32,
        path: HandleSpan<StructuralPathSegment>,
    },
    CompletedOutput {
        call: OperationId,
        argument: StructuralArgument,
        path: HandleSpan<StructuralPathSegment>,
    },
    CallInput {
        call: OperationId,
        argument: StructuralArgument,
        path: HandleSpan<StructuralPathSegment>,
        stored: bool,
    },
    InputDependencies,
    DescriptorTransfer,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum TerminalSuspensionLoanBacking {
    #[default]
    Unresolved,
    RetainedOwner {
        live_value: u32,
    },
    IncomingReferent {
        argument: StructuralArgument,
    },
    CompletedOutput {
        loan: Handle<TerminalSuspensionLoan>,
    },
    InputDependencies,
    CapturedInput,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum TerminalSuspensionValueLoans {
    #[default]
    Unresolved,
    ViewFree,
    Retained {
        links: HandleSpan<Handle<TerminalSuspensionLoan>>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TerminalSuspensionCallTarget {
    Machine(MachineId),
    Boundary(BoundaryMachineId),
    Dynamic {
        interface: u32,
        slot: u32,
    },
    Callable {
        callee: ValueId,
        contract: semantic_vocabulary::CallableContractId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalSuspensionLiveValue {
    pub place: TerminalSuspensionPlace,
    pub value_type: TerminalSuspensionValueType,
    pub storage: TerminalSuspensionStorage,
    pub claim_count: u32,
    pub claims: Vec<ClaimId>,
    pub loans: TerminalSuspensionValueLoans,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TerminalSuspensionPlace {
    Scalar(ValueId),
    Structural(StructuralArgument),
}

impl TerminalSuspensionPlace {
    fn commit(
        &self,
        identities: &TerminalIdentityTable,
        hash: &mut crate::digest_encoder::DomainDigestEncoder,
    ) {
        match self {
            Self::Scalar(value) => {
                hash.byte(1);
                hash.raw(&value.get().to_le_bytes());
            }
            Self::Structural(argument) => {
                hash.byte(2);
                hash_argument(identities, hash, argument);
            }
        }
    }

    /// A report names the exact live place in this machine, not another
    /// machine's value with the same local number.
    pub fn report_identity(&self, identities: &TerminalIdentityTable, frame: u64) -> u64 {
        let mut hash =
            crate::digest_encoder::DomainDigestEncoder::new(b"psi-activation-live-place-v1\0");
        hash.u64(frame);
        self.commit(identities, &mut hash);
        u64::from_le_bytes(hash.finish()[..8].try_into().expect("eight digest bytes"))
    }

    pub fn visit_value_ids(&self, mut visit: impl FnMut(ValueId)) {
        match self {
            Self::Scalar(value) => visit(*value),
            Self::Structural(argument) => visit_path_value_ids(&argument.path, &mut visit),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TerminalSuspensionValueType {
    Scalar(ScalarType),
    Structural(StructuralTypeId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TerminalSuspensionStorage {
    Parameter,
    Local,
    CallArgument,
}

// @Volatile: the domain tag (`terminal-suspension-frontier-v9\0`) and every
// variant discriminant byte hashed below must stay in sync with the checker
// and wire verifier that validate `TerminalSuspensionCallSite::frontier_commitment`.
pub fn suspension_frontier_commitment(
    identities: &TerminalIdentityTable,
    plan: &TerminalSuspensionCallPlan,
) -> [u8; 32] {
    let mut hash =
        crate::digest_encoder::DomainDigestEncoder::new(b"terminal-suspension-frontier-v9\0");
    hash.raw(&plan.operation.get().to_le_bytes());
    hash.raw(&plan.crossing.get().to_le_bytes());
    match plan.target {
        TerminalSuspensionCallTarget::Machine(machine) => {
            hash.byte(1);
            hash.raw(&machine.get().to_le_bytes());
        }
        TerminalSuspensionCallTarget::Boundary(boundary) => {
            hash.byte(2);
            hash.raw(&boundary.get().to_le_bytes());
        }
        TerminalSuspensionCallTarget::Dynamic { interface, slot } => {
            hash.byte(5);
            hash.raw(&interface.to_le_bytes());
            hash.raw(&slot.to_le_bytes());
        }
        TerminalSuspensionCallTarget::Callable { callee, contract } => {
            hash.byte(6);
            hash.raw(&callee.get().to_le_bytes());
            hash.raw(&contract.get().to_le_bytes());
        }
    }
    hash.raw(&plan.live_value_count.to_le_bytes());
    hash.u64(plan.live_values.len() as u64);
    for live in &plan.live_values {
        live.place.commit(identities, &mut hash);
        match live.value_type {
            TerminalSuspensionValueType::Scalar(scalar) => {
                hash.byte(1);
                hash_scalar_type(&mut hash, scalar);
            }
            TerminalSuspensionValueType::Structural(structural) => {
                hash.byte(2);
                hash.raw(&structural.get().to_le_bytes());
            }
        }
        hash.byte(match live.storage {
            TerminalSuspensionStorage::Parameter => 2,
            TerminalSuspensionStorage::Local => 3,
            TerminalSuspensionStorage::CallArgument => 4,
        });
        hash.raw(&live.claim_count.to_le_bytes());
        hash.u64(live.claims.len() as u64);
        for claim in &live.claims {
            hash.raw(&claim.get().to_le_bytes());
        }
        match live.loans {
            TerminalSuspensionValueLoans::Unresolved => hash.byte(0),
            TerminalSuspensionValueLoans::ViewFree => hash.byte(1),
            TerminalSuspensionValueLoans::Retained { links } => {
                hash.byte(2);
                hash_span(&mut hash, links);
            }
        }
    }
    hash_loans(identities, &mut hash, &plan.loans);
    hash.finish()
}

impl TerminalSuspensionCallPlan {
    pub fn visit_value_ids(&self, mut visit: impl FnMut(ValueId)) {
        if let TerminalSuspensionCallTarget::Callable { callee, .. } = self.target {
            visit(callee);
        }
        for live in &self.live_values {
            live.place.visit_value_ids(&mut visit);
        }
        for (_, path) in self.loans.paths.iter() {
            if let StructuralPathSegment::RuntimeIndex { index, .. } = path {
                visit(*index);
            }
        }
        for (_, loan) in self.loans.occurrences.iter() {
            if let TerminalSuspensionLoanCapture::CompletedOutput { argument, .. }
            | TerminalSuspensionLoanCapture::CallInput { argument, .. } = &loan.capture
            {
                visit_path_value_ids(&argument.path, &mut visit);
            }
            if let TerminalSuspensionLoanBacking::IncomingReferent { argument } = &loan.backing {
                visit_path_value_ids(&argument.path, &mut visit);
            }
        }
    }
}

fn visit_path_value_ids(path: &[StructuralPathSegment], visit: &mut impl FnMut(ValueId)) {
    for segment in path {
        if let StructuralPathSegment::RuntimeIndex { index, .. } = segment {
            visit(*index);
        }
    }
}

fn hash_handle<T>(hash: &mut crate::digest_encoder::DomainDigestEncoder, handle: Handle<T>) {
    hash.raw(&handle.arena_index().to_le_bytes());
    hash.raw(&handle.generation().to_le_bytes());
}

fn hash_span<T>(hash: &mut crate::digest_encoder::DomainDigestEncoder, span: HandleSpan<T>) {
    hash_handle(hash, span.start());
    hash.raw(&span.count().to_le_bytes());
}

fn hash_loans(
    identities: &TerminalIdentityTable,
    hash: &mut crate::digest_encoder::DomainDigestEncoder,
    loans: &TerminalSuspensionLoans,
) {
    hash.u64(loans.paths.len() as u64);
    for (_, segment) in loans.paths.iter() {
        hash_loan_path_segment(identities, hash, segment);
    }
    hash.u64(loans.value_links.len() as u64);
    for (_, link) in loans.value_links.iter() {
        hash_handle(hash, *link);
    }
    hash.u64(loans.supplier_links.len() as u64);
    for (_, supplier) in loans.supplier_links.iter() {
        hash_handle(hash, *supplier);
    }
    hash.u64(loans.input_links.len() as u64);
    for (_, input) in loans.input_links.iter() {
        hash_handle(hash, *input);
    }
    hash.u64(loans.occurrences.len() as u64);
    for (_, loan) in loans.occurrences.iter() {
        match &loan.capture {
            TerminalSuspensionLoanCapture::Unresolved => hash.byte(0),
            TerminalSuspensionLoanCapture::Reference {
                formation,
                carrier,
                source,
                source_access,
                source_path,
            } => {
                hash.byte(1);
                hash.raw(&formation.get().to_le_bytes());
                hash.raw(&carrier.get().to_le_bytes());
                hash.raw(&source.get().to_le_bytes());
                hash_access(hash, *source_access);
                hash_span(hash, *source_path);
            }
            TerminalSuspensionLoanCapture::RetainedValue { live_value, path } => {
                hash.byte(2);
                hash.raw(&live_value.to_le_bytes());
                hash_span(hash, *path);
            }
            TerminalSuspensionLoanCapture::CompletedOutput {
                call,
                argument,
                path,
            } => {
                hash.byte(3);
                hash.raw(&call.get().to_le_bytes());
                hash_argument(identities, hash, argument);
                hash_span(hash, *path);
            }
            TerminalSuspensionLoanCapture::CallInput {
                call,
                argument,
                path,
                stored,
            } => {
                hash.byte(4);
                hash.raw(&call.get().to_le_bytes());
                hash_argument(identities, hash, argument);
                hash_span(hash, *path);
                hash.byte(u8::from(*stored));
            }
            TerminalSuspensionLoanCapture::InputDependencies => hash.byte(5),
            TerminalSuspensionLoanCapture::DescriptorTransfer => hash.byte(6),
        }
        match &loan.backing {
            TerminalSuspensionLoanBacking::Unresolved => hash.byte(0),
            TerminalSuspensionLoanBacking::RetainedOwner { live_value } => {
                hash.byte(1);
                hash.raw(&live_value.to_le_bytes());
            }
            TerminalSuspensionLoanBacking::IncomingReferent { argument } => {
                hash.byte(2);
                hash_argument(identities, hash, argument);
            }
            TerminalSuspensionLoanBacking::CompletedOutput { loan } => {
                hash.byte(3);
                hash_handle(hash, *loan);
            }
            TerminalSuspensionLoanBacking::InputDependencies => hash.byte(4),
            TerminalSuspensionLoanBacking::CapturedInput => hash.byte(5),
        }
        hash.byte(match loan.resource {
            TerminalSuspensionLoanResource::Unresolved => 0,
            TerminalSuspensionLoanResource::DirectRoot => 1,
            TerminalSuspensionLoanResource::Reborrow => 2,
            TerminalSuspensionLoanResource::IncomingReference => 3,
            TerminalSuspensionLoanResource::CompletedOutput => 4,
            TerminalSuspensionLoanResource::LifetimeDependency => 5,
            TerminalSuspensionLoanResource::OutputInput => 6,
            TerminalSuspensionLoanResource::DescriptorTransfer => 7,
        });
        hash_handle(hash, loan.parent);
        hash_span(hash, loan.suppliers);
        hash_span(hash, loan.inputs);
        hash_access(hash, loan.access);
        hash.byte(u8::from(loan.active_at_call));
    }
}

fn hash_access(hash: &mut crate::digest_encoder::DomainDigestEncoder, access: StructuralAccess) {
    hash.byte(match access {
        StructuralAccess::Owned => 1,
        StructuralAccess::SharedBorrow => 2,
        StructuralAccess::MutableBorrow => 3,
        StructuralAccess::WriteOnlyBorrow => 4,
    });
}

fn hash_loan_path_segment(
    identities: &TerminalIdentityTable,
    hash: &mut crate::digest_encoder::DomainDigestEncoder,
    segment: &StructuralPathSegment,
) {
    match segment {
        StructuralPathSegment::AllElements => hash.byte(10),
        StructuralPathSegment::Case(case) => {
            hash.byte(7);
            hash.raw(&case.get().to_le_bytes());
        }
        StructuralPathSegment::Field(field) => {
            hash.byte(1);
            let field = identities.text(*field).unwrap_or_default();
            hash.u64(field.len() as u64);
            hash.raw(field.as_bytes());
        }
        StructuralPathSegment::FixedIndex(index) => {
            hash.byte(2);
            hash.raw(&index.to_le_bytes());
        }
        StructuralPathSegment::Referent => hash.byte(3),
        StructuralPathSegment::FixedRange { start, end } => {
            hash.byte(4);
            hash.raw(&start.to_le_bytes());
            hash.raw(&end.to_le_bytes());
        }
        StructuralPathSegment::RuntimeIndex { index, obligation } => {
            hash.byte(5);
            hash.raw(&index.get().to_le_bytes());
            hash.raw(&obligation.get().to_le_bytes());
        }
        StructuralPathSegment::RepresentationView {
            structural_type,
            stored_scalar,
        } => {
            hash.byte(8);
            hash.raw(&structural_type.get().to_le_bytes());
            hash.byte(u8::from(stored_scalar.is_some()));
            if let Some(scalar) = stored_scalar {
                hash_scalar_type(hash, *scalar);
            }
        }
    }
}

fn hash_scalar_type(hash: &mut crate::digest_encoder::DomainDigestEncoder, scalar: ScalarType) {
    match scalar {
        ScalarType::Callable(contract) => {
            hash.byte(4);
            hash.raw(&contract.get().to_le_bytes());
        }
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE) => hash.byte(1),
        ScalarType::BooleanBits(width) => {
            hash.byte(5);
            for byte in width.bits().to_le_bytes() {
                hash.byte(byte);
            }
        }
        ScalarType::Integer(integer) => {
            hash.byte(2);
            hash.byte(match integer.carrier() {
                IntegerCarrier::Fixed => 1,
                IntegerCarrier::Address => 2,
                IntegerCarrier::Unbounded => 3,
            });
            hash.byte(match integer.sign() {
                IntegerSign::Signed => 1,
                IntegerSign::Unsigned => 2,
            });
            integer.write_width_identity(|bytes| hash.raw(bytes));
        }
        ScalarType::IeeeFloat(format) => {
            hash.byte(3);
            hash.byte(match format {
                IeeeFloatFormat::Binary32 => 1,
                IeeeFloatFormat::Binary64 => 2,
            });
        }
    }
}

fn hash_argument(
    identities: &TerminalIdentityTable,
    hash: &mut crate::digest_encoder::DomainDigestEncoder,
    argument: &StructuralArgument,
) {
    hash.raw(&argument.place.get().to_le_bytes());
    hash_access(hash, argument.access);
    hash.u64(argument.path.len() as u64);
    for segment in &argument.path {
        hash_loan_path_segment(identities, hash, segment);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{CallableContractId, ObligationId, PlaceId};

    #[test]
    fn call_plan_visit_value_ids_includes_callable_target_callee() {
        let callee = ValueId::new(10).unwrap();
        let live_scalar = ValueId::new(20).unwrap();
        let path_index = ValueId::new(30).unwrap();
        let mut loans = TerminalSuspensionLoans::default();
        loans.paths.insert(StructuralPathSegment::RuntimeIndex {
            index: path_index,
            obligation: ObligationId::new(1).unwrap(),
        });
        let plan = TerminalSuspensionCallPlan {
            operation: OperationId::new(1).unwrap(),
            crossing: SuspensionCrossingId::new(1).unwrap(),
            target: TerminalSuspensionCallTarget::Callable {
                callee,
                contract: CallableContractId::new(1).unwrap(),
            },
            live_value_count: 1,
            live_values: vec![TerminalSuspensionLiveValue {
                place: TerminalSuspensionPlace::Scalar(live_scalar),
                value_type: TerminalSuspensionValueType::Scalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
                storage: TerminalSuspensionStorage::Local,
                claim_count: 0,
                claims: Vec::new(),
                loans: TerminalSuspensionValueLoans::ViewFree,
            }],
            loans,
        };
        let mut visited = Vec::new();
        plan.visit_value_ids(|id| visited.push(id));
        assert_eq!(visited, vec![callee, live_scalar, path_index]);

        // Also ensure non-callable targets don't emit bogus callee IDs.
        let mut machine_plan = plan;
        machine_plan.target = TerminalSuspensionCallTarget::Machine(MachineId::new(1).unwrap());
        machine_plan.live_values[0].place = TerminalSuspensionPlace::Structural(
            StructuralArgument::whole(PlaceId::new(1).unwrap(), StructuralAccess::SharedBorrow),
        );
        visited.clear();
        machine_plan.visit_value_ids(|id| visited.push(id));
        assert_eq!(visited, vec![path_index]);
    }
}
