#![deny(clippy::wildcard_enum_match_arm)]
// Target-neutral work schedule and atomic execution meter (`WorkMeter`) for
// Terminal Psi.
//
// `WorkSchedule::CURRENT` assigns an explicit unit cost to every operation
// kind and terminator. Before charging a site, `WorkMeter::charge` verifies
// remaining local budget and checked-add overflow, then authorizes the
// external `WorkPayment` before mutating or resizing `WorkAttributionMap` so a
// refused charge leaves budget and counters untouched. Per-site attribution
// uses direct 1-based dense `Vec`s up to `DENSE_SITE_LIMIT` (with ZII
// `executions == 0` marking uncharged slots) and spills higher IDs into sorted
// sparse `Vec`s while preserving canonical `WorkChargeSite` `Ord` iteration
// and wire format.
//
// Scope boundary: deterministic work metering and optional batch branch
// profiling only. This crate does not execute instructions, schedule tasks, or
// own host billing policy (which plugs in via `WorkPayment`).
//
// Provenance: integration tests live in `tests/meter.rs`.
#![forbid(unsafe_code)]

use record_storage::{Record, RecordError, RecordReader, RecordWriter};
use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId};
use terminal_psi::{Operation, OperationKind, Terminator};

pub use semantic_vocabulary::WorkScheduleIdentity;

/// Maximum 1-based dense `OperationId` / `EdgeId` stored in direct-indexed flat
/// attribution tables. Sites above this bound fall back to sorted sparse slices
/// so adversarial or synthetic sparse IDs never trigger oversized allocations.
const DENSE_SITE_LIMIT: usize = 65_536;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct WorkSchedule {
    identity: WorkScheduleIdentity,
}

impl WorkSchedule {
    pub const CURRENT: Self = Self {
        identity: match WorkScheduleIdentity::new(1) {
            Some(identity) => identity,
            None => unreachable!(),
        },
    };

    pub const fn identity(self) -> WorkScheduleIdentity {
        self.identity
    }

    pub const fn operation_units(self, kind: &OperationKind) -> u64 {
        match kind {
            OperationKind::EstablishNativeCodeLayout { .. }
            | OperationKind::EstablishAccessReference { .. }
            | OperationKind::EstablishReference { .. }
            | OperationKind::ReleaseReference { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::PackedIntegerUnary { .. }
            | OperationKind::PackedIntegerBinary { .. }
            | OperationKind::PackedIntegerTernary { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishActivationClaim { .. }
            | OperationKind::ReleaseActivationClaim { .. }
            | OperationKind::SplitActivationClaim { .. }
            | OperationKind::MergeActivationClaim { .. }
            | OperationKind::EstablishZeroedStructural { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::EstablishByteSequenceConcatenation { .. }
            | OperationKind::EstablishByteSequenceLiteral { .. }
            | OperationKind::ByteSequenceLength { .. }
            | OperationKind::ByteSequenceRead { .. }
            | OperationKind::ByteSequenceWrite { .. }
            | OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | terminal_psi::element_view_establish_pair_pattern!(..)
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ElementViewRead { .. }
            | OperationKind::ElementViewWrite { .. }
            | OperationKind::ElementViewSubslice { .. }
            | OperationKind::ElementViewFixedArray { .. }
            | OperationKind::EstablishTrivialAffineLocal { .. }
            | OperationKind::EstablishStructuralArray { .. }
            | OperationKind::EstablishRecord { .. }
            | OperationKind::EstablishStructuralCase { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | terminal_psi::call_structural_pair_pattern!(..)
            | OperationKind::SelectMachine { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::WriteOnlyPrimitiveStore { .. }
            | OperationKind::EstablishPrimitiveLocal { .. }
            | OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::AtomicAccess { .. }
            | OperationKind::AtomicFence { .. }
            | OperationKind::StructuralScalarFieldStore { .. }
            | terminal_psi::move_or_store_structural_field_pattern!()
            | OperationKind::MoveStructuralValue { .. }
            | OperationKind::DecomposeStructuralValue { .. }
            | OperationKind::TransformContent { .. }
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::StructuralByteSequenceFieldStore { .. }
            | OperationKind::StructuralByteSequenceFieldLength { .. }
            | OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | OperationKind::StructuralByteSequenceFieldRead { .. }
            | OperationKind::StructuralByteViewFieldStore { .. }
            | OperationKind::BoundaryCall { .. }
            | OperationKind::PortWrite { .. }
            | OperationKind::RegisterAccess { .. }
            | OperationKind::IntegerConstant { .. }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::IntegerBitOp { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::CpuSupports { .. }
            | OperationKind::BooleanStructuralField { .. }
            | OperationKind::StructuralCaseMembership { .. }
            | terminal_psi::structural_leaf_copy_pair_pattern!()
            | OperationKind::ScalarStructuralField { .. }
            | OperationKind::BooleanNot { .. }
            | OperationKind::BooleanEqual { .. }
            | OperationKind::IntegerEqual { .. }
            | terminal_psi::integer_less_or_equal_pair_pattern!(..)
            | OperationKind::IntegerBitwiseNot { .. }
            | OperationKind::IntegerWiden { .. }
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::IntegerBitwiseAnd { .. }
            | OperationKind::IntegerBitwiseOr { .. }
            | OperationKind::IntegerBitwiseXor { .. }
            | OperationKind::WrappingIntegerShiftLeft { .. }
            | OperationKind::WrappingIntegerShiftRight { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | terminal_psi::integer_arithmetic_operations!()
            | OperationKind::TrappingInteger { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::StorageAddress { .. }
            | OperationKind::StorageAlignment { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::BorrowAt { .. }
            | OperationKind::UpgradeMutability { .. }
            | OperationKind::GlobalDescriptorTable { .. }
            | OperationKind::FxState { .. }
            | OperationKind::ActivateTaskRegister { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReloadSegmentDescriptors { .. }
            | OperationKind::ReadSegmentSelector { .. } => 1,
        }
    }

    pub const fn terminator_units(self, terminator: &Terminator) -> u64 {
        match terminator {
            Terminator::Jump { .. }
            | Terminator::Conditional { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::EliminateEmpty { .. }
            | terminal_psi::terminator_return_pair_pattern!(..)
            | Terminator::ReturnStructural { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. } => 1,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum WorkChargeSite {
    Operation(OperationId),
    Edge(EdgeId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, record_storage::Record)]
pub struct WorkAttribution {
    executions: u64,
    units: u64,
}

impl WorkAttribution {
    pub const fn executions(self) -> u64 {
        self.executions
    }

    pub const fn units(self) -> u64 {
        self.units
    }
}

/// Dense direct-indexed per-site work attribution table with sorted sparse overflow.
///
/// Every charged site has `executions >= 1`, so ZII `WorkAttribution::default()`
/// (`executions == 0`) marks an uncharged dense slot without wrapping in `Option`.
/// Iteration yields entries in the exact canonical `WorkChargeSite` `Ord` order
/// (`Operation(1..)` followed by `Edge(1..)`), matching `BTreeMap`'s wire format.
#[derive(Debug, Clone, Default)]
pub struct WorkAttributionMap {
    operations: Vec<WorkAttribution>, // 0-based dense slots for `OperationId` 1..=DENSE_SITE_LIMIT; `executions == 0` means empty.
    edges: Vec<WorkAttribution>, // 0-based dense slots for `EdgeId` 1..=DENSE_SITE_LIMIT; `executions == 0` means empty.
    sparse_ops: Vec<(OperationId, WorkAttribution)>, // Sorted ascending by `OperationId` for IDs > DENSE_SITE_LIMIT.
    sparse_edges: Vec<(EdgeId, WorkAttribution)>, // Sorted ascending by `EdgeId` for IDs > DENSE_SITE_LIMIT.
    populated: usize, // Total charged sites across dense and sparse tables.
}

impl WorkAttributionMap {
    pub const fn len(&self) -> usize {
        self.populated
    }

    pub const fn is_empty(&self) -> bool {
        self.populated == 0
    }

    pub fn get(&self, site: &WorkChargeSite) -> Option<&WorkAttribution> {
        match *site {
            WorkChargeSite::Operation(id) => {
                let raw = id.get() - 1;
                if raw < DENSE_SITE_LIMIT as u64 {
                    self.operations
                        .get(raw as usize)
                        .filter(|row| row.executions > 0)
                } else {
                    Self::lookup_sparse(&self.sparse_ops, id)
                }
            }
            WorkChargeSite::Edge(id) => {
                let raw = id.get() - 1;
                if raw < DENSE_SITE_LIMIT as u64 {
                    self.edges
                        .get(raw as usize)
                        .filter(|row| row.executions > 0)
                } else {
                    Self::lookup_sparse(&self.sparse_edges, id)
                }
            }
        }
    }

    fn lookup_sparse<K: Copy + Ord>(
        entries: &[(K, WorkAttribution)],
        id: K,
    ) -> Option<&WorkAttribution> {
        let &(first, _) = entries.first()?;
        if id <= first {
            return (id == first).then_some(&entries[0].1);
        }
        let last_index = entries.len() - 1;
        let last = entries[last_index].0;
        if id >= last {
            return (id == last).then_some(&entries[last_index].1);
        }
        if last_index <= 1 {
            return None;
        }
        let offset = entries[1..last_index]
            .binary_search_by_key(&id, |(candidate, _)| *candidate)
            .ok()?;
        Some(&entries[1 + offset].1)
    }

    fn insert_sparse_unique<K: Copy + Ord>(
        entries: &mut Vec<(K, WorkAttribution)>,
        id: K,
        row: WorkAttribution,
    ) -> bool {
        let Some(&(last, _)) = entries.last() else {
            entries.push((id, row));
            return true;
        };
        if id >= last {
            if id == last {
                return false;
            }
            entries.push((id, row));
            return true;
        }
        let first = entries[0].0;
        if id <= first {
            if id == first {
                return false;
            }
            entries.push((id, row));
            entries.rotate_right(1);
            return true;
        }
        let last_index = entries.len() - 1;
        if last_index <= 1 {
            entries.push((id, row));
            entries[1..].rotate_right(1);
            return true;
        }
        match entries[1..last_index].binary_search_by_key(&id, |(candidate, _)| *candidate) {
            Ok(_) => false,
            Err(offset) => {
                entries.push((id, row));
                entries[1 + offset..].rotate_right(1);
                true
            }
        }
    }

    pub fn values(&self) -> impl Iterator<Item = &WorkAttribution> {
        self.operations
            .iter()
            .filter(|row| row.executions > 0)
            .chain(self.sparse_ops.iter().map(|(_, row)| row))
            .chain(self.edges.iter().filter(|row| row.executions > 0))
            .chain(self.sparse_edges.iter().map(|(_, row)| row))
    }

    pub fn keys(&self) -> impl Iterator<Item = WorkChargeSite> + '_ {
        self.iter().map(|(site, _)| site)
    }

    pub fn iter(&self) -> impl Iterator<Item = (WorkChargeSite, WorkAttribution)> + '_ {
        self.operations
            .iter()
            .enumerate()
            .filter(|(_, row)| row.executions > 0)
            .map(|(index, row)| {
                (
                    WorkChargeSite::Operation(
                        OperationId::new((index as u64) + 1)
                            .expect("dense operation index is nonzero"),
                    ),
                    *row,
                )
            })
            .chain(
                self.sparse_ops
                    .iter()
                    .map(|(id, row)| (WorkChargeSite::Operation(*id), *row)),
            )
            .chain(
                self.edges
                    .iter()
                    .enumerate()
                    .filter(|(_, row)| row.executions > 0)
                    .map(|(index, row)| {
                        (
                            WorkChargeSite::Edge(
                                EdgeId::new((index as u64) + 1)
                                    .expect("dense edge index is nonzero"),
                            ),
                            *row,
                        )
                    }),
            )
            .chain(
                self.sparse_edges
                    .iter()
                    .map(|(id, row)| (WorkChargeSite::Edge(*id), *row)),
            )
    }

    fn insert_unique(&mut self, site: WorkChargeSite, row: WorkAttribution) -> bool {
        debug_assert!(row.executions > 0);
        match site {
            WorkChargeSite::Operation(id) => {
                let raw = id.get() - 1;
                if raw < DENSE_SITE_LIMIT as u64 {
                    let index = raw as usize;
                    if index < self.operations.len() && self.operations[index].executions > 0 {
                        return false;
                    }
                    if index >= self.operations.len() {
                        self.operations
                            .resize(index + 1, WorkAttribution::default());
                    }
                    self.operations[index] = row;
                    self.populated += 1;
                    true
                } else if Self::insert_sparse_unique(&mut self.sparse_ops, id, row) {
                    self.populated += 1;
                    true
                } else {
                    false
                }
            }
            WorkChargeSite::Edge(id) => {
                let raw = id.get() - 1;
                if raw < DENSE_SITE_LIMIT as u64 {
                    let index = raw as usize;
                    if index < self.edges.len() && self.edges[index].executions > 0 {
                        return false;
                    }
                    if index >= self.edges.len() {
                        self.edges.resize(index + 1, WorkAttribution::default());
                    }
                    self.edges[index] = row;
                    self.populated += 1;
                    true
                } else if Self::insert_sparse_unique(&mut self.sparse_edges, id, row) {
                    self.populated += 1;
                    true
                } else {
                    false
                }
            }
        }
    }
}

fn dense_slices_equal(left: &[WorkAttribution], right: &[WorkAttribution]) -> bool {
    let common = left.len().min(right.len());
    left[..common] == right[..common]
        && left[common..].iter().all(|row| row.executions == 0)
        && right[common..].iter().all(|row| row.executions == 0)
}

impl PartialEq for WorkAttributionMap {
    fn eq(&self, other: &Self) -> bool {
        self.populated == other.populated
            && self.sparse_ops == other.sparse_ops
            && self.sparse_edges == other.sparse_edges
            && dense_slices_equal(&self.operations, &other.operations)
            && dense_slices_equal(&self.edges, &other.edges)
    }
}

impl Eq for WorkAttributionMap {}

impl Record for WorkAttributionMap {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        // Renumbering can permute IDs out of our current dense/sparse order,
        // so sort by encoded key bytes to preserve canonical wire order.
        if output.is_renumbering() {
            let entries: Vec<(WorkChargeSite, WorkAttribution)> = self.iter().collect();
            return output.record(|output| {
                output.sequence(entries.len())?;
                record_storage::write_in_canonical_key_order(
                    entries.iter().map(|(site, row)| (site, *row)),
                    output,
                    |site, row, output| {
                        site.write(output)?;
                        row.write(output)
                    },
                )
            });
        }
        output.sequence(self.len())?;
        for (site, row) in self.iter() {
            site.write(output)?;
            row.write(output)?;
        }
        Ok(())
    }

    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        let length = input.sequence::<(WorkChargeSite, WorkAttribution)>()?;
        let mut map = Self::default();
        for _ in 0..length {
            let site = WorkChargeSite::read(input)?;
            let row = WorkAttribution::read(input)?;
            if row.executions == 0 {
                return Err(input.error("zero work attribution"));
            }
            if !map.insert_unique(site, row) {
                return Err(input.error("duplicate map key"));
            }
        }
        Ok(map)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct WorkUsage {
    schedule: WorkScheduleIdentity,
    total_units: u64,
    attribution: WorkAttributionMap,
}

impl WorkUsage {
    fn empty(schedule: WorkScheduleIdentity) -> Self {
        Self {
            schedule,
            total_units: 0,
            attribution: WorkAttributionMap::default(),
        }
    }

    pub const fn schedule(&self) -> WorkScheduleIdentity {
        self.schedule
    }

    pub const fn total_units(&self) -> u64 {
        self.total_units
    }

    pub fn attribution(&self) -> &WorkAttributionMap {
        &self.attribution
    }

    pub fn at(&self, site: WorkChargeSite) -> Option<WorkAttribution> {
        self.attribution.get(&site).copied()
    }
}

/// Charge an external budget after the meter has checked its local quantum and counters.
pub trait WorkPayment {
    /// True only when `pay` is guaranteed to succeed with no side effects.
    const IS_NOOP: bool = false;

    fn pay(&self, units: u64) -> Result<(), String>;
}

impl WorkPayment for () {
    const IS_NOOP: bool = true;

    #[inline(always)]
    fn pay(&self, _units: u64) -> Result<(), String> {
        Ok(())
    }
}

/// Batch-only attribution. Edge ids repeat across machines and components.
/// Counters are bounded by the corresponding successfully charged edge.
#[derive(Debug, Clone)]
pub struct BranchCount {
    pub machine: MachineId,
    pub block: BlockId,
    pub edge: EdgeId,
    pub executions: u64,
}

#[derive(Debug, Clone)]
struct BranchProfile {
    root: terminal_psi::TerminalPsiIdentity,
    rows: Vec<BranchCount>,
}

#[derive(Debug, Clone)]
pub struct WorkMeter<Payment = ()> {
    schedule: WorkSchedule,
    work_remaining: Option<u64>, // `None` means unbounded; `Some(n)` enforces an atomic budget ceiling.
    usage: WorkUsage,
    branches: Option<Box<BranchProfile>>, // Allocated only when batch branch profiling is enabled.
    payment: Payment,
}

impl WorkMeter {
    pub fn unbounded() -> Self {
        Self::with_payment((), None)
    }

    pub fn with_budget(units: u64) -> Self {
        Self::with_payment((), Some(units))
    }
}

impl<Payment: WorkPayment> WorkMeter<Payment> {
    pub fn with_payment(payment: Payment, work_remaining: Option<u64>) -> Self {
        let schedule = WorkSchedule::CURRENT;
        Self {
            schedule,
            work_remaining,
            usage: WorkUsage::empty(schedule.identity()),
            branches: None,
            payment,
        }
    }

    pub fn profile_branches(
        &mut self,
        root: terminal_psi::TerminalPsiIdentity,
        module: &terminal_psi::TerminalModule,
    ) {
        let mut rows = Vec::new();
        for machine in &module.machines {
            for block in &machine.blocks {
                if block.terminator.edges().take(2).count() > 1 {
                    rows.extend(block.terminator.edges().map(|edge| BranchCount {
                        machine: machine.id,
                        block: block.id,
                        edge,
                        executions: 0,
                    }));
                }
            }
        }
        rows.sort_unstable_by_key(|row| (row.machine, row.edge));
        self.branches = Some(Box::new(BranchProfile { root, rows }));
    }

    pub fn take_branch_counts(&mut self) -> Vec<BranchCount> {
        self.branches
            .take()
            .map(|profile| profile.rows)
            .unwrap_or_default()
    }

    pub fn payment(&self) -> &Payment {
        &self.payment
    }

    pub const fn schedule(&self) -> WorkSchedule {
        self.schedule
    }

    pub const fn work_remaining(&self) -> Option<u64> {
        self.work_remaining
    }

    pub const fn usage(&self) -> &WorkUsage {
        &self.usage
    }

    pub fn into_usage(self) -> WorkUsage {
        self.usage
    }

    pub fn replenish(&mut self, additional_units: u64) -> Result<(), WorkMeterError> {
        let Some(remaining) = self.work_remaining else {
            return Ok(());
        };
        self.work_remaining = Some(
            remaining
                .checked_add(additional_units)
                .ok_or(WorkMeterError::BudgetOverflow)?,
        );
        Ok(())
    }

    #[inline]
    pub fn charge_operation(&mut self, operation: &Operation) -> Result<(), WorkMeterError> {
        self.charge(
            WorkChargeSite::Operation(operation.id),
            self.schedule.operation_units(&operation.kind),
        )
    }

    #[inline]
    pub fn charge_terminator(&mut self, terminator: &Terminator) -> Result<(), WorkMeterError> {
        let edge = match terminator {
            Terminator::Jump { edge, .. }
            | terminal_psi::terminator_return_pair_pattern!(edge, ..)
            | Terminator::ReturnStructural { edge, .. }
            | Terminator::Crash { edge, .. }
            | Terminator::PrivilegeExit { edge, .. }
            | Terminator::EliminateEmpty { edge, .. }
            | Terminator::InvokeNoNormal { edge, .. }
            | Terminator::ExternalCompletion { edge, .. } => *edge,
            Terminator::Conditional { .. } | Terminator::StructuralCase { .. } => {
                return Err(WorkMeterError::ConditionalEdgeNotSelected);
            }
        };
        // `edge` was read directly from `terminator`, so skip the redundant
        // `terminator.edges().any(...)` ownership scan performed by `charge_edge`.
        self.charge(
            WorkChargeSite::Edge(edge),
            self.schedule.terminator_units(terminator),
        )
    }

    #[inline]
    pub fn charge_edge(
        &mut self,
        edge: EdgeId,
        terminator: &Terminator,
    ) -> Result<(), WorkMeterError> {
        if !terminator.edges().any(|candidate| candidate == edge) {
            return Err(WorkMeterError::EdgeNotOwnedByTerminator(edge));
        }
        self.charge(
            WorkChargeSite::Edge(edge),
            self.schedule.terminator_units(terminator),
        )
    }

    #[inline(always)]
    pub fn charge_verified_operation(
        &mut self,
        operation: OperationId,
        units: u64,
    ) -> Result<(), WorkMeterError> {
        if let Some(remaining) = self.work_remaining.as_mut() {
            let rem = *remaining;
            if rem < units {
                return self.charge_exhausted_cold(
                    WorkChargeSite::Operation(operation),
                    units,
                    rem,
                );
            }
            if let Ok(index) = usize::try_from(operation.get() - 1)
                && let Some(slot) = self.usage.attribution.operations.get_mut(index)
                && slot.executions > 0
                && let Some(total_units) = self.usage.total_units.checked_add(units)
                && let Some(executions) = slot.executions.checked_add(1)
                && let Some(attributed_units) = slot.units.checked_add(units)
            {
                if let Err(reason) = self.payment.pay(units) {
                    return Err(WorkMeterError::PaymentRefused {
                        site: WorkChargeSite::Operation(operation),
                        reason: reason.into(),
                    });
                }
                *slot = WorkAttribution {
                    executions,
                    units: attributed_units,
                };
                self.usage.total_units = total_units;
                *remaining = rem - units;
                return Ok(());
            }
        } else if let Ok(index) = usize::try_from(operation.get() - 1)
            && let Some(slot) = self.usage.attribution.operations.get_mut(index)
            && slot.executions > 0
            && let Some(total_units) = self.usage.total_units.checked_add(units)
            && let Some(executions) = slot.executions.checked_add(1)
            && let Some(attributed_units) = slot.units.checked_add(units)
        {
            if let Err(reason) = self.payment.pay(units) {
                return Err(WorkMeterError::PaymentRefused {
                    site: WorkChargeSite::Operation(operation),
                    reason: reason.into(),
                });
            }
            *slot = WorkAttribution {
                executions,
                units: attributed_units,
            };
            self.usage.total_units = total_units;
            return Ok(());
        }
        self.charge_verified_cold(WorkChargeSite::Operation(operation), units)
    }

    #[inline(always)]
    pub fn charge_verified_edge(&mut self, edge: EdgeId, units: u64) -> Result<(), WorkMeterError> {
        if let Some(remaining) = self.work_remaining.as_mut() {
            let rem = *remaining;
            if rem < units {
                return self.charge_exhausted_cold(WorkChargeSite::Edge(edge), units, rem);
            }
            if let Ok(index) = usize::try_from(edge.get() - 1)
                && let Some(slot) = self.usage.attribution.edges.get_mut(index)
                && slot.executions > 0
                && let Some(total_units) = self.usage.total_units.checked_add(units)
                && let Some(executions) = slot.executions.checked_add(1)
                && let Some(attributed_units) = slot.units.checked_add(units)
            {
                if let Err(reason) = self.payment.pay(units) {
                    return Err(WorkMeterError::PaymentRefused {
                        site: WorkChargeSite::Edge(edge),
                        reason: reason.into(),
                    });
                }
                *slot = WorkAttribution {
                    executions,
                    units: attributed_units,
                };
                self.usage.total_units = total_units;
                *remaining = rem - units;
                return Ok(());
            }
        } else if let Ok(index) = usize::try_from(edge.get() - 1)
            && let Some(slot) = self.usage.attribution.edges.get_mut(index)
            && slot.executions > 0
            && let Some(total_units) = self.usage.total_units.checked_add(units)
            && let Some(executions) = slot.executions.checked_add(1)
            && let Some(attributed_units) = slot.units.checked_add(units)
        {
            if let Err(reason) = self.payment.pay(units) {
                return Err(WorkMeterError::PaymentRefused {
                    site: WorkChargeSite::Edge(edge),
                    reason: reason.into(),
                });
            }
            *slot = WorkAttribution {
                executions,
                units: attributed_units,
            };
            self.usage.total_units = total_units;
            return Ok(());
        }
        self.charge_verified_cold(WorkChargeSite::Edge(edge), units)
    }

    #[cold]
    #[inline(never)]
    fn charge_exhausted_cold(
        &self,
        site: WorkChargeSite,
        required_units: u64,
        remaining_units: u64,
    ) -> Result<(), WorkMeterError> {
        Err(WorkMeterError::Exhausted(WorkBudgetExhausted {
            schedule: self.schedule.identity(),
            site,
            required_units,
            remaining_units,
            work_used: self.usage.total_units,
        }))
    }

    #[cold]
    #[inline(never)]
    fn charge_verified_cold(
        &mut self,
        site: WorkChargeSite,
        units: u64,
    ) -> Result<(), WorkMeterError> {
        self.charge(site, units)
    }

    #[inline(always)]
    pub fn has_branch_profile(&self) -> bool {
        self.branches.is_some()
    }

    /// Maximum work units that may be deferred across straight-line fast blocks
    /// and edges without risking budget exhaustion, accounting overflow, payment
    /// refusal, or missed branch profiling.
    #[inline(always)]
    pub fn deferred_work_headroom(&self) -> Option<u64> {
        if !Payment::IS_NOOP || self.branches.is_some() {
            return None;
        }
        let total_room = u64::MAX - self.usage.total_units;
        Some(match self.work_remaining {
            Some(remaining) => remaining.min(total_room),
            None => total_room,
        })
    }

    #[inline]
    pub fn commit_deferred_total(&mut self, units: u64) {
        self.usage.total_units += units;
        if let Some(remaining) = &mut self.work_remaining {
            *remaining -= units;
        }
    }

    #[inline]
    pub fn attribute_deferred_operation(&mut self, operation: OperationId, units: u64, count: u64) {
        if count == 0 {
            return;
        }
        let added_units = units * count;
        let raw = operation.get() - 1;
        if raw < DENSE_SITE_LIMIT as u64 {
            Self::attribute_deferred_dense(
                &mut self.usage.attribution.operations,
                &mut self.usage.attribution.populated,
                raw as usize,
                count,
                added_units,
            );
        } else {
            Self::attribute_deferred_sparse(
                &mut self.usage.attribution.sparse_ops,
                &mut self.usage.attribution.populated,
                operation,
                count,
                added_units,
            );
        }
    }

    #[inline]
    pub fn attribute_deferred_edge(&mut self, edge: EdgeId, units: u64, count: u64) {
        if count == 0 {
            return;
        }
        let added_units = units * count;
        let raw = edge.get() - 1;
        if raw < DENSE_SITE_LIMIT as u64 {
            Self::attribute_deferred_dense(
                &mut self.usage.attribution.edges,
                &mut self.usage.attribution.populated,
                raw as usize,
                count,
                added_units,
            );
        } else {
            Self::attribute_deferred_sparse(
                &mut self.usage.attribution.sparse_edges,
                &mut self.usage.attribution.populated,
                edge,
                count,
                added_units,
            );
        }
    }

    #[inline]
    fn attribute_deferred_dense(
        slots: &mut Vec<WorkAttribution>,
        populated: &mut usize,
        index: usize,
        count: u64,
        added_units: u64,
    ) {
        if index >= slots.len() {
            slots.resize(index + 1, WorkAttribution::default());
        }
        let slot = &mut slots[index];
        if slot.executions == 0 {
            *populated += 1;
        }
        slot.executions += count;
        slot.units += added_units;
    }

    #[cold]
    fn attribute_deferred_sparse<Id: Copy + Ord>(
        entries: &mut Vec<(Id, WorkAttribution)>,
        populated: &mut usize,
        id: Id,
        count: u64,
        added_units: u64,
    ) {
        match entries.binary_search_by_key(&id, |(candidate, _)| *candidate) {
            Ok(index) => {
                entries[index].1.executions += count;
                entries[index].1.units += added_units;
            }
            Err(index) => {
                entries.push((
                    id,
                    WorkAttribution {
                        executions: count,
                        units: added_units,
                    },
                ));
                entries[index..].rotate_right(1);
                *populated += 1;
            }
        }
    }

    #[cold]
    pub fn record_verified_branch(
        &mut self,
        program: terminal_psi::TerminalPsiIdentity,
        machine: MachineId,
        edge: EdgeId,
    ) {
        if let Some(profile) = &mut self.branches
            && profile.root == program
            && let Ok(row_index) = profile
                .rows
                .binary_search_by_key(&(machine, edge), |row| (row.machine, row.edge))
        {
            profile.rows[row_index].executions += 1;
        }
    }

    #[inline]
    fn charge(&mut self, site: WorkChargeSite, units: u64) -> Result<(), WorkMeterError> {
        if let Some(remaining) = self.work_remaining
            && remaining < units
        {
            return Err(WorkMeterError::Exhausted(WorkBudgetExhausted {
                schedule: self.schedule.identity(),
                site,
                required_units: units,
                remaining_units: remaining,
                work_used: self.usage.total_units,
            }));
        }

        let total_units = self
            .usage
            .total_units
            .checked_add(units)
            .ok_or(WorkMeterError::AccountingOverflow(site))?;

        // Dense O(1) direct-indexed fast path for 1-based IDs within `DENSE_SITE_LIMIT`.
        // Payment is authorized before any resize/insert so refusals leave usage untouched.
        match site {
            WorkChargeSite::Operation(id) => {
                let raw = id.get() - 1;
                if raw < DENSE_SITE_LIMIT as u64 {
                    Self::charge_dense(
                        &mut self.usage.attribution.operations,
                        &mut self.usage.attribution.populated,
                        &self.payment,
                        site,
                        raw as usize,
                        units,
                    )?;
                } else {
                    Self::charge_sparse(
                        &mut self.usage.attribution.sparse_ops,
                        &mut self.usage.attribution.populated,
                        &self.payment,
                        site,
                        id,
                        units,
                    )?;
                }
            }
            WorkChargeSite::Edge(id) => {
                let raw = id.get() - 1;
                if raw < DENSE_SITE_LIMIT as u64 {
                    Self::charge_dense(
                        &mut self.usage.attribution.edges,
                        &mut self.usage.attribution.populated,
                        &self.payment,
                        site,
                        raw as usize,
                        units,
                    )?;
                } else {
                    Self::charge_sparse(
                        &mut self.usage.attribution.sparse_edges,
                        &mut self.usage.attribution.populated,
                        &self.payment,
                        site,
                        id,
                        units,
                    )?;
                }
            }
        }
        self.usage.total_units = total_units;
        if let Some(remaining) = &mut self.work_remaining {
            *remaining -= units;
        }
        Ok(())
    }

    #[inline]
    fn charge_dense(
        slots: &mut Vec<WorkAttribution>,
        populated: &mut usize,
        payment: &Payment,
        site: WorkChargeSite,
        index: usize,
        units: u64,
    ) -> Result<(), WorkMeterError> {
        if let Some(slot) = slots.get_mut(index)
            && slot.executions > 0
        {
            let executions = slot
                .executions
                .checked_add(1)
                .ok_or(WorkMeterError::AccountingOverflow(site))?;
            let attributed_units = slot
                .units
                .checked_add(units)
                .ok_or(WorkMeterError::AccountingOverflow(site))?;
            payment
                .pay(units)
                .map_err(|reason| WorkMeterError::PaymentRefused {
                    site,
                    reason: reason.into(),
                })?;
            *slot = WorkAttribution {
                executions,
                units: attributed_units,
            };
            return Ok(());
        }
        Self::charge_dense_cold(slots, populated, payment, site, index, units)
    }

    #[cold]
    fn charge_dense_cold(
        slots: &mut Vec<WorkAttribution>,
        populated: &mut usize,
        payment: &Payment,
        site: WorkChargeSite,
        index: usize,
        units: u64,
    ) -> Result<(), WorkMeterError> {
        payment
            .pay(units)
            .map_err(|reason| WorkMeterError::PaymentRefused {
                site,
                reason: reason.into(),
            })?;
        if index >= slots.len() {
            slots.resize(index + 1, WorkAttribution::default());
        }
        slots[index] = WorkAttribution {
            executions: 1,
            units,
        };
        *populated += 1;
        Ok(())
    }

    // Check the tail element first since synthetic/ascending sparse IDs
    // typically append or re-hit the highest seen site.
    #[cold]
    fn charge_sparse<Id: Copy + Ord>(
        entries: &mut Vec<(Id, WorkAttribution)>,
        populated: &mut usize,
        payment: &Payment,
        site: WorkChargeSite,
        id: Id,
        units: u64,
    ) -> Result<(), WorkMeterError> {
        if let Some((last_id, last_slot)) = entries.last_mut() {
            match (*last_id).cmp(&id) {
                std::cmp::Ordering::Equal => {
                    let executions = last_slot
                        .executions
                        .checked_add(1)
                        .ok_or(WorkMeterError::AccountingOverflow(site))?;
                    let attributed_units = last_slot
                        .units
                        .checked_add(units)
                        .ok_or(WorkMeterError::AccountingOverflow(site))?;
                    payment
                        .pay(units)
                        .map_err(|reason| WorkMeterError::PaymentRefused {
                            site,
                            reason: reason.into(),
                        })?;
                    *last_slot = WorkAttribution {
                        executions,
                        units: attributed_units,
                    };
                    return Ok(());
                }
                std::cmp::Ordering::Less => {
                    payment
                        .pay(units)
                        .map_err(|reason| WorkMeterError::PaymentRefused {
                            site,
                            reason: reason.into(),
                        })?;
                    entries.push((
                        id,
                        WorkAttribution {
                            executions: 1,
                            units,
                        },
                    ));
                    *populated += 1;
                    return Ok(());
                }
                std::cmp::Ordering::Greater => {}
            }
        } else {
            payment
                .pay(units)
                .map_err(|reason| WorkMeterError::PaymentRefused {
                    site,
                    reason: reason.into(),
                })?;
            entries.push((
                id,
                WorkAttribution {
                    executions: 1,
                    units,
                },
            ));
            *populated += 1;
            return Ok(());
        }
        let last_index = entries.len() - 1;
        let lookup = if id <= entries[0].0 {
            if id == entries[0].0 { Ok(0) } else { Err(0) }
        } else if last_index <= 1 {
            Err(1)
        } else {
            match entries[1..last_index].binary_search_by_key(&id, |(candidate, _)| *candidate) {
                Ok(offset) => Ok(1 + offset),
                Err(offset) => Err(1 + offset),
            }
        };
        match lookup {
            Ok(index) => {
                let slot = &mut entries[index].1;
                let executions = slot
                    .executions
                    .checked_add(1)
                    .ok_or(WorkMeterError::AccountingOverflow(site))?;
                let attributed_units = slot
                    .units
                    .checked_add(units)
                    .ok_or(WorkMeterError::AccountingOverflow(site))?;
                payment
                    .pay(units)
                    .map_err(|reason| WorkMeterError::PaymentRefused {
                        site,
                        reason: reason.into(),
                    })?;
                *slot = WorkAttribution {
                    executions,
                    units: attributed_units,
                };
            }
            Err(slot) => {
                payment
                    .pay(units)
                    .map_err(|reason| WorkMeterError::PaymentRefused {
                        site,
                        reason: reason.into(),
                    })?;
                entries.push((
                    id,
                    WorkAttribution {
                        executions: 1,
                        units,
                    },
                ));
                entries[slot..].rotate_right(1);
                *populated += 1;
            }
        }
        Ok(())
    }
}

mod private {
    pub trait Sealed {}
}
impl<P: WorkPayment> private::Sealed for WorkMeter<P> {}

/// Execution charges the same schedule and counters for every kind of budget.
pub trait ExecutionMeter: private::Sealed {
    fn charge_successor(
        &mut self,
        program: terminal_psi::TerminalPsiIdentity,
        machine: MachineId,
        edge: EdgeId,
        terminator: &Terminator,
    ) -> Result<(), WorkMeterError>;
    fn charge_operation(&mut self, operation: &Operation) -> Result<(), WorkMeterError>;
    fn charge_terminator(&mut self, terminator: &Terminator) -> Result<(), WorkMeterError>;
    fn charge_edge(&mut self, edge: EdgeId, terminator: &Terminator) -> Result<(), WorkMeterError>;
    fn charge_verified_operation(
        &mut self,
        operation: OperationId,
        units: u64,
    ) -> Result<(), WorkMeterError>;
    fn charge_verified_edge(&mut self, edge: EdgeId, units: u64) -> Result<(), WorkMeterError>;
    fn has_branch_profile(&self) -> bool;
    fn record_verified_branch(
        &mut self,
        program: terminal_psi::TerminalPsiIdentity,
        machine: MachineId,
        edge: EdgeId,
    );
    fn deferred_work_headroom(&self) -> Option<u64>;
    fn commit_deferred_total(&mut self, units: u64);
    fn attribute_deferred_operation(&mut self, operation: OperationId, units: u64, count: u64);
    fn attribute_deferred_edge(&mut self, edge: EdgeId, units: u64, count: u64);
}

impl<P: WorkPayment> ExecutionMeter for WorkMeter<P> {
    #[inline]
    fn charge_successor(
        &mut self,
        program: terminal_psi::TerminalPsiIdentity,
        machine: MachineId,
        edge: EdgeId,
        terminator: &Terminator,
    ) -> Result<(), WorkMeterError> {
        self.charge_edge(edge, terminator)?;
        if self.branches.is_some() {
            self.record_verified_branch(program, machine, edge);
        }
        Ok(())
    }
    #[inline]
    fn charge_operation(&mut self, operation: &Operation) -> Result<(), WorkMeterError> {
        WorkMeter::charge_operation(self, operation)
    }
    #[inline]
    fn charge_terminator(&mut self, terminator: &Terminator) -> Result<(), WorkMeterError> {
        WorkMeter::charge_terminator(self, terminator)
    }
    #[inline]
    fn charge_edge(&mut self, edge: EdgeId, terminator: &Terminator) -> Result<(), WorkMeterError> {
        WorkMeter::charge_edge(self, edge, terminator)
    }
    #[inline(always)]
    fn charge_verified_operation(
        &mut self,
        operation: OperationId,
        units: u64,
    ) -> Result<(), WorkMeterError> {
        WorkMeter::charge_verified_operation(self, operation, units)
    }
    #[inline(always)]
    fn charge_verified_edge(&mut self, edge: EdgeId, units: u64) -> Result<(), WorkMeterError> {
        WorkMeter::charge_verified_edge(self, edge, units)
    }
    #[inline(always)]
    fn has_branch_profile(&self) -> bool {
        WorkMeter::has_branch_profile(self)
    }
    #[inline]
    fn record_verified_branch(
        &mut self,
        program: terminal_psi::TerminalPsiIdentity,
        machine: MachineId,
        edge: EdgeId,
    ) {
        WorkMeter::record_verified_branch(self, program, machine, edge);
    }
    #[inline(always)]
    fn deferred_work_headroom(&self) -> Option<u64> {
        WorkMeter::deferred_work_headroom(self)
    }
    #[inline]
    fn commit_deferred_total(&mut self, units: u64) {
        WorkMeter::commit_deferred_total(self, units);
    }
    #[inline]
    fn attribute_deferred_operation(&mut self, operation: OperationId, units: u64, count: u64) {
        WorkMeter::attribute_deferred_operation(self, operation, units, count);
    }
    #[inline]
    fn attribute_deferred_edge(&mut self, edge: EdgeId, units: u64, count: u64) {
        WorkMeter::attribute_deferred_edge(self, edge, units, count);
    }
}

impl Default for WorkMeter {
    fn default() -> Self {
        Self::unbounded()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WorkBudgetExhausted {
    pub schedule: WorkScheduleIdentity,
    pub site: WorkChargeSite,
    pub required_units: u64,
    pub remaining_units: u64,
    pub work_used: u64,
}

impl std::fmt::Display for WorkBudgetExhausted {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "Work budget exhausted: {} {} used, {} remaining; next charge requires {} (schedule {})",
            self.work_used,
            if self.work_used == 1 { "unit" } else { "units" },
            self.remaining_units,
            self.required_units,
            self.schedule.marker()
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WorkMeterError {
    PaymentRefused {
        site: WorkChargeSite,
        reason: Box<str>,
    },
    ConditionalEdgeNotSelected,
    EdgeNotOwnedByTerminator(EdgeId),
    Exhausted(WorkBudgetExhausted),
    AccountingOverflow(WorkChargeSite),
    BudgetOverflow,
}

impl std::fmt::Display for WorkMeterError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::PaymentRefused { site, reason } => write!(formatter, "{reason} at {site:?}"),
            Self::Exhausted(exhaustion) => exhaustion.fmt(formatter),
            Self::ConditionalEdgeNotSelected
            | Self::EdgeNotOwnedByTerminator(_)
            | Self::AccountingOverflow(_)
            | Self::BudgetOverflow => write!(formatter, "{self:?}"),
        }
    }
}

impl std::error::Error for WorkMeterError {}
