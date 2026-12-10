#![forbid(unsafe_code)]

//! The target-neutral work schedule charges each executed operation and each taken
//! edge. After checking the available quantum and attribution counters, the meter
//! charges its payment source and records the event. A refused charge leaves the
//! local quantum and usage available for the next attempt.

use std::collections::BTreeMap;

use semantic_vocabulary::{EdgeId, OperationId};
use terminal_psi::{Operation, OperationKind, Terminator};

pub use semantic_vocabulary::WorkScheduleIdentity;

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

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct WorkUsage {
    schedule: WorkScheduleIdentity,
    total_units: u64,
    attribution: BTreeMap<WorkChargeSite, WorkAttribution>,
}

impl WorkUsage {
    fn empty(schedule: WorkScheduleIdentity) -> Self {
        Self {
            schedule,
            total_units: 0,
            attribution: BTreeMap::new(),
        }
    }

    pub const fn schedule(&self) -> WorkScheduleIdentity {
        self.schedule
    }

    pub const fn total_units(&self) -> u64 {
        self.total_units
    }

    pub fn attribution(&self) -> &BTreeMap<WorkChargeSite, WorkAttribution> {
        &self.attribution
    }

    pub fn at(&self, site: WorkChargeSite) -> Option<WorkAttribution> {
        self.attribution.get(&site).copied()
    }
}

/// Charge an external budget after the meter has checked its local quantum and counters.
pub trait WorkPayment {
    fn pay(&self, units: u64) -> Result<(), String>;
}

impl WorkPayment for () {
    fn pay(&self, _units: u64) -> Result<(), String> {
        Ok(())
    }
}

#[derive(Debug, Clone)]
pub struct WorkMeter<Payment = ()> {
    schedule: WorkSchedule,
    work_remaining: Option<u64>,
    usage: WorkUsage,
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
            payment,
        }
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

        // Single BTreeMap traversal for both existing and first-time charge sites.
        // If `payment.pay` refuses, a `Vacant` entry is dropped without inserting.
        match self.usage.attribution.entry(site) {
            std::collections::btree_map::Entry::Occupied(mut occupied) => {
                let slot = occupied.get_mut();
                let executions = slot
                    .executions
                    .checked_add(1)
                    .ok_or(WorkMeterError::AccountingOverflow(site))?;
                let attributed_units = slot
                    .units
                    .checked_add(units)
                    .ok_or(WorkMeterError::AccountingOverflow(site))?;
                self.payment
                    .pay(units)
                    .map_err(|reason| WorkMeterError::PaymentRefused { site, reason })?;
                slot.executions = executions;
                slot.units = attributed_units;
            }
            std::collections::btree_map::Entry::Vacant(vacant) => {
                self.payment
                    .pay(units)
                    .map_err(|reason| WorkMeterError::PaymentRefused { site, reason })?;
                vacant.insert(WorkAttribution {
                    executions: 1,
                    units,
                });
            }
        }
        self.usage.total_units = total_units;
        if let Some(remaining) = &mut self.work_remaining {
            *remaining -= units;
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
    fn charge_operation(&mut self, operation: &Operation) -> Result<(), WorkMeterError>;
    fn charge_terminator(&mut self, terminator: &Terminator) -> Result<(), WorkMeterError>;
    fn charge_edge(&mut self, edge: EdgeId, terminator: &Terminator) -> Result<(), WorkMeterError>;
}

impl<P: WorkPayment> ExecutionMeter for WorkMeter<P> {
    fn charge_operation(&mut self, operation: &Operation) -> Result<(), WorkMeterError> {
        WorkMeter::charge_operation(self, operation)
    }
    fn charge_terminator(&mut self, terminator: &Terminator) -> Result<(), WorkMeterError> {
        WorkMeter::charge_terminator(self, terminator)
    }
    fn charge_edge(&mut self, edge: EdgeId, terminator: &Terminator) -> Result<(), WorkMeterError> {
        WorkMeter::charge_edge(self, edge, terminator)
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
        reason: String,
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
            other => write!(formatter, "{other:?}"),
        }
    }
}

impl std::error::Error for WorkMeterError {}
