// Authorizes field and region-projection operations against admitted `ValidatedAccessFields` permissions, observation models, atomic orderings, and both live borrow polarities.

use access_admission::{AccessFieldKey, ValidatedAccessFields};
use language_core::atomic::AtomicOrderingPlan;

use access_admission::FieldAccessDescriptor;
use access_vocabulary::{
    AccessOperation, AccessPlanDiagnostic, AtomicAccessOperation, BorrowPolarity, ObservationModel,
};

fn validate_descriptor_authorization(
    descriptor: &FieldAccessDescriptor,
    current_borrow: BorrowPolarity,
    source_loan: BorrowPolarity,
    operation: AccessOperation,
) -> Result<(), AccessPlanDiagnostic> {
    validate_operation_ordering(operation)?;
    let borrow_permits = match operation.receiver_polarity() {
        BorrowPolarity::Shared => true,
        BorrowPolarity::Exclusive => {
            current_borrow == BorrowPolarity::Exclusive && source_loan == BorrowPolarity::Exclusive
        }
    };
    let perms = descriptor.permissions();
    let permission_admits = match operation {
        AccessOperation::Read => perms.read,
        AccessOperation::Take => perms.take,
        AccessOperation::Write => perms.write,
        // Swap and compound mutation require Stable observation because external/device
        // storage cannot synthesize generic read-modify-write sequences.
        AccessOperation::Swap => descriptor.observation() == ObservationModel::Stable && perms.swap,
        AccessOperation::CompoundMutation => {
            descriptor.observation() == ObservationModel::Stable && perms.read && perms.write
        }
        AccessOperation::Atomic(atomic_op) => {
            use AtomicAccessOperation as A;
            match atomic_op {
                A::Load(_) => perms.atomic.load,
                A::Store(_) => perms.atomic.store,
                A::FetchAdd(_) => perms.atomic.fetch_add,
                A::FetchSub(_) => perms.atomic.fetch_sub,
                A::FetchXor(_) => perms.atomic.fetch_xor,
                A::FetchOr(_) => perms.atomic.fetch_or,
                A::FetchAnd(_) => perms.atomic.fetch_and,
                A::Swap(_) => perms.atomic.swap,
                A::CompareExchange { .. } => perms.atomic.compare_exchange,
                A::CompareExchangeOnce { .. } => perms.atomic.compare_exchange_once,
                A::TryExchangeOnce { .. } => perms.atomic.try_exchange_once,
            }
        }
    };
    if borrow_permits && permission_admits {
        Ok(())
    } else {
        Err(AccessPlanDiagnostic(format!(
            "field `{}` does not permit {operation:?} through a {current_borrow:?} current borrow over a {source_loan:?} source loan",
            descriptor.field(),
        ).into()))
    }
}

pub(crate) fn authorize_descriptor(
    descriptor: FieldAccessDescriptor,
    current_borrow: BorrowPolarity,
    source_loan: BorrowPolarity,
    operation: AccessOperation,
) -> Result<AuthorizedFieldAccess, AccessPlanDiagnostic> {
    validate_descriptor_authorization(&descriptor, current_borrow, source_loan, operation)?;
    Ok(AuthorizedFieldAccess {
        descriptor,
        current_borrow,
        source_loan,
        operation,
    })
}

pub(crate) fn validate_operation_ordering(
    operation: AccessOperation,
) -> Result<(), AccessPlanDiagnostic> {
    let AccessOperation::Atomic(operation) = operation else {
        return Ok(());
    };
    let ordering = operation.ordering_plan();
    let legal = match ordering {
        AtomicOrderingPlan::Load(ordering) => ordering.valid_for_load(),
        AtomicOrderingPlan::Store(ordering) => ordering.valid_for_store(),
        AtomicOrderingPlan::ReadModifyWrite(_) | AtomicOrderingPlan::Swap(_) => true,
        AtomicOrderingPlan::CompareExchange { success, failure }
        | AtomicOrderingPlan::CompareExchangeOnce { success, failure } => {
            failure.valid_compare_exchange_failure(success)
        }
    };
    if legal {
        Ok(())
    } else {
        Err(AccessPlanDiagnostic(
            format!("atomic access carries an invalid ordering plan: {ordering:?}").into(),
        ))
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthorizedFieldAccess {
    descriptor: FieldAccessDescriptor, // Admitted field or projected-region transfer descriptor.
    current_borrow: BorrowPolarity,    // Borrow polarity of the immediate receiver.
    source_loan: BorrowPolarity,       // Borrow polarity of the underlying source loan.
    operation: AccessOperation,        // Specific operation authorized by this check.
}

impl AuthorizedFieldAccess {
    pub const fn descriptor(&self) -> &FieldAccessDescriptor {
        &self.descriptor
    }

    pub const fn current_borrow(&self) -> BorrowPolarity {
        self.current_borrow
    }

    pub const fn source_loan(&self) -> BorrowPolarity {
        self.source_loan
    }

    pub const fn operation(&self) -> AccessOperation {
        self.operation
    }
}

pub trait AccessAuthorization {
    fn authorize(
        &self,
        key: AccessFieldKey,
        current_borrow: BorrowPolarity,
        source_loan: BorrowPolarity,
        operation: AccessOperation,
    ) -> Result<AuthorizedFieldAccess, AccessPlanDiagnostic>;
    fn authorize_region_projection(
        &self,
        key: AccessFieldKey,
        byte_offset: u64,
        transfer_width_bits: u16,
        current_borrow: BorrowPolarity,
        source_loan: BorrowPolarity,
        operation: AccessOperation,
    ) -> Result<AuthorizedFieldAccess, AccessPlanDiagnostic>;
}

impl AccessAuthorization for ValidatedAccessFields {
    fn authorize(
        &self,
        key: AccessFieldKey,
        current_borrow: BorrowPolarity,
        source_loan: BorrowPolarity,
        operation: AccessOperation,
    ) -> Result<AuthorizedFieldAccess, AccessPlanDiagnostic> {
        let entry = self.field(key).ok_or_else(|| {
            AccessPlanDiagnostic("field key does not belong to the validated access plan".into())
        })?;
        let descriptor = self.field_descriptor(key).ok_or_else(|| {
            AccessPlanDiagnostic(
                if self.field_region(key).is_some() {
                    format!(
                        "field `{}` requires a checked structural projection before primitive access",
                        entry.field()
                    )
                } else {
                    format!("field `{}` is inaccessible", entry.field())
                }
                .into(),
            )
        })?;
        validate_descriptor_authorization(descriptor, current_borrow, source_loan, operation)?;
        Ok(AuthorizedFieldAccess {
            descriptor: descriptor.clone(),
            current_borrow,
            source_loan,
            operation,
        })
    }

    fn authorize_region_projection(
        &self,
        key: AccessFieldKey,
        byte_offset: u64,
        transfer_width_bits: u16,
        current_borrow: BorrowPolarity,
        source_loan: BorrowPolarity,
        operation: AccessOperation,
    ) -> Result<AuthorizedFieldAccess, AccessPlanDiagnostic> {
        let descriptor = self.validate_region_projection(key, byte_offset, transfer_width_bits)?;
        authorize_descriptor(descriptor, current_borrow, source_loan, operation)
    }
}
