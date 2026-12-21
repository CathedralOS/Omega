// Operations requested by each observation family.
use crate::{AtomicPermissions, ExternalRead};

/// Operations a policy requests on a field. The storage owner separately
/// checks whether the backing can provide them at that field's geometry.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ObservationDemand {
    Stable {
        read: bool,
        take: bool,
        write: bool,
        swap: bool,
    },
    External {
        read: ExternalRead,
        write: bool,
    },
    Atomic(AtomicPermissions),
}

impl ObservationDemand {
    pub const fn any(self) -> bool {
        match self {
            Self::Stable {
                read,
                take,
                write,
                swap,
            } => read || take || write || swap,
            Self::External { read, write } => !matches!(read, ExternalRead::None) || write,
            Self::Atomic(ops) => ops.any(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::AccessExposure;
    use record_storage::{Record, RecordLimits, RecordReader, RecordWriter};

    #[test]
    fn field_demands_store_only_the_selected_family() {
        let external = |read| ObservationDemand::External { read, write: false };
        let stable_swap = ObservationDemand::Stable {
            read: false,
            take: false,
            write: false,
            swap: true,
        };
        let atomic = ObservationDemand::Atomic(AtomicPermissions {
            swap: true,
            ..Default::default()
        });
        let demands = [
            stable_swap,
            external(ExternalRead::None),
            external(ExternalRead::Read),
            external(ExternalRead::Take),
            atomic,
        ];
        assert!(demands.windows(2).all(|pair| pair[0] < pair[1]));
        for demand in demands {
            let original = Some((demand, AccessExposure::Exported));
            let mut writer = RecordWriter::new(RecordLimits::default());
            original.write(&mut writer).unwrap();
            let bytes = writer.finish();
            let mut reader = RecordReader::<()>::new(&bytes, RecordLimits::default()).unwrap();
            let restored =
                Option::<(ObservationDemand, AccessExposure)>::read(&mut reader).unwrap();
            reader.finish().unwrap();
            assert_eq!(restored, original);
        }
    }

    #[test]
    fn access_operations_remain_independent() {
        let granted = AtomicPermissions {
            load: true,
            swap: true,
            try_exchange_once: true,
            ..Default::default()
        };
        assert!(granted.any());
        assert!(!AtomicPermissions::default().any());
        assert!(granted.contains(AtomicPermissions {
            load: true,
            try_exchange_once: true,
            ..Default::default()
        }));
        assert!(!granted.contains(AtomicPermissions {
            load: true,
            store: true,
            ..Default::default()
        }));
        let field = crate::FieldAccess::Stable {
            transfer_width_bits: 64,
            operations: crate::StablePermissions {
                read: true,
                take: false,
                write: true,
                swap: true,
            },
            exposure: AccessExposure::Exported,
        };
        assert_eq!(field.operation_names(), vec!["read", "write", "swap"]);
    }
}
