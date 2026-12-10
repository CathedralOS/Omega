use crate::AccessPlanDiagnostic;
use crate::normalized_identity;

normalized_identity!(
    BoundaryServiceReachId,
    "boundary-service reach identity cannot be zero"
);

#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoundaryReach {
    services: Vec<BoundaryServiceReachId>,
}

impl record_storage::Record for BoundaryReach {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.sequence(self.services.len())?;
        for service in &self.services {
            service.write(output)?;
        }
        Ok(())
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let length = input.sequence::<BoundaryServiceReachId>()?;
        let mut services = Vec::with_capacity(length);
        for _ in 0..length {
            let service = BoundaryServiceReachId::read(input)?;
            match services.binary_search(&service) {
                Ok(_) => return Err(input.error("duplicate set entry")),
                Err(slot) => services.insert(slot, service),
            }
        }
        Ok(Self { services })
    }
}

impl BoundaryReach {
    pub fn from_services(services: impl IntoIterator<Item = BoundaryServiceReachId>) -> Self {
        let mut services: Vec<_> = services.into_iter().collect();
        services.sort_unstable();
        services.dedup();
        Self { services }
    }

    pub fn services(&self) -> impl ExactSizeIterator<Item = BoundaryServiceReachId> + '_ {
        self.services.iter().copied()
    }

    pub fn contains(&self, service: BoundaryServiceReachId) -> bool {
        self.services.binary_search(&service).is_ok()
    }

    pub fn contains_all(&self, required: &Self) -> bool {
        let mut supplied_index = 0;
        for &needed in &required.services {
            while supplied_index < self.services.len() && self.services[supplied_index] < needed {
                supplied_index += 1;
            }
            if supplied_index == self.services.len() || self.services[supplied_index] != needed {
                return false;
            }
            supplied_index += 1;
        }
        true
    }

    pub fn intersection(&self, other: &Self) -> Self {
        let mut services = Vec::with_capacity(self.services.len().min(other.services.len()));
        let mut left = 0;
        let mut right = 0;
        while left < self.services.len() && right < other.services.len() {
            match self.services[left].cmp(&other.services[right]) {
                std::cmp::Ordering::Less => left += 1,
                std::cmp::Ordering::Greater => right += 1,
                std::cmp::Ordering::Equal => {
                    services.push(self.services[left]);
                    left += 1;
                    right += 1;
                }
            }
        }
        Self { services }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use record_storage::{Record, RecordLimits, RecordReader, RecordWriter};

    fn service(id: u64) -> BoundaryServiceReachId {
        BoundaryServiceReachId::from_normalized_identity(id).unwrap()
    }

    #[test]
    fn sorted_set_operations_and_record_roundtrip_preserve_canonical_semantics() {
        let left = BoundaryReach::from_services([service(5), service(2), service(5), service(9)]);
        let right = BoundaryReach::from_services([service(9), service(3), service(2)]);

        assert_eq!(
            left.services().collect::<Vec<_>>(),
            vec![service(2), service(5), service(9)]
        );
        assert!(left.contains(service(5)));
        assert!(!left.contains(service(3)));

        let shared = left.intersection(&right);
        assert_eq!(
            shared.services().collect::<Vec<_>>(),
            vec![service(2), service(9)]
        );
        assert!(left.contains_all(&shared));
        assert!(right.contains_all(&shared));
        assert!(!shared.contains_all(&left));

        let mut writer = RecordWriter::new(RecordLimits::default());
        left.write(&mut writer).unwrap();
        let bytes = writer.finish();
        let mut reader = RecordReader::<()>::new(&bytes, RecordLimits::default()).unwrap();
        let restored = BoundaryReach::read(&mut reader).unwrap();
        reader.finish().unwrap();
        assert_eq!(restored, left);

        let mut dup_writer = RecordWriter::new(RecordLimits::default());
        vec![service(2), service(2)].write(&mut dup_writer).unwrap();
        let dup_bytes = dup_writer.finish();
        let mut dup_reader = RecordReader::<()>::new(&dup_bytes, RecordLimits::default()).unwrap();
        assert!(BoundaryReach::read(&mut dup_reader).is_err());
    }
}
