// Canonical sorted, deduplicated set of `BoundaryServiceReachId`s with dense-ID lookup and set operations.

use crate::AccessPlanDiagnostic;
use crate::normalized_identity;

normalized_identity!(
    BoundaryServiceReachId,
    "boundary-service reach identity cannot be zero"
);

#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoundaryReach {
    services: Vec<BoundaryServiceReachId>, // Strictly ascending, deduplicated.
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
        let mut services: Vec<BoundaryServiceReachId> = Vec::with_capacity(length);
        // Fast path: most wire payloads arrive already sorted; only sort if we see an inversion,
        // and reject duplicates on both the sorted and unsorted paths.
        let mut needs_sort = false;
        for _ in 0..length {
            let service = BoundaryServiceReachId::read(input)?;
            if let Some(&last) = services.last() {
                match last.cmp(&service) {
                    std::cmp::Ordering::Less => {}
                    std::cmp::Ordering::Equal => return Err(input.error("duplicate set entry")),
                    std::cmp::Ordering::Greater => needs_sort = true,
                }
            }
            services.push(service);
        }
        if needs_sort {
            services.sort_unstable();
            if services.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err(input.error("duplicate set entry"));
            }
        }
        Ok(Self { services })
    }
}

impl BoundaryReach {
    pub fn from_services(services: impl IntoIterator<Item = BoundaryServiceReachId>) -> Self {
        let mut services: Vec<_> = services.into_iter().collect();
        if services.windows(2).any(|pair| pair[0] >= pair[1]) {
            services.sort_unstable();
            services.dedup();
        }
        Self { services }
    }

    pub fn services(&self) -> impl ExactSizeIterator<Item = BoundaryServiceReachId> + '_ {
        self.services.iter().copied()
    }

    pub fn contains(&self, service: BoundaryServiceReachId) -> bool {
        let Some(&first) = self.services.first() else {
            return false;
        };
        // Fast path: when service IDs are dense 1..=N, check the 1-based slot in O(1) before
        // falling back to endpoint checks and binary search over the interior.
        if let Some(slot) = service
            .normalized_identity()
            .checked_sub(1)
            .and_then(|slot| usize::try_from(slot).ok())
            && self.services.get(slot) == Some(&service)
        {
            return true;
        }
        if service <= first {
            return service == first;
        }
        let last_index = self.services.len() - 1;
        let last = self.services[last_index];
        if service >= last {
            return service == last;
        }
        if last_index <= 1 {
            return false;
        }
        self.services[1..last_index].binary_search(&service).is_ok()
    }

    // Linear two-pointer subset check over the sorted slices, with early exits on cardinality,
    // endpoint bounds, and remaining-element count.
    pub fn contains_all(&self, required: &Self) -> bool {
        let Some(&req_first) = required.services.first() else {
            return true;
        };
        if required.services.len() > self.services.len() {
            return false;
        }
        let req_last = required.services[required.services.len() - 1];
        if req_first < self.services[0] || req_last > self.services[self.services.len() - 1] {
            return false;
        }
        let mut supplied_index = 0;
        for (req_index, &needed) in required.services.iter().enumerate() {
            let remaining_needed = required.services.len() - req_index;
            if self.services.len() - supplied_index < remaining_needed {
                return false;
            }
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
        let (Some(&left_first), Some(&right_first)) =
            (self.services.first(), other.services.first())
        else {
            return Self::default();
        };
        if self.services[self.services.len() - 1] < right_first
            || other.services[other.services.len() - 1] < left_first
        {
            return Self::default();
        }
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
        assert!(left.contains(service(2)));
        assert!(left.contains(service(5)));
        assert!(left.contains(service(9)));
        assert!(!left.contains(service(1)));
        assert!(!left.contains(service(3)));
        assert!(!left.contains(service(10)));
        assert!(!BoundaryReach::default().contains(service(1)));
        let dense = BoundaryReach::from_services([service(1), service(2), service(3)]);
        assert!(
            dense.contains(service(1)) && dense.contains(service(3)) && !dense.contains(service(4))
        );

        let shared = left.intersection(&right);
        assert_eq!(
            shared.services().collect::<Vec<_>>(),
            vec![service(2), service(9)]
        );
        let disjoint = BoundaryReach::from_services([service(20), service(30)]);
        assert_eq!(left.intersection(&disjoint), BoundaryReach::default());
        assert!(left.contains_all(&BoundaryReach::default()));
        assert!(left.contains_all(&shared));
        assert!(right.contains_all(&shared));
        assert!(!shared.contains_all(&left));
        assert!(!left.contains_all(&disjoint));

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

        // Unsorted wire payload sorts canonically and still rejects duplicates.
        let mut unsorted_writer = RecordWriter::new(RecordLimits::default());
        vec![service(9), service(2), service(5)]
            .write(&mut unsorted_writer)
            .unwrap();
        let unsorted_bytes = unsorted_writer.finish();
        let mut unsorted_reader =
            RecordReader::<()>::new(&unsorted_bytes, RecordLimits::default()).unwrap();
        assert_eq!(BoundaryReach::read(&mut unsorted_reader).unwrap(), left);

        let mut unsorted_dup_writer = RecordWriter::new(RecordLimits::default());
        vec![service(9), service(2), service(9)]
            .write(&mut unsorted_dup_writer)
            .unwrap();
        let unsorted_dup_bytes = unsorted_dup_writer.finish();
        let mut unsorted_dup_reader =
            RecordReader::<()>::new(&unsorted_dup_bytes, RecordLimits::default()).unwrap();
        assert!(BoundaryReach::read(&mut unsorted_dup_reader).is_err());
    }
}
