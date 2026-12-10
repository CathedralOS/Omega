use crate::AccessPlanDiagnostic;
use crate::normalized_identity;
use record_storage::{Record, RecordError, RecordReader, RecordWriter};
use std::cmp::Ordering;

normalized_identity!(
    BoundaryServiceReachId,
    "boundary-service reach identity cannot be zero"
);

/// Flat sorted deduplicated set of boundary service reach identities.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoundaryReach {
    services: Vec<BoundaryServiceReachId>,
}

impl BoundaryReach {
    pub fn from_services(services: impl IntoIterator<Item = BoundaryServiceReachId>) -> Self {
        let mut sorted: Vec<BoundaryServiceReachId> = services.into_iter().collect();
        sorted.sort_unstable();
        sorted.dedup();
        Self { services: sorted }
    }

    pub fn services(&self) -> impl ExactSizeIterator<Item = BoundaryServiceReachId> + '_ {
        self.services.iter().copied()
    }

    #[inline]
    pub fn contains(&self, service: BoundaryServiceReachId) -> bool {
        self.services.binary_search(&service).is_ok()
    }

    pub fn contains_all(&self, required: &Self) -> bool {
        if required.services.len() > self.services.len() {
            return false;
        }
        let mut avail_idx = 0usize;
        for &req in &required.services {
            while avail_idx < self.services.len() && self.services[avail_idx] < req {
                avail_idx += 1;
            }
            if avail_idx == self.services.len() || self.services[avail_idx] != req {
                return false;
            }
            avail_idx += 1;
        }
        true
    }

    pub fn intersection(&self, other: &Self) -> Self {
        let mut out = Vec::with_capacity(self.services.len().min(other.services.len()));
        let (mut left_idx, mut right_idx) = (0usize, 0usize);
        while left_idx < self.services.len() && right_idx < other.services.len() {
            match self.services[left_idx].cmp(&other.services[right_idx]) {
                Ordering::Less => left_idx += 1,
                Ordering::Greater => right_idx += 1,
                Ordering::Equal => {
                    out.push(self.services[left_idx]);
                    left_idx += 1;
                    right_idx += 1;
                }
            }
        }
        Self { services: out }
    }
}

impl Record for BoundaryReach {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| {
            output.sequence(self.services.len())?;
            for service in &self.services {
                service.write(output)?;
            }
            Ok(())
        })
    }

    fn read<Context>(input: &mut RecordReader<'_, Context>) -> Result<Self, RecordError> {
        input.record(|input| {
            let length = input.sequence::<BoundaryServiceReachId>()?;
            let mut services = Vec::with_capacity(length);
            let mut already_sorted = true;
            let mut previous: Option<BoundaryServiceReachId> = None;
            for _ in 0..length {
                let value = BoundaryServiceReachId::read(input)?;
                if let Some(prev) = previous {
                    match value.cmp(&prev) {
                        Ordering::Equal => return Err(input.error("duplicate set entry")),
                        Ordering::Less => already_sorted = false,
                        Ordering::Greater => {}
                    }
                }
                previous = Some(value);
                services.push(value);
            }
            if !already_sorted {
                services.sort_unstable();
                if services.windows(2).any(|pair| pair[0] == pair[1]) {
                    return Err(input.error("duplicate set entry"));
                }
            }
            Ok(Self { services })
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use record_storage::RecordLimits;
    use std::collections::BTreeSet;

    fn id(raw: u64) -> BoundaryServiceReachId {
        BoundaryServiceReachId::from_normalized_identity(raw).unwrap()
    }

    #[test]
    fn sorted_vec_boundary_reach_preserves_set_ops_and_btree_wire_format() {
        let a = BoundaryReach::from_services([id(30), id(10), id(20), id(10)]);
        let b = BoundaryReach::from_services([id(20), id(40)]);
        assert_eq!(
            a.services().collect::<Vec<_>>(),
            vec![id(10), id(20), id(30)]
        );
        assert!(a.contains(id(20)));
        assert!(!a.contains(id(15)));
        assert!(!a.contains_all(&b));
        let inter = a.intersection(&b);
        assert_eq!(inter.services().collect::<Vec<_>>(), vec![id(20)]);
        assert!(a.contains_all(&inter));

        // Verify byte-for-byte wire compatibility with a derived BTreeSet struct.
        let mut legacy = RecordWriter::new(RecordLimits::default());
        let legacy_set: BTreeSet<BoundaryServiceReachId> =
            [id(10), id(20), id(30)].into_iter().collect();
        legacy.record(|output| legacy_set.write(output)).unwrap();
        let expected_bytes = legacy.finish();

        let mut writer = RecordWriter::new(RecordLimits::default());
        a.write(&mut writer).unwrap();
        let actual_bytes = writer.finish();
        assert_eq!(actual_bytes, expected_bytes);

        let mut reader = RecordReader::<()>::new(&actual_bytes, RecordLimits::default()).unwrap();
        let restored = BoundaryReach::read(&mut reader).unwrap();
        reader.finish().unwrap();
        assert_eq!(restored, a);

        // Reject duplicate entries on decode even when non-adjacent.
        let mut dup = RecordWriter::new(RecordLimits::default());
        dup.record(|output| {
            output.sequence(3)?;
            id(10).write(output)?;
            id(20).write(output)?;
            id(10).write(output)
        })
        .unwrap();
        let dup_bytes = dup.finish();
        let mut dup_reader = RecordReader::<()>::new(&dup_bytes, RecordLimits::default()).unwrap();
        assert!(BoundaryReach::read(&mut dup_reader).is_err());
    }
}
