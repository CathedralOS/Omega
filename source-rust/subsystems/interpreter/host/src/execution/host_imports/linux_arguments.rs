// We track independent per-open byte cursors for modeled Linux
// `/proc/self/cmdline` descriptors under a leaf mutex.

use std::ops::Range;
use std::sync::{Mutex, MutexGuard};
use terminal_interpreter::TerminalEffectRejection;

const FIRST_LINUX_CMDLINE_FD: i32 = 1000;
const MAXIMUM_LINUX_CMDLINE_OPEN_FILES: usize = 1024;
const CLOSED_CURSOR: u64 = u64::MAX;

#[derive(Default)]
pub(super) struct LinuxArgumentFiles {
    // Byte offset per slot; `CLOSED_CURSOR` marks closed/free slots. Only
    // cursor metadata lives under this leaf lock — no caller receives a guard
    // or supplies code to run while it is held.
    offsets: Mutex<Vec<u64>>,
}

impl LinuxArgumentFiles {
    fn offsets(&self) -> Result<MutexGuard<'_, Vec<u64>>, TerminalEffectRejection> {
        self.offsets.lock().map_err(|poisoned| {
            drop(poisoned);
            TerminalEffectRejection::new("command-line cursor poisoned")
        })
    }

    pub(super) fn open(&self) -> Result<i32, TerminalEffectRejection> {
        let mut spare = Vec::new();
        loop {
            let mut offsets = self.offsets()?;
            let slot = offsets
                .iter()
                .position(|&offset| offset == CLOSED_CURSOR)
                .unwrap_or(offsets.len());
            if slot >= MAXIMUM_LINUX_CMDLINE_OPEN_FILES {
                return Ok(-24); // -EMFILE: modeled command-line descriptor table is full.
            }
            let Some(descriptor) = i32::try_from(slot)
                .ok()
                .and_then(|index| FIRST_LINUX_CMDLINE_FD.checked_add(index))
            else {
                return Ok(-24); // -EMFILE: descriptor table exhausted the i32 fd range.
            };
            if slot < offsets.len() {
                offsets[slot] = 0;
                return Ok(descriptor);
            }
            if offsets.len() == offsets.capacity() {
                if spare.capacity() <= offsets.len() {
                    // Grow outside the lock. Recheck for a close or a competing
                    // grow before using the replacement. Each retry requires
                    // a strictly larger full table, bounded by MAXIMUM_LINUX_CMDLINE_OPEN_FILES.
                    let capacity = (offsets.len() + 1)
                        .next_power_of_two()
                        .clamp(4, MAXIMUM_LINUX_CMDLINE_OPEN_FILES);
                    drop(offsets);
                    spare = Vec::with_capacity(capacity);
                    continue;
                }
                spare.extend_from_slice(&offsets);
                std::mem::swap(&mut *offsets, &mut spare);
            }
            offsets.push(0);
            drop(offsets);
            // Any displaced allocation in spare is freed after unlocking.
            return Ok(descriptor);
        }
    }

    fn index(descriptor: i128) -> Option<usize> {
        let slot = descriptor.checked_sub(i128::from(FIRST_LINUX_CMDLINE_FD))?;
        usize::try_from(slot).ok()
    }

    // Reserve disjoint slices of the immutable payload. A concurrent close
    // or descriptor reuse cannot change a range already handed to a reader.
    pub(super) fn reserve_read(
        &self,
        descriptor: i128,
        payload_len: usize,
        requested: usize,
    ) -> Result<Option<Range<usize>>, TerminalEffectRejection> {
        let mut offsets = self.offsets()?;
        let Some(position) = Self::index(descriptor)
            .and_then(|slot| offsets.get_mut(slot))
            .filter(|offset| **offset != CLOSED_CURSOR)
        else {
            return Ok(None);
        };
        let current = usize::try_from(*position).unwrap_or(usize::MAX);
        let start = current.min(payload_len);
        let count = requested.min(payload_len - start);
        let end = start + count;
        *position = end as u64;
        Ok(Some(start..end))
    }

    pub(super) fn close(&self, descriptor: i128) -> Result<i32, TerminalEffectRejection> {
        let mut offsets = self.offsets()?;
        let was_open = Self::index(descriptor)
            .and_then(|slot| offsets.get_mut(slot))
            .is_some_and(|offset| std::mem::replace(offset, CLOSED_CURSOR) != CLOSED_CURSOR);
        Ok(if was_open { 0 } else { -9 }) // -EBADF when closing an unknown or already-closed fd.
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn modeled_proc_cmdline_opens_keep_separate_offsets() {
        let files = LinuxArgumentFiles::default();
        let first = i128::from(files.open().unwrap());
        assert_eq!(files.reserve_read(first, 20, 17).unwrap(), Some(0..17));
        let second = i128::from(files.open().unwrap());
        assert_ne!(first, second);
        assert_eq!(files.reserve_read(second, 20, 1).unwrap(), Some(0..1));
        assert_eq!(files.reserve_read(first, 20, 17).unwrap(), Some(17..20));
        assert_eq!(files.reserve_read(first, 20, 1).unwrap(), Some(20..20));
        assert_eq!(files.close(first).unwrap(), 0);
        assert_eq!(files.close(first).unwrap(), -9);
        assert_eq!(files.reserve_read(first, 20, 1).unwrap(), None);
        assert_eq!(i128::from(files.open().unwrap()), first);
        assert_eq!(files.reserve_read(first, 20, 0).unwrap(), Some(0..0));
        assert_eq!(files.reserve_read(second, 20, 1).unwrap(), Some(1..2));
    }

    #[test]
    fn simultaneous_reads_reserve_each_byte_once() {
        let files = LinuxArgumentFiles::default();
        let descriptor = i128::from(files.open().unwrap());
        let start = std::sync::Barrier::new(8);
        let mut ranges = std::thread::scope(|scope| {
            let readers: Vec<_> = (0..8)
                .map(|_| {
                    scope.spawn(|| {
                        start.wait();
                        files.reserve_read(descriptor, 32, 4).unwrap().unwrap()
                    })
                })
                .collect();
            readers
                .into_iter()
                .map(|reader| reader.join().unwrap())
                .collect::<Vec<_>>()
        });
        ranges.sort_by_key(|range| range.start);
        assert_eq!(
            ranges.into_iter().flatten().collect::<Vec<_>>(),
            (0..32).collect::<Vec<_>>()
        );
    }

    #[test]
    fn concurrent_opens_preserve_live_cursors_and_reuse_the_lowest_slot() {
        let files = LinuxArgumentFiles::default();
        let first = i128::from(files.open().unwrap());
        assert_eq!(files.reserve_read(first, 100, 3).unwrap(), Some(0..3));
        let start = std::sync::Barrier::new(8);
        let mut descriptors = std::thread::scope(|scope| {
            let callers: Vec<_> = (0..8)
                .map(|_| {
                    scope.spawn(|| {
                        start.wait();
                        files.open().unwrap()
                    })
                })
                .collect();
            callers
                .into_iter()
                .map(|caller| caller.join().unwrap())
                .collect::<Vec<_>>()
        });
        descriptors.sort_unstable();
        assert_eq!(descriptors, (1001..1009).collect::<Vec<_>>());
        assert_eq!(files.reserve_read(first, 100, 3).unwrap(), Some(3..6));
        assert_eq!(files.close(1002).unwrap(), 0);
        assert_eq!(files.close(1005).unwrap(), 0);
        assert_eq!(files.open().unwrap(), 1002);
    }

    #[test]
    fn poisoned_cursors_still_refuse_access() {
        let files = LinuxArgumentFiles::default();
        let failed = std::panic::catch_unwind(|| {
            let _owner = files.offsets().unwrap();
            panic!("interrupted cursor operation");
        });
        assert!(failed.is_err());
        assert!(files.open().is_err());
        assert!(files.reserve_read(1000, 1, 1).is_err());
        assert!(files.close(1000).is_err());
    }

    #[test]
    fn open_refuses_with_emfile_at_table_limit_and_recovers_after_close() {
        let files = LinuxArgumentFiles::default();
        let mut opened = Vec::with_capacity(MAXIMUM_LINUX_CMDLINE_OPEN_FILES);
        for _ in 0..MAXIMUM_LINUX_CMDLINE_OPEN_FILES {
            let descriptor = files.open().unwrap();
            assert!(descriptor >= FIRST_LINUX_CMDLINE_FD);
            opened.push(descriptor);
        }
        assert_eq!(files.open().unwrap(), -24);
        assert_eq!(files.close(i128::from(opened[0])).unwrap(), 0);
        assert_eq!(files.open().unwrap(), opened[0]);
        assert_eq!(files.open().unwrap(), -24);
    }
}
