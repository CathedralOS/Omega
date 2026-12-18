// Persistent binary-tree call path recording original Psi calls below an effective call-site owner.
//
// Both sides of an inline can already hold expansions, so we share the two
// existing subtrees and allocate one `Expansion` node per surviving call.
// Paths compare in execution (in-order) sequence regardless of tree shape.
use semantic_vocabulary::{MachineId, OperationId};
use std::sync::Arc;

#[derive(Clone, Default)]
pub struct InlineCallPath(Option<Arc<Expansion>>);

struct Expansion {
    prefix: InlineCallPath,
    machine: MachineId,
    operation: OperationId,
    len: u32, // Saturates at `u32::MAX`; `iter()` treats `u32::MAX` as an unknown upper bound.
    suffix: InlineCallPath,
}

struct InlineCallPathIter<'a> {
    next: Option<&'a Expansion>,
    pending: Vec<&'a Expansion>,
    remaining: Option<usize>,
}

impl<'a> Iterator for InlineCallPathIter<'a> {
    type Item = (MachineId, OperationId);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let node = match self.next {
            Some(mut current) => {
                while let Some(prefix) = current.prefix.0.as_deref() {
                    self.pending.push(current);
                    current = prefix;
                }
                current
            }
            None => self.pending.pop()?,
        };
        self.next = node.suffix.0.as_deref();
        if let Some(remaining) = &mut self.remaining {
            *remaining = remaining.saturating_sub(1);
        }
        Some((node.machine, node.operation))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        match self.remaining {
            Some(remaining) => (remaining, Some(remaining)),
            None => (0, None),
        }
    }
}

impl InlineCallPath {
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.0.as_deref().map_or(0, |node| node.len as usize)
    }

    /// The consumed caller's path, then the local call in the callee,
    /// then any earlier expansions of that local call.
    pub fn through(&self, machine: MachineId, operation: OperationId, nested: &Self) -> Self {
        let len = 1u32
            .saturating_add(self.0.as_deref().map_or(0, |node| node.len))
            .saturating_add(nested.0.as_deref().map_or(0, |node| node.len));
        Self(Some(Arc::new(Expansion {
            prefix: self.clone(),
            machine,
            operation,
            len,
            suffix: nested.clone(),
        })))
    }

    pub fn iter(&self) -> impl Iterator<Item = (MachineId, OperationId)> + '_ {
        let root = self.0.as_deref();
        let remaining = match root {
            None => Some(0),
            Some(node) if node.len < u32::MAX => Some(node.len as usize),
            Some(_) => None,
        };
        InlineCallPathIter {
            next: root,
            pending: Vec::new(),
            remaining,
        }
    }
}

impl PartialEq for InlineCallPath {
    fn eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (None, None) => true,
            (Some(left), Some(right)) => {
                Arc::ptr_eq(left, right) || (left.len == right.len && self.iter().eq(other.iter()))
            }
            _ => false,
        }
    }
}

impl Eq for InlineCallPath {}

impl std::fmt::Debug for InlineCallPath {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_list().entries(self.iter()).finish()
    }
}

impl Drop for InlineCallPath {
    fn drop(&mut self) {
        // A long chain of tail calls can collapse to one selected call.
        // Release the final references without recursing on the host stack.
        let mut next = self.0.take();
        let mut pending = Vec::new();
        while let Some(shared) = next {
            if let Some(mut node) = Arc::into_inner(shared) {
                next = node.suffix.0.take();
                if let Some(prefix) = node.prefix.0.take() {
                    pending.push(prefix);
                }
            } else {
                next = None;
            }
            next = next.or_else(|| pending.pop());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equality_follows_call_order_and_includes_both_namespaces() {
        let first = MachineId::new(2084).unwrap();
        let second = MachineId::new(2801).unwrap();
        let third = MachineId::new(2805).unwrap();
        let outer = OperationId::new(12).unwrap();
        let left = OperationId::new(4).unwrap();
        let right = OperationId::new(18).unwrap();
        let empty = InlineCallPath::default();
        let prefix = empty.through(first, outer, &empty);
        let suffix = empty.through(third, left, &empty);
        let path = prefix.through(second, left, &suffix);
        assert_eq!(
            path.iter().collect::<Vec<_>>(),
            [(first, outer), (second, left), (third, left)]
        );
        assert_eq!(
            path,
            empty.through(first, outer, &empty.through(second, left, &suffix))
        );
        assert_ne!(path, prefix.through(second, right, &suffix));
        assert_ne!(path, prefix.through(third, left, &suffix));
        assert_ne!(path, prefix.through(second, left, &empty));
        assert_ne!(path, empty.through(second, left, &suffix));
    }

    #[test]
    fn deep_calls_share_paths_and_release_without_recursing() {
        let machine = MachineId::new(1).unwrap();
        let operation = OperationId::new(1).unwrap();
        let empty = InlineCallPath::default();
        let mut prefix = empty.clone();
        let mut suffix = empty.clone();
        for _ in 0..16_384 {
            prefix = prefix.through(machine, operation, &empty);
            suffix = empty.through(machine, operation, &suffix);
        }
        assert_eq!(prefix.len(), 16_384);
        assert_eq!(suffix.len(), 16_384);
        let mut right_iter = suffix.iter();
        assert_eq!(right_iter.size_hint(), (16_384, Some(16_384)));
        assert_eq!(right_iter.next(), Some((machine, operation)));
        assert_eq!(right_iter.size_hint(), (16_383, Some(16_383)));
        assert_eq!(prefix.iter().count(), 16_384);
        assert_eq!(prefix, suffix);
        let shorter = empty.through(machine, operation, &empty);
        assert_eq!(shorter.len(), 1);
        assert_ne!(prefix, shorter);
        let shared = prefix.clone();
        drop(prefix);
        assert_eq!(shared, suffix);
        assert_eq!(
            std::mem::size_of::<InlineCallPath>(),
            std::mem::size_of::<usize>()
        );
    }
}
