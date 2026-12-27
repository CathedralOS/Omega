//! Typed graph workspace shared by lowering, legalization and selection.
//! The vector length is the bump offset. Only copyable rows can be reset.

pub(crate) const SCRATCH_BYTES: usize = 256 * 1024;

#[derive(Default)]
pub(crate) struct Slab<T>(Vec<T>);

impl<T: Copy + Default> Slab<T> {
    pub(crate) fn reset(&mut self) {
        self.0.clear();
    }

    pub(crate) fn bytes(&self) -> usize {
        self.0.capacity() * size_of::<T>()
    }

    pub(crate) fn push(&mut self, value: T) {
        self.0.push(value);
    }

    pub(crate) fn pop(&mut self) -> Option<T> {
        self.0.pop()
    }

    pub(crate) fn resize(&mut self, count: usize, value: T) {
        self.0.resize(count, value);
    }

    pub(crate) fn zeroed(&mut self, count: usize) -> &mut [T] {
        self.reset();
        self.resize(count, T::default());
        &mut self.0
    }
}

impl<T> std::ops::Deref for Slab<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.0
    }
}

impl<T> std::ops::DerefMut for Slab<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.0
    }
}

#[cfg(test)]
mod tests {
    use super::Slab;
    #[test]
    fn reset_reuses_storage_and_erases_stale_dense_entries() {
        let mut slab = Slab::<usize>::default();
        for index in 0..1000 {
            slab.push(index);
        }
        let storage = slab.as_ptr();
        slab.reset();
        assert!(slab.is_empty());
        slab.push(71);
        assert_eq!(&*slab, &[71]);
        assert_eq!(slab.zeroed(999), &[0; 999]);
        assert_eq!(slab.as_ptr(), storage);
    }
}
