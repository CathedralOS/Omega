//! Persistent paths through a machine's dominator forest. One link per
//! nonempty block skips empty ancestors and shares prefixes across siblings.
#[derive(Default)]
pub struct DominatorTrail {
    heads: Vec<Option<usize>>,
    links: Vec<(usize, Option<usize>)>,
}

impl DominatorTrail {
    pub fn reset(&mut self, blocks: usize) {
        self.links.clear();
        self.heads.clear();
        self.heads.resize(blocks, None);
    }

    /// Called once per slot in dominator preorder, after its parent.
    pub fn record(&mut self, slot: usize, parent: Option<usize>, has_facts: bool) {
        let previous = parent.and_then(|parent| self.heads[parent]);
        self.heads[slot] = if has_facts {
            let offset = self.links.len();
            self.links.push((slot, previous));
            Some(offset)
        } else {
            previous
        };
    }

    pub fn path(&self, slot: usize) -> impl Iterator<Item = usize> + '_ {
        std::iter::successors(self.heads[slot], |offset| self.links[*offset].1)
            .map(|offset| self.links[offset].0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn siblings_roots_and_reset_do_not_inherit_foreign_facts() {
        let mut trail = DominatorTrail::default();
        trail.reset(5);
        trail.record(0, None, true);
        trail.record(1, Some(0), false);
        trail.record(2, Some(1), true);
        trail.record(3, Some(0), true);
        trail.record(4, None, false);
        assert!(trail.path(2).eq([2, 0]));
        assert!(trail.path(3).eq([3, 0]));
        assert!(trail.path(4).next().is_none());
        trail.reset(1);
        trail.record(0, None, true);
        assert!(trail.path(0).eq([0]));
        assert_eq!(trail.links.len(), 1);
    }
}
