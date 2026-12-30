// Paged copy-on-write function table (`SelectedFunctions`) sharing unmodified 64-function `Arc` pages across rewrites.

use semantic_vocabulary::MachineId;
use std::fmt;
use std::ops::{Index, IndexMut};
use std::sync::{Arc, OnceLock};

use crate::{
    SelectedBlocks, SelectedBoundarySettlement, SelectedFunction, SelectedLocalStorageSlot,
    VirtualRegister,
};

const FUNCTION_PAGE_SIZE: usize = 64;

#[derive(Clone)]
struct FunctionPage {
    entries: Vec<Arc<SelectedFunction>>,
    calls: OnceLock<Vec<SelectedCallSummary>>,
}

impl FunctionPage {
    fn new(entries: Vec<Arc<SelectedFunction>>) -> Arc<Self> {
        Arc::new(Self {
            entries,
            calls: OnceLock::new(),
        })
    }

    fn edit(page: &mut Arc<Self>) -> &mut Vec<Arc<SelectedFunction>> {
        let page = Arc::make_mut(page);
        page.calls.take();
        &mut page.entries
    }

    fn summaries(&self) -> &[SelectedCallSummary] {
        self.calls.get_or_init(|| {
            self.entries
                .iter()
                .map(|function| SelectedCallSummary::of(function))
                .collect()
        })
    }
}

/// Facts shared by allocation and fragment optimization. An indirect call
/// or foreign call disqualifies a leaf even when it has no machine edge.
#[derive(Clone)]
pub struct SelectedCallSummary {
    pub machine: MachineId,
    pub register_count: usize,
    pub has_call: bool,
    /// Direct targets paired with a non-tail flag (including no-normal invokes).
    pub direct: Vec<(MachineId, bool)>,
}

impl SelectedCallSummary {
    fn of(function: &SelectedFunction) -> Self {
        use crate::{SelectedInstructionKind, terminator_instruction};
        let mut direct = Vec::new();
        let mut has_call = false;
        for block in &function.blocks {
            for instruction in block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator)))
            {
                if let Some(target) = instruction.kind.call_target() {
                    has_call = true;
                    if let Some(machine) = target.machine() {
                        direct.push((
                            machine,
                            !matches!(instruction.kind, SelectedInstructionKind::TailCall { .. }),
                        ));
                    }
                } else if matches!(
                    instruction.kind,
                    SelectedInstructionKind::NormalizedForeignCall { .. }
                ) {
                    has_call = true;
                }
            }
        }
        Self {
            machine: function.machine,
            register_count: function.virtual_registers.len(),
            has_call,
            direct,
        }
    }
}

#[derive(Clone, Default)]
pub struct SelectedFunctions {
    pages: Vec<Arc<FunctionPage>>, // All pages except possibly the last hold exactly `FUNCTION_PAGE_SIZE` entries.
    len: usize,
    // Built on the first sparse lookup. Clones can share the index until
    // either roster exposes mutable rows or changes membership.
    machine_positions: OnceLock<Arc<[(MachineId, usize)]>>,
}

impl PartialEq for SelectedFunctions {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len
            && self.pages.iter().zip(&other.pages).all(|(left, right)| {
                Arc::ptr_eq(left, right)
                    || (left.entries.len() == right.entries.len()
                        && left.entries.iter().zip(&right.entries).all(
                            |(left_entry, right_entry)| {
                                Arc::ptr_eq(left_entry, right_entry) || left_entry == right_entry
                            },
                        ))
            })
    }
}

impl Eq for SelectedFunctions {}

impl fmt::Debug for SelectedFunctions {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_list().entries(self.iter()).finish()
    }
}

fn detach(entry: &mut Arc<SelectedFunction>) -> &mut SelectedFunction {
    Arc::make_mut(entry)
}

impl SelectedFunctions {
    fn entry(&self, index: usize) -> Option<&Arc<SelectedFunction>> {
        if index >= self.len {
            return None;
        }
        let page = self.pages.get(index / FUNCTION_PAGE_SIZE)?;
        page.entries.get(index % FUNCTION_PAGE_SIZE)
    }

    fn detach_entry(&mut self, index: usize) -> Option<&mut Arc<SelectedFunction>> {
        if index >= self.len {
            return None;
        }
        self.machine_positions.take();
        FunctionPage::edit(self.pages.get_mut(index / FUNCTION_PAGE_SIZE)?)
            .get_mut(index % FUNCTION_PAGE_SIZE)
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Move a complete roster into a mutating pass. A retained snapshot
    /// may share just some pages, even when the plan itself is unique.
    pub fn take_functions(&mut self) -> Vec<SelectedFunction> {
        let mut functions = Vec::with_capacity(self.len);
        for page in std::mem::take(self).pages {
            match Arc::try_unwrap(page) {
                Ok(page) => functions.extend(page.entries.into_iter().map(Arc::unwrap_or_clone)),
                Err(shared) => {
                    functions.extend(shared.entries.iter().map(|entry| entry.as_ref().clone()))
                }
            }
        }
        functions
    }

    /// Extract uniquely-owned function entries so callers can drop them in
    /// parallel without traversing still-shared pages.
    pub fn take_owned_entries(&mut self) -> Vec<Arc<SelectedFunction>> {
        self.machine_positions.take();
        self.len = 0;
        let pages = std::mem::take(&mut self.pages);
        let mut owned = Vec::new();
        for page in pages {
            if let Ok(page) = Arc::try_unwrap(page) {
                owned.extend(page.entries);
            }
        }
        owned
    }

    pub fn get(&self, index: usize) -> Option<&SelectedFunction> {
        self.entry(index).map(Arc::as_ref)
    }

    /// Visits every function whose `Arc<SelectedFunction>` storage differs from
    /// `baseline` at the same index, skipping shared pages and shared function
    /// entries in O(1) via `Arc::ptr_eq`.
    pub fn try_for_each_changed_since<E>(
        &self,
        baseline: &Self,
        mut visit: impl FnMut(&SelectedFunction) -> Result<(), E>,
    ) -> Result<(), E> {
        for (page_index, page) in self.pages.iter().enumerate() {
            if let Some(base_page) = baseline.pages.get(page_index) {
                if Arc::ptr_eq(page, base_page) {
                    continue;
                }
                for (entry_index, entry) in page.entries.iter().enumerate() {
                    if let Some(base_entry) = base_page.entries.get(entry_index)
                        && Arc::ptr_eq(entry, base_entry)
                    {
                        continue;
                    }
                    visit(entry)?;
                }
            } else {
                for entry in &page.entries {
                    visit(entry)?;
                }
            }
        }
        Ok(())
    }

    pub fn get_mut(&mut self, index: usize) -> Option<&mut SelectedFunction> {
        self.detach_entry(index).map(detach)
    }

    /// Lend a function's frame slots, virtual registers, boundary settlements
    /// and blocks at once, so one rewrite can edit all four together.
    pub fn function_parts_mut<R>(
        &mut self,
        index: usize,
        edit: impl FnOnce(
            &mut Vec<SelectedLocalStorageSlot>,
            &mut Vec<VirtualRegister>,
            &mut Vec<SelectedBoundarySettlement>,
            &mut SelectedBlocks,
        ) -> R,
    ) -> R {
        let function = detach(
            self.detach_entry(index)
                .expect("function index must be in bounds"),
        );
        let contracts = Arc::make_mut(&mut function.contracts);
        edit(
            &mut contracts.local_storage_slots,
            &mut contracts.virtual_registers,
            &mut contracts.boundary_settlements,
            &mut function.blocks,
        )
    }

    /// Freeze call facts for the current page versions. Editing a page
    /// invalidates just that page, including through mutable iterators.
    pub fn prepare_call_summaries(&self) {
        for page in &self.pages {
            page.summaries();
        }
    }

    pub fn call_summaries(&self) -> impl Iterator<Item = &SelectedCallSummary> {
        self.pages.iter().flat_map(|page| page.summaries())
    }

    pub fn iter(&self) -> Iter<'_> {
        Iter {
            pages: &self.pages,
            front: 0,
            back: self.len,
        }
    }

    pub fn iter_mut(&mut self) -> IterMut<'_> {
        self.machine_positions.take();
        let mut pages = self.pages.iter_mut();
        let current_front = pages
            .next()
            .map_or_else(|| [].iter_mut(), |page| FunctionPage::edit(page).iter_mut());
        IterMut {
            pages,
            current_front,
            current_back: [].iter_mut(),
            remaining: self.len,
        }
    }

    pub fn push(&mut self, function: SelectedFunction) {
        self.machine_positions.take();
        let entry = Arc::new(function);
        if let Some(last_page) = self.pages.last_mut()
            && last_page.entries.len() < FUNCTION_PAGE_SIZE
        {
            FunctionPage::edit(last_page).push(entry);
        } else {
            let mut entries = Vec::with_capacity(FUNCTION_PAGE_SIZE);
            entries.push(entry);
            self.pages.push(FunctionPage::new(entries));
        }
        self.len += 1;
    }

    pub fn clear(&mut self) {
        self.machine_positions.take();
        self.pages.clear();
        self.len = 0;
    }

    pub fn function(&self, machine: MachineId) -> Option<&SelectedFunction> {
        self.get(self.function_index(machine)?)
    }

    /// Return the roster position shared by selected and allocated rows.
    /// Removing a single machine can shift every subsequent one-based ID.
    pub fn function_index(&self, machine: MachineId) -> Option<usize> {
        let probe = machine.get().saturating_sub(1) as usize;
        if self.entry(probe).is_some_and(|row| row.machine == machine) {
            return Some(probe);
        }
        if self.len <= FUNCTION_PAGE_SIZE {
            return self.iter().position(|row| row.machine == machine);
        }
        let positions = self.machine_positions.get_or_init(|| {
            let mut positions: Vec<_> = self
                .iter()
                .enumerate()
                .map(|(position, row)| (row.machine, position))
                .collect();
            // Sorting by position within equal IDs preserves the first match
            // of the linear fallback even before uniqueness is verified.
            if !positions.is_sorted() {
                positions.sort_unstable();
            }
            positions.into()
        });
        let start = positions.partition_point(|&(candidate, _)| candidate < machine);
        positions
            .get(start)
            .filter(|&&(candidate, _)| candidate == machine)
            .map(|&(_, position)| position)
    }

    pub fn shares_function_storage(&self, other: &Self, index: usize) -> bool {
        self.entry(index)
            .zip(other.entry(index))
            .is_some_and(|(left, right)| Arc::ptr_eq(left, right))
    }

    pub fn shared_at(&self, index: usize) -> Option<Arc<SelectedFunction>> {
        self.entry(index).map(Arc::clone)
    }

    pub fn from_single_shared(function: Arc<SelectedFunction>) -> Self {
        Self {
            pages: vec![FunctionPage::new(vec![function])],
            len: 1,
            machine_positions: OnceLock::new(),
        }
    }

    pub fn replace_shared(&mut self, index: usize, function: Arc<SelectedFunction>) -> bool {
        if let Some(existing) = self.entry(index)
            && Arc::ptr_eq(existing, &function)
        {
            return true;
        }
        if let Some(slot) = self.detach_entry(index) {
            *slot = function;
            true
        } else {
            false
        }
    }
}

pub struct Iter<'storage> {
    pages: &'storage [Arc<FunctionPage>],
    front: usize,
    back: usize,
}

impl<'storage> Iterator for Iter<'storage> {
    type Item = &'storage SelectedFunction;

    fn next(&mut self) -> Option<Self::Item> {
        if self.front == self.back {
            return None;
        }
        let index = self.front;
        self.front += 1;
        Some(&self.pages[index / FUNCTION_PAGE_SIZE].entries[index % FUNCTION_PAGE_SIZE])
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.back - self.front;
        (len, Some(len))
    }
}

impl<'storage> DoubleEndedIterator for Iter<'storage> {
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.front == self.back {
            return None;
        }
        self.back -= 1;
        let index = self.back;
        Some(&self.pages[index / FUNCTION_PAGE_SIZE].entries[index % FUNCTION_PAGE_SIZE])
    }
}

impl ExactSizeIterator for Iter<'_> {
    fn len(&self) -> usize {
        self.back - self.front
    }
}

pub struct IterMut<'storage> {
    pages: std::slice::IterMut<'storage, Arc<FunctionPage>>,
    current_front: std::slice::IterMut<'storage, Arc<SelectedFunction>>,
    current_back: std::slice::IterMut<'storage, Arc<SelectedFunction>>,
    remaining: usize,
}

impl<'storage> Iterator for IterMut<'storage> {
    type Item = &'storage mut SelectedFunction;

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some(entry) = self.current_front.next() {
                self.remaining -= 1;
                return Some(detach(entry));
            }
            if let Some(page) = self.pages.next() {
                self.current_front = FunctionPage::edit(page).iter_mut();
                continue;
            }
            if let Some(entry) = self.current_back.next() {
                self.remaining -= 1;
                return Some(detach(entry));
            }
            return None;
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl<'storage> DoubleEndedIterator for IterMut<'storage> {
    fn next_back(&mut self) -> Option<Self::Item> {
        loop {
            if let Some(entry) = self.current_back.next_back() {
                self.remaining -= 1;
                return Some(detach(entry));
            }
            if let Some(page) = self.pages.next_back() {
                self.current_back = FunctionPage::edit(page).iter_mut();
                continue;
            }
            if let Some(entry) = self.current_front.next_back() {
                self.remaining -= 1;
                return Some(detach(entry));
            }
            return None;
        }
    }
}

impl ExactSizeIterator for IterMut<'_> {
    fn len(&self) -> usize {
        self.remaining
    }
}

impl From<Vec<SelectedFunction>> for SelectedFunctions {
    fn from(functions: Vec<SelectedFunction>) -> Self {
        Self::from_iter(functions)
    }
}

impl FromIterator<SelectedFunction> for SelectedFunctions {
    fn from_iter<T: IntoIterator<Item = SelectedFunction>>(functions: T) -> Self {
        let iter = functions.into_iter();
        let (lower, _) = iter.size_hint();
        let mut pages = Vec::with_capacity(lower.div_ceil(FUNCTION_PAGE_SIZE));
        let mut current = Vec::with_capacity(FUNCTION_PAGE_SIZE);
        let mut len = 0;
        for function in iter {
            current.push(Arc::new(function));
            len += 1;
            if current.len() == FUNCTION_PAGE_SIZE {
                pages.push(FunctionPage::new(current));
                current = Vec::with_capacity(FUNCTION_PAGE_SIZE);
            }
        }
        if !current.is_empty() {
            pages.push(FunctionPage::new(current));
        }
        Self {
            pages,
            len,
            machine_positions: OnceLock::new(),
        }
    }
}

impl Index<usize> for SelectedFunctions {
    type Output = SelectedFunction;

    fn index(&self, index: usize) -> &Self::Output {
        &self.pages[index / FUNCTION_PAGE_SIZE].entries[index % FUNCTION_PAGE_SIZE]
    }
}

impl IndexMut<usize> for SelectedFunctions {
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        detach(
            self.detach_entry(index)
                .expect("function index must be in bounds"),
        )
    }
}

impl<'storage> IntoIterator for &'storage SelectedFunctions {
    type Item = &'storage SelectedFunction;
    type IntoIter = Iter<'storage>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'storage> IntoIterator for &'storage mut SelectedFunctions {
    type Item = &'storage mut SelectedFunction;
    type IntoIter = IterMut<'storage>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunctionContracts,
        SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
        SelectedInstructionProvenance, SelectedTerminator,
    };
    use semantic_vocabulary::{BlockId, EdgeId};

    fn dummy_function(machine_raw: u64, block_id: u32) -> SelectedFunction {
        let entry_block = SelectedBlockId(block_id);
        let ret = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::ReturnUnit,
            constraint: register_model::RegisterConstraintKey::instruction(1),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(machine_raw).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: Vec::new(),
            }),
            entry_block,
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: entry_block,
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: ret,
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]),
        }
    }

    #[test]
    fn call_summaries_follow_shared_page_edits() {
        let original: SelectedFunctions = (1..=130)
            .map(|machine| dummy_function(machine, 0))
            .collect();
        original.prepare_call_summaries();
        let mut edited = original.clone();
        edited[64].machine = MachineId::new(900).unwrap();
        edited.iter_mut().next_back().unwrap().machine = MachineId::new(901).unwrap();
        edited.push(dummy_function(902, 0));
        for roster in [&original, &edited] {
            assert!(
                roster
                    .iter()
                    .map(|row| row.machine)
                    .eq(roster.call_summaries().map(|row| row.machine))
            );
        }
    }

    #[test]
    fn sparse_machine_lookup_tracks_roster_mutations_across_shared_pages() {
        let machine = |number| MachineId::new(number).unwrap();
        let original: SelectedFunctions = (1..=130)
            .map(|number| dummy_function(number * 10, 0))
            .collect();
        assert_eq!(original.function_index(machine(650)), Some(64));
        assert!(original.function(machine(651)).is_none());

        let mut edited = original.clone();
        edited[64].machine = machine(9999);
        assert!(edited.function(machine(650)).is_none());
        assert_eq!(edited.function_index(machine(9999)), Some(64));
        assert_eq!(original.function_index(machine(650)), Some(64));
        assert!(original.function(machine(9999)).is_none());

        edited.iter_mut().next_back().unwrap().machine = machine(2001);
        assert!(edited.function(machine(1300)).is_none());
        assert_eq!(edited.function_index(machine(2001)), Some(129));
        assert!(edited.replace_shared(129, Arc::new(dummy_function(3001, 1))));
        assert!(edited.function(machine(2001)).is_none());
        assert_eq!(
            edited.function(machine(3001)).unwrap().entry_block,
            SelectedBlockId(1)
        );
        edited.push(dummy_function(u64::MAX, 2));
        assert_eq!(edited.function_index(machine(u64::MAX)), Some(130));
        edited.clear();
        assert!(edited.function_index(machine(u64::MAX)).is_none());
    }

    #[test]
    fn detaching_for_rewrites_preserves_shared_and_exclusive_pages_in_order() {
        let original: SelectedFunctions =
            (1..=130).map(|number| dummy_function(number, 0)).collect();
        let mut edited = original.clone();
        edited[64].machine = MachineId::new(999).unwrap();
        let mut bodies = edited.take_functions();
        assert!(edited.is_empty());
        assert_eq!(bodies.len(), original.len());
        assert_eq!(bodies[64].machine.get(), 999);
        bodies[64].machine = original[64].machine;
        assert_eq!(SelectedFunctions::from(bodies), original);
    }

    #[test]
    fn sparse_lookup_preserves_direct_slot_then_first_match() {
        let mut functions: SelectedFunctions =
            (1..=130).map(|number| dummy_function(number, 0)).collect();
        functions[0] = dummy_function(80, 1);
        functions[1] = dummy_function(900, 2);
        functions[129] = dummy_function(900, 3);
        assert_eq!(
            functions.function_index(MachineId::new(80).unwrap()),
            Some(79)
        );
        assert_eq!(
            functions.function_index(MachineId::new(900).unwrap()),
            Some(1)
        );
    }

    #[test]
    fn noop_replace_shared_keeps_page_shared_and_eq_handles_detached_storage() {
        let mut base = SelectedFunctions::default();
        base.push(dummy_function(1, 0));
        base.push(dummy_function(2, 0));

        let mut cloned = base.clone();
        let existing = cloned.shared_at(1).unwrap();
        assert!(cloned.replace_shared(1, existing));
        assert!(Arc::ptr_eq(&base.pages[0], &cloned.pages[0]));
        assert_eq!(base, cloned);

        // Replacing with an equal-content distinct Arc detaches the page but keeps equality.
        let equal_fresh = Arc::new(dummy_function(2, 0));
        assert!(cloned.replace_shared(1, equal_fresh));
        assert!(!Arc::ptr_eq(&base.pages[0], &cloned.pages[0]));
        assert!(base.shares_function_storage(&cloned, 0));
        assert!(!base.shares_function_storage(&cloned, 1));
        assert_eq!(base, cloned);

        // Mutating a single block detaches that entry and breaks equality cleanly.
        cloned.get_mut(1).unwrap().blocks[0].id = SelectedBlockId(9);
        assert_ne!(base, cloned);
    }
}
