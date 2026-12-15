/*
The compilation's mathematical declarations as one kernel signature.

Data that contains itself has no storage. The machines over it are read by the
ordinary reader, in a reader of their own so none of them is lowered, and each
becomes one entry of the signature: the data its canonical trees, a machine
defined by cases a definition, and a machine that states an equality a law
whose proof stage 06 produces from the calls its body makes.

The roots are the subject's own machines over such data. A machine that
satisfies a requirement of a trait also brings the rest of that conformance,
wherever it is declared, so a program that only applies a library operation
still has the library's laws for it judged and available.
*/

use crate::source_state::TypedTrees;
use semantic_vocabulary::{MachineId, PackageKeyIdentity};
use source_provenance::DependencyScope;
use terminal_check_tables::Refusal;
use terminal_check_tables::mathematics::MathematicalSignature;

pub(crate) fn read_demanded(
    typed: &TypedTrees,
    (subjects, purpose): &(Vec<Option<PackageKeyIdentity>>, DependencyScope),
    captures: crate::SharedReading,
    demanded: Option<std::sync::Arc<crate::source_state::references::DeclarationSelection>>,
) -> Result<MathematicalSignature, Vec<Refusal>> {
    let mut program = crate::read::Program::with_captures(typed, false, *purpose, captures);
    program.mathematical = true;
    program.local_summary_scope = Some(crate::read::LocalSummaryScope::Compilation(
        subjects.clone(),
    ));
    program.demanded_toolchain_scope = demanded;
    let first = MachineId::new(1).expect("1 is nonzero");
    let alone = |refused: Refusal| vec![refused];
    let (machines, data) = program
        .mathematical_subjects(first, subjects, *purpose)
        .map_err(alone)?;
    let mut definitions = Vec::new();
    for definition in typed.mathematical_definitions() {
        // Authored definitions are checked under their own binders. Generated
        // applications belong to their use's scope (which may still be open)
        // and are read through that use, just like generated machines.
        if definition.application.is_none()
            && program
                .owned_by_subject(first, definition.symbol, subjects, *purpose)
                .map_err(alone)?
            && program.kernel_mathematical_definition(definition)
            && !program.returns_indexed_data(definition)
        {
            program
                .read_definition_inputs(first, definition)
                .map_err(alone)?;
            definitions.push(definition.symbol);
        }
    }
    if machines.is_empty() && data.is_empty() && definitions.is_empty() {
        return Ok(MathematicalSignature::default());
    }
    program.collected = Some(Vec::new());
    for declared in data {
        let read = program.mathematical_data(first, declared);
        program.keep(read).map_err(alone)?;
    }
    for root in machines {
        let read = program.mathematical_root(root).map(|_| ());
        program.keep(read).map_err(alone)?;
    }
    // The machines that run and hold evidence of indexed data: what they
    // build and pass is checked here, and nowhere else.
    let read = program.evidence_uses(first, subjects, *purpose);
    program.keep(read).map_err(alone)?;
    // A machine that satisfies a requirement brings the rest of its
    // conformance: every machine over such data that satisfies a requirement
    // of the same trait at the same data. A program that only adds two
    // values still gets the laws of that addition, which is what licenses
    // regrouping and reordering its operands. The laws are judged with the
    // program, like everything else the signature holds.
    let mut read_symbols = ReadSymbolIndex::default();
    let mut conformances = Vec::new();
    let mut conformance_cursor = 0usize;
    loop {
        read_symbols.sync(&program.symbols);
        let new_conformances_start = conformances.len();
        for (_, symbol) in program.symbols.iter().skip(conformance_cursor) {
            if let Some(conformance) = typed
                .machine_by_symbol(*symbol)
                .and_then(|machine| program.conformance(machine))
                && !conformances.contains(&conformance)
            {
                conformances.push(conformance);
            }
        }
        conformance_cursor = program.symbols.len();
        if new_conformances_start == conformances.len() {
            break;
        }
        let new_conformances = &conformances[new_conformances_start..];
        let mut missing = Vec::new();
        for machine in typed.machines() {
            if machine.purpose.is_active_case_visitor()
                || read_symbols.contains(machine.symbol)
                || !program.proof_machine(machine)
                || crate::is_generic_template(typed, machine)
                || typed
                    .machine_instantiation(machine.symbol)
                    .is_ok_and(|instantiation| instantiation.is_some())
            {
                continue;
            }
            if program
                .conformance(machine)
                .is_some_and(|conformance| new_conformances.contains(&conformance))
            {
                missing.push(machine.symbol);
            }
        }
        if missing.is_empty() {
            break;
        }
        for root in missing {
            let read = program.machine(root).map(|_| ());
            program.keep(read).map_err(alone)?;
        }
    }
    // The laws stated for a machine on fuel, that its fuel suffices and its
    // recursive equation, cite core's natural-order lemmas, which no call
    // names, so they are read with the naturals. A program may hold more
    // than one copy of core's naturals: the lemmas of a copy the program
    // reads from are read, and only those.
    read_symbols.sync(&program.symbols);
    let source = |symbol| {
        typed
            .symbols
            .symbol_source_span(symbol)
            .map(|span| span.source_id)
    };
    let mut used_sources = SourceIdSet::default();
    for (_, &symbol) in program.symbols.iter() {
        if let Some(source_id) = source(symbol) {
            used_sources.insert(source_id);
        }
    }
    if !used_sources.is_empty() {
        let mut lemmas = Vec::new();
        for machine in typed.machines() {
            if !read_symbols.contains(machine.symbol)
                && source(machine.symbol).is_some_and(|source_id| used_sources.contains(source_id))
                && typed.core_vocabulary(machine.symbol).is_some_and(
                    language_core::core_vocabulary::CoreVocabulary::is_natural_fuel_lemma,
                )
                && program.proof_machine(machine)
            {
                lemmas.push(machine.symbol);
            }
        }
        for lemma in lemmas {
            let read = program.machine(lemma).map(|_| ());
            program.keep(read).map_err(alone)?;
        }
    }
    let bodies = crate::read_bodies(&mut program, first).map_err(alone)?;
    let refused = program.collected.take().unwrap_or_default();
    if !refused.is_empty() {
        return Err(refused);
    }
    let mut satisfactions = Vec::new();
    let mut refused = Vec::new();
    for position in 1..=program.symbols.len() as u64 {
        let id = MachineId::new(position).expect("positions start at 1");
        match program.satisfaction(id) {
            Ok(Some(satisfaction)) => satisfactions.push(satisfaction),
            Ok(None) => {}
            Err(refusal) => refused.push(refusal),
        }
    }
    if !refused.is_empty() {
        return Err(refused);
    }
    program.mathematical_signature(&bodies, &satisfactions, &definitions)
}

#[derive(Default)]
enum SymbolSlot {
    #[default]
    Empty,
    Single(symbols::SymbolHandle),
    Multiple(Vec<symbols::SymbolHandle>),
}

/// Dense `O(1)` index over `program.symbols` keyed by `SymbolHandle::arena_index`,
/// preserving full generation identity via a `Multiple` fallback on collisions.
#[derive(Default)]
struct ReadSymbolIndex {
    slots: Vec<SymbolSlot>,
    synced_len: usize,
}

impl ReadSymbolIndex {
    fn sync(&mut self, table: &arena::IdTable<MachineId, symbols::SymbolHandle>) {
        if self.synced_len >= table.len() {
            return;
        }
        for (_, &symbol) in table.iter().skip(self.synced_len) {
            self.insert(symbol);
        }
        self.synced_len = table.len();
    }

    fn insert(&mut self, symbol: symbols::SymbolHandle) {
        let index = symbol.arena_index() as usize;
        if index >= self.slots.len() {
            self.slots.resize_with(index + 1, SymbolSlot::default);
        }
        match &mut self.slots[index] {
            slot @ SymbolSlot::Empty => *slot = SymbolSlot::Single(symbol),
            SymbolSlot::Single(existing) if *existing == symbol => {}
            slot @ SymbolSlot::Single(_) => {
                let SymbolSlot::Single(existing) = *slot else {
                    unreachable!();
                };
                *slot = SymbolSlot::Multiple(vec![existing, symbol]);
            }
            SymbolSlot::Multiple(entries) => {
                if !entries.contains(&symbol) {
                    entries.push(symbol);
                }
            }
        }
    }

    fn contains(&self, symbol: symbols::SymbolHandle) -> bool {
        let index = symbol.arena_index() as usize;
        match self.slots.get(index) {
            Some(SymbolSlot::Single(existing)) => *existing == symbol,
            Some(SymbolSlot::Multiple(entries)) => entries.contains(&symbol),
            Some(SymbolSlot::Empty) | None => false,
        }
    }
}

/// Inline-bitset + overflow-bitset membership table for dense `SourceId`s.
#[derive(Default)]
struct SourceIdSet {
    inline: u64,
    overflow: Vec<u64>,
}

impl SourceIdSet {
    fn is_empty(&self) -> bool {
        self.inline == 0 && self.overflow.iter().all(|&word| word == 0)
    }

    fn insert(&mut self, id: source_text::SourceId) {
        let bit = id.0;
        if bit < 64 {
            self.inline |= 1u64 << bit;
        } else {
            let word_index = (bit - 64) / 64;
            let bit_index = (bit - 64) % 64;
            if word_index >= self.overflow.len() {
                self.overflow.resize(word_index + 1, 0);
            }
            self.overflow[word_index] |= 1u64 << bit_index;
        }
    }

    fn contains(&self, id: source_text::SourceId) -> bool {
        let bit = id.0;
        if bit < 64 {
            (self.inline & (1u64 << bit)) != 0
        } else {
            let word_index = (bit - 64) / 64;
            let bit_index = (bit - 64) % 64;
            self.overflow
                .get(word_index)
                .is_some_and(|&word| (word & (1u64 << bit_index)) != 0)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{ReadSymbolIndex, SourceIdSet};
    use arena::IdTable;
    use semantic_vocabulary::MachineId;
    use source_text::SourceId;
    use symbols::SymbolHandle;

    #[test]
    fn read_symbol_index_tracks_incremental_sync_and_generations() {
        let mut table: IdTable<MachineId, SymbolHandle> = IdTable::default();
        let sym_a = SymbolHandle::from_parts(3, 1);
        let sym_a_gen2 = SymbolHandle::from_parts(3, 2);
        let sym_b = SymbolHandle::from_parts(12, 1);
        let _ = table.push(sym_a);
        let mut index = ReadSymbolIndex::default();
        index.sync(&table);
        assert!(index.contains(sym_a));
        assert!(!index.contains(sym_a_gen2));
        assert!(!index.contains(sym_b));

        let _ = table.push(sym_a_gen2);
        let _ = table.push(sym_b);
        index.sync(&table);
        assert!(index.contains(sym_a));
        assert!(index.contains(sym_a_gen2));
        assert!(index.contains(sym_b));
        assert!(!index.contains(SymbolHandle::from_parts(3, 3)));
    }

    #[test]
    fn source_id_set_handles_inline_and_overflow_ids() {
        let mut set = SourceIdSet::default();
        assert!(set.is_empty());
        set.insert(SourceId(0));
        set.insert(SourceId(63));
        set.insert(SourceId(64));
        set.insert(SourceId(195));
        assert!(!set.is_empty());
        assert!(set.contains(SourceId(0)));
        assert!(set.contains(SourceId(63)));
        assert!(set.contains(SourceId(64)));
        assert!(set.contains(SourceId(195)));
        assert!(!set.contains(SourceId(1)));
        assert!(!set.contains(SourceId(65)));
        assert!(!set.contains(SourceId(1000)));
    }
}
