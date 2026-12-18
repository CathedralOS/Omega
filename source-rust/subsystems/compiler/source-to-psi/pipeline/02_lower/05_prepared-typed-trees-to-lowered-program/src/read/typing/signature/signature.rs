#[path = "definitions/indexed_families.rs"]
mod indexed_families;
#[path = "laws/theorems_and_integers.rs"]
mod theorems_and_integers;

/*
Turns the mathematical declarations this reader has read into one kernel
signature (`terminal_check_tables::mathematics`).

Each entry refers only to earlier ones. Data becomes the declarations
`PlainData` gives it: its canonical trees, one definition per case and an
induction principle. A machine with a result becomes a definition: a body
that dispatches on one formal is that induction, whose branch for a case
binds the case's fields, and a call of the machine itself at such a field is
the recursion's result for it. A machine with no result states one law per
`ensures` equality. Its body is not a term: the calls it makes are recorded as
citations, a call of the law itself at a field of the dispatched case as the
induction hypothesis, and stage 06 builds the proof from them.

A machine that returns a value and states an equality is both: a definition,
and a law whose statement may name the machine's own result. Its citations
are every call, anywhere in the value it returns, of a machine that states a
law. A machine declared inside another that states nothing is read in place
where it is called, as a step of its parent's value or of its parent's
argument.

A record with no cases whose fields are all mathematical data is the product
of its fields' types. A record written from its fields is a tuple, a field is
a projection, in a body and in a clause alike, and a `let` in a body is the
term of its value. A clause states a field as the field's declaration applied
to a value, so the value may be a formal, a call or another field.

A `bool` formal or result is one entry equal to the kernel's `Two`, with
`false` and `true` its two values. A clause that uses a machine with a `bool`
result as a proposition states that its result is `true`.

A law's `requires` equalities are its premises. Its statement takes a proof
of each after its formals, and stage 06 proves each wherever the law is
cited.

A cited law is read before the law that cites it, and a law that reaches
itself through its citations is refused, so no statement can justify itself.
*/

use crate::read::families::{
    EvidenceUse, FamilyDomain, FamilyRecord, FamilyTerm, FamilyTheorem, FamilyValue,
};
use mathematical_kernel::{
    Declaration, IndexedCase, IndexedData, IndexedField, Level, Term, TermHandle, instantiate,
    shift,
};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, IntegerMathTerm, IntegerValue, MachineId, Proposition,
    ScalarTerm, StructuralCaseId, StructuralCaseSubject, StructuralFieldId, StructuralTypeId,
};
use symbols::SymbolHandle;
#[cfg(test)]
use terminal_check_tables::mathematics::LawCase;
use terminal_check_tables::mathematics::{
    FamilyLawCase, IntegerPositions, Law, LawProof, MathematicalSignature, SignatureEntry,
    SignatureEntryKind,
};
use terminal_check_tables::{Checked, Refusal};

struct SignatureBuilder<'p, Source> {
    program: Source,
    _lifetime: std::marker::PhantomData<&'p ()>,
    signature: MathematicalSignature,
    /// Integer theory, declared when the program uses value-indexed data.
    integers: Option<proof_admission::SourceIntegerTheory>,
    /// Value-indexed data declarations, in declaration order.
    families: Vec<FamilyDeclared>,
}

impl<'p, Source> SignatureBuilder<'p, Source> {
    fn new(program: Source) -> Self {
        Self {
            program,
            _lifetime: std::marker::PhantomData,
            signature: MathematicalSignature::default(),
            integers: None,
            families: Vec::new(),
        }
    }

    fn constant(&mut self, declaration: u32) -> TermHandle {
        self.signature.arena.insert(Term::Constant {
            declaration,
            levels: Vec::new(),
        })
    }

    fn variable(&mut self, index: u32) -> TermHandle {
        self.signature.arena.insert(Term::Variable(index))
    }

    fn push(&mut self, declaration: Declaration, kind: SignatureEntryKind, name: String) -> u32 {
        let position = self.signature.declarations.len() as u32;
        self.signature.declarations.push(declaration);
        self.signature.entries.push(SignatureEntry { kind, name });
        position
    }
}

/// The family rules consume lowered clauses and citations. Only non-integer indices
/// need the general reader's data and identity vocabulary.
trait IndexedSource<'p> {
    fn records(&self) -> &'p [FamilyRecord];
    fn family_name(&self, declaration: SymbolHandle) -> String;
    fn theorem_source(&self, id: MachineId) -> Checked<(SymbolHandle, &'p crate::MachineNames)>;
    fn index_data(&mut self, id: MachineId, record: StructuralTypeId) -> Checked<u32>;
    fn index_identity(
        &mut self,
        id: MachineId,
        proposition: &Proposition,
        inputs: &[(StructuralCaseSubject, TermHandle)],
    ) -> Checked<TermHandle>;
}

#[derive(Default)]
pub(crate) struct IndexedDeclarations {
    pub(crate) records: Vec<FamilyRecord>,
    pub(crate) names: Vec<String>,
    pub(crate) theorems: Vec<(MachineId, SymbolHandle, crate::MachineNames, FamilyTheorem)>,
    pub(crate) uses: Vec<EvidenceUse>,
}

impl<'p> IndexedSource<'p> for SignatureBuilder<'p, &'p IndexedDeclarations> {
    fn records(&self) -> &'p [FamilyRecord] {
        &self.program.records
    }
    fn family_name(&self, declaration: SymbolHandle) -> String {
        self.program
            .records
            .iter()
            .position(|family| family.declaration == declaration)
            .map(|position| self.program.names[position].clone())
            .expect("declared family")
    }
    fn theorem_source(&self, id: MachineId) -> Checked<(SymbolHandle, &'p crate::MachineNames)> {
        self.program
            .theorems
            .iter()
            .find(|row| row.0 == id)
            .map(|row| (row.1, &row.2))
            .ok_or_else(|| foreign_signature(id, "missing indexed theorem"))
    }
    fn index_data(&mut self, id: MachineId, _: StructuralTypeId) -> Checked<u32> {
        Err(reject_signature(id, "non-integer index in a scalar family"))
    }
    fn index_identity(
        &mut self,
        id: MachineId,
        _: &Proposition,
        _: &[(StructuralCaseSubject, TermHandle)],
    ) -> Checked<TermHandle> {
        Err(reject_signature(id, "data identity in a scalar family"))
    }
}

impl IndexedDeclarations {
    pub(crate) fn signature(&self, entry: MachineId) -> Checked<MathematicalSignature> {
        let mut builder = SignatureBuilder::new(self);
        builder.declare_integers(entry)?;
        for family in &self.records {
            builder.indexed_family(entry, family)?;
        }
        for (machine, _, _, theorem) in &self.theorems {
            builder.family_laws(*machine, theorem)?;
        }
        for usage in &self.uses {
            builder.evidence_laws(entry, usage)?;
        }
        Ok(builder.signature)
    }
}

#[cfg(test)]
const OWNER_LAW_INLINE_THRESHOLD: usize = 16;

#[cfg(test)]
fn symbol_pair_hash(key: (u32, u32)) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(key) as usize
}

#[cfg(test)]
const EMPTY_SLOT: u32 = u32::MAX;

#[cfg(test)]
#[derive(Default)]
struct OwnerLawBucketIndex {
    indexed_law_count: usize,
    buckets: Vec<((u32, u32), u32)>,
    slots: Vec<u32>,
    next_in_bucket: Vec<u32>,
}

#[cfg(test)]
impl OwnerLawBucketIndex {
    fn sync(&mut self, laws: &[Law]) {
        if laws.len() <= OWNER_LAW_INLINE_THRESHOLD {
            return;
        }
        if self.slots.is_empty() {
            let capacity = laws
                .len()
                .saturating_mul(2)
                .max(OWNER_LAW_INLINE_THRESHOLD * 2)
                .next_power_of_two();
            self.slots = vec![EMPTY_SLOT; capacity];
            self.buckets.clear();
            self.next_in_bucket = vec![EMPTY_SLOT; laws.len()];
            self.indexed_law_count = 0;
        } else if self.next_in_bucket.len() < laws.len() {
            self.next_in_bucket.resize(laws.len(), EMPTY_SLOT);
        }
        for (law_index, law) in laws.iter().enumerate().skip(self.indexed_law_count) {
            self.link_law(law_index, symbol_key(law.machine));
        }
        self.indexed_law_count = laws.len();
    }

    fn rehash_buckets(&mut self, new_capacity: usize) {
        let mask = new_capacity - 1;
        let mut slots: Vec<u32> = vec![EMPTY_SLOT; new_capacity];
        for (bucket_index, &(owner_key, _)) in self.buckets.iter().enumerate() {
            let bucket_slot =
                u32::try_from(bucket_index).expect("owner law bucket index exceeded u32 limit");
            assert!(
                bucket_slot != EMPTY_SLOT,
                "owner law bucket index exceeded u32 limit"
            );
            let mut slot_position = symbol_pair_hash(owner_key) & mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = bucket_slot;
        }
        self.slots = slots;
    }

    fn link_law(&mut self, law_index: usize, owner_key: (u32, u32)) {
        let law_slot = u32::try_from(law_index).expect("owner law index exceeded u32 limit");
        assert!(law_slot != EMPTY_SLOT, "owner law index exceeded u32 limit");
        let mask = self.slots.len() - 1;
        let mut slot_position = symbol_pair_hash(owner_key) & mask;
        loop {
            let existing_slot = self.slots[slot_position];
            if existing_slot == EMPTY_SLOT {
                let bucket_index = self.buckets.len();
                let bucket_slot =
                    u32::try_from(bucket_index).expect("owner law bucket index exceeded u32 limit");
                assert!(
                    bucket_slot != EMPTY_SLOT,
                    "owner law bucket index exceeded u32 limit"
                );
                self.buckets.push((owner_key, law_slot));
                self.next_in_bucket[law_index] = EMPTY_SLOT;
                if self.buckets.len().saturating_mul(4) >= self.slots.len().saturating_mul(3) {
                    self.rehash_buckets(self.slots.len().saturating_mul(2));
                } else {
                    self.slots[slot_position] = bucket_slot;
                }
                return;
            }
            let bucket_index = existing_slot as usize;
            if self.buckets[bucket_index].0 == owner_key {
                let previous_head = self.buckets[bucket_index].1;
                self.next_in_bucket[law_index] = previous_head;
                self.buckets[bucket_index].1 = law_slot;
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn find_matching_law(
        &mut self,
        laws: &[Law],
        owner: SymbolHandle,
        matches_law: impl Fn(&Law) -> bool,
    ) -> Option<usize> {
        self.sync(laws);
        if self.slots.is_empty() {
            return laws
                .iter()
                .position(|law| law.machine == owner && matches_law(law));
        }
        let owner_key = symbol_key(owner);
        let mask = self.slots.len() - 1;
        let mut slot_position = symbol_pair_hash(owner_key) & mask;
        let mut head = EMPTY_SLOT;
        loop {
            let bucket_slot = self.slots[slot_position];
            if bucket_slot == EMPTY_SLOT {
                break;
            }
            let bucket_index = bucket_slot as usize;
            if self.buckets[bucket_index].0 == owner_key {
                head = self.buckets[bucket_index].1;
                break;
            }
            slot_position = (slot_position + 1) & mask;
        }
        let mut earliest_match: Option<usize> = None;
        let mut current = head;
        while current != EMPTY_SLOT {
            let law_index = current as usize;
            if matches_law(&laws[law_index]) {
                earliest_match = Some(earliest_match.map_or(law_index, |prev| prev.min(law_index)));
            }
            current = self.next_in_bucket[law_index];
        }
        earliest_match
    }
}

/// Value-indexed data entry: its family index and each case's constraints and child indices.
#[derive(Clone)]
struct FamilyDeclared {
    record: StructuralTypeId,
    /// Index into `MathematicalSignature::families`.
    family: u32,
    cases: Vec<FamilyCaseTerms>,
}

#[derive(Clone)]
struct FamilyCaseTerms {
    payload: u32,
    constraints: Vec<TermHandle>,
    /// Index terms for each child.
    children: Vec<Vec<TermHandle>>,
}

/// Scalar bindings in an indexed-data clause: index `i` is value `i + 1`, payloads are fields.
struct Integers<'e> {
    indices: &'e [TermHandle],
    payload: Option<(StructuralCaseId, &'e [(StructuralFieldId, TermHandle)])>,
    /// Data-typed index or payload values mapped from clause subject to term.
    inputs: &'e [(StructuralCaseSubject, TermHandle)],
}

fn reject_signature(id: MachineId, what: &str) -> Refusal {
    crate::reject(
        id,
        crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
        what,
    )
}

fn foreign_signature(id: MachineId, what: impl Into<String>) -> Refusal {
    Refusal {
        reason: terminal_check_tables::RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Machine(
            id,
            terminal_check_tables::Construct::Machine,
        ),
        source_span: None,
        detail: what.into(),
        obligation: None,
    }
}

fn index(id: MachineId, length: usize) -> Checked<u32> {
    u32::try_from(length)
        .map_err(|_| foreign_signature(id, "mathematical signature index overflow"))
}

#[cfg(test)]
#[inline]
fn symbol_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

#[cfg(test)]
fn finalize_machine_index(rows: &mut Vec<((u32, u32), MachineId)>) {
    if rows.len() > 1 {
        rows.sort_unstable_by_key(|&(key, machine)| (key, machine));
        rows.dedup_by_key(|row| row.0);
    }
}

#[cfg(test)]
#[inline]
fn lookup_machine_index(rows: &[((u32, u32), MachineId)], key: (u32, u32)) -> Option<MachineId> {
    rows.binary_search_by_key(&key, |&(k, _)| k)
        .ok()
        .map(|idx| rows[idx].1)
}

#[cfg(test)]
mod symbol_index_tests {
    use super::{finalize_machine_index, lookup_machine_index};
    use semantic_vocabulary::MachineId;

    #[test]
    fn machine_index_keeps_earliest_machine_for_duplicate_symbol_keys() {
        let m1 = MachineId::new(1).unwrap();
        let m2 = MachineId::new(2).unwrap();
        let m3 = MachineId::new(3).unwrap();
        let mut rows = vec![((10, 1), m3), ((5, 0), m2), ((10, 1), m1)];
        finalize_machine_index(&mut rows);
        assert_eq!(lookup_machine_index(&rows, (10, 1)), Some(m1));
        assert_eq!(lookup_machine_index(&rows, (5, 0)), Some(m2));
        assert_eq!(lookup_machine_index(&rows, (99, 0)), None);
    }

    #[test]
    fn owner_law_bucket_index_syncs_incrementally_and_preserves_earliest_match() {
        use super::{Law, LawCase, LawProof, OwnerLawBucketIndex};
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolHandle, SymbolKind, SymbolNameRef};

        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let range = builder.insert_children(
            root,
            (0..24).map(|_| (SymbolKind::Machine, SymbolNameRef::Static("owner"))),
        );
        let handles: Vec<SymbolHandle> = (0..24).map(|i| range.handle_at(i)).collect();

        let make_law = |machine: SymbolHandle, statement: u32| Law {
            machine,
            clause: 0,
            statement,
            formals: Vec::new(),
            premises: Vec::new(),
            goal: mathematical_kernel::TermHandle::default(),
            declared: None,
            proof: LawProof::Direct(LawCase::default()),
            formal_names: Vec::new(),
            machine_name: String::new(),
            text: String::new(),
            source: None,
        };

        let mut laws: Vec<Law> = handles
            .iter()
            .enumerate()
            .map(|(i, &sym)| make_law(sym, i as u32))
            .collect();
        laws.push(make_law(handles[3], 999));

        let mut bucket_index = OwnerLawBucketIndex::default();
        assert_eq!(
            bucket_index.find_matching_law(&laws, handles[3], |law| law.statement == 3
                || law.statement == 999),
            Some(3)
        );
        assert!(!bucket_index.slots.is_empty());
        assert_eq!(
            bucket_index.find_matching_law(&laws, handles[3], |law| law.statement == 999),
            Some(24)
        );
        laws.push(make_law(handles[10], 777));
        assert_eq!(
            bucket_index.find_matching_law(&laws, handles[10], |law| law.statement == 777),
            Some(25)
        );
        assert_eq!(
            bucket_index.find_matching_law(&laws, handles[0], |law| law.statement == 777),
            None
        );
    }
}
