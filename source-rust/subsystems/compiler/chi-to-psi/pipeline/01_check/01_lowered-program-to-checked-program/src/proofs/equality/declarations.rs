// Translates Terminal Psi carriers, records, finite sums, scalar terms, laws,
// and quotient soundness into kernel `TermArena` declarations and drives
// structural `prove_identity`.

use std::hash::{Hash, Hasher};

use super::*;

pub(super) fn same_equality_scalar_type(left: ScalarType, right: ScalarType) -> bool {
    left == right || (left.is_boolean() && right.is_boolean())
}

const NO_NAMED_BUCKET: u32 = u32::MAX;
const INITIAL_NAMED_BUCKETS: usize = 32;

struct FnvEntryHasher(u64);

impl FnvEntryHasher {
    fn new() -> Self {
        Self(0xcbf2_9ce4_8422_2325)
    }
}

impl Hasher for FnvEntryHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 ^= u64::from(byte);
            self.0 = self.0.wrapping_mul(0x0100_0000_01b3);
        }
    }
}

fn hash_named_key(key: &Named) -> u64 {
    let mut hasher = FnvEntryHasher::new();
    key.hash(&mut hasher);
    hasher.finish()
}

/// Flat open-addressed hash index over `Declarations::entries`, turning
/// repeated `Named` lookups from O(N) linear scans into O(1) probes.
#[derive(Clone, Default)]
pub(super) struct NamedEntryIndex {
    buckets: Vec<u32>, // Power-of-two open-addressed slots into `Declarations::entries`; grown at 70% load.
    hashes: Vec<u64>, // Cached FNV-1a hashes parallel to `entries` so probe mismatches skip key equality.
}

impl NamedEntryIndex {
    fn find(&self, entries: &[(Named, TermHandle)], key: &Named) -> Option<usize> {
        if self.buckets.is_empty() {
            return None;
        }
        let hash = hash_named_key(key);
        self.find_with_hash(entries, key, hash)
    }

    fn find_with_hash(
        &self,
        entries: &[(Named, TermHandle)],
        key: &Named,
        hash: u64,
    ) -> Option<usize> {
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut bucket_index = (hash as usize) & mask;
        loop {
            let slot = self.buckets[bucket_index];
            if slot == NO_NAMED_BUCKET {
                return None;
            }
            let entry_index = slot as usize;
            if self.hashes[entry_index] == hash && entries[entry_index].0 == *key {
                return Some(entry_index);
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }

    fn insert(&mut self, entries: &[(Named, TermHandle)], entry_index: usize) {
        let hash = hash_named_key(&entries[entry_index].0);
        self.insert_with_hash(entry_index, hash);
    }

    fn insert_with_hash(&mut self, entry_index: usize, hash: u64) {
        if self.hashes.len() <= entry_index {
            self.hashes.resize(entry_index + 1, 0);
        }
        self.hashes[entry_index] = hash;
        let count = entry_index + 1;
        if self.buckets.is_empty() || count * 10 >= self.buckets.len() * 7 {
            let next_capacity = if self.buckets.is_empty() {
                INITIAL_NAMED_BUCKETS
            } else {
                self.buckets.len() * 2
            };
            self.rebuild(next_capacity);
            return;
        }
        self.place_bucket(entry_index, hash);
    }

    fn rebuild(&mut self, capacity: usize) {
        self.buckets.clear();
        self.buckets.resize(capacity, NO_NAMED_BUCKET);
        for entry_index in 0..self.hashes.len() {
            let hash = self.hashes[entry_index];
            self.place_bucket(entry_index, hash);
        }
    }

    fn place_bucket(&mut self, entry_index: usize, hash: u64) {
        let mask = self.buckets.len() - 1;
        let mut bucket_index = (hash as usize) & mask;
        while self.buckets[bucket_index] != NO_NAMED_BUCKET {
            bucket_index = (bucket_index + 1) & mask;
        }
        self.buckets[bucket_index] = entry_index as u32;
    }
}

const RECORD_DECLARATION_INLINE_THRESHOLD: usize = 16;
const EMPTY_DECL_SLOT: u32 = u32::MAX;

// Small-table map from `StructuralTypeId`: scans `entries` linearly up to
// `RECORD_DECLARATION_INLINE_THRESHOLD` (16), then spills to power-of-two
// open-addressed `slots` grown at 75% load.
#[derive(Clone)]
pub(super) struct RecordDeclarationTable<T> {
    entries: Vec<(StructuralTypeId, T)>,
    slots: Vec<u32>,
}

impl<T> Default for RecordDeclarationTable<T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            slots: Vec::new(),
        }
    }
}

impl<T> RecordDeclarationTable<T> {
    fn record_hash(record: StructuralTypeId) -> usize {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(record) as usize
    }

    fn place_slot(slots: &mut [u32], record: StructuralTypeId, entry_index: usize) {
        let entry_slot =
            u32::try_from(entry_index).expect("record declaration table exceeded u32 limit");
        assert!(
            entry_slot != EMPTY_DECL_SLOT,
            "record declaration table exceeded u32 limit"
        );
        let mask = slots.len() - 1;
        let mut slot_position = Self::record_hash(record) & mask;
        loop {
            if slots[slot_position] == EMPTY_DECL_SLOT {
                slots[slot_position] = entry_slot;
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_DECL_SLOT; capacity];
        for (entry_index, &(record, _)) in self.entries.iter().enumerate() {
            Self::place_slot(&mut slots, record, entry_index);
        }
        self.slots = slots;
    }

    fn find_position(&self, record: StructuralTypeId) -> Option<usize> {
        if self.slots.is_empty() {
            return self
                .entries
                .iter()
                .position(|(existing, _)| *existing == record);
        }
        let mask = self.slots.len() - 1;
        let mut slot_position = Self::record_hash(record) & mask;
        loop {
            let entry_slot = self.slots[slot_position];
            if entry_slot == EMPTY_DECL_SLOT {
                return None;
            }
            let entry_index = entry_slot as usize;
            if self.entries[entry_index].0 == record {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn get(&self, record: StructuralTypeId) -> Option<&T> {
        self.find_position(record)
            .map(|entry_index| &self.entries[entry_index].1)
    }

    fn get_at(&self, entry_index: usize) -> &T {
        &self.entries[entry_index].1
    }

    fn insert(&mut self, record: StructuralTypeId, value: T) {
        if let Some(entry_index) = self.find_position(record) {
            self.entries[entry_index].1 = value;
            return;
        }
        let entry_index = self.entries.len();
        self.entries.push((record, value));
        let entry_count = self.entries.len();
        if entry_count <= RECORD_DECLARATION_INLINE_THRESHOLD {
            return;
        }
        if self.slots.is_empty() {
            let capacity = entry_count
                .saturating_mul(2)
                .max(RECORD_DECLARATION_INLINE_THRESHOLD * 2)
                .next_power_of_two();
            self.rebuild_slots(capacity);
            return;
        }
        if entry_count.saturating_mul(4) >= self.slots.len().saturating_mul(3) {
            let capacity = self.slots.len().saturating_mul(2);
            self.rebuild_slots(capacity);
            return;
        }
        Self::place_slot(&mut self.slots, record, entry_index);
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Judgment {
    pub goal: ClauseIdentity,
    pub citations: Vec<KnowledgeId>,
    pub decision: MathematicalCoreDecision,
    pub proof_evidence: Vec<u8>,
}

/// Returns true if the same-type integer identity bridge applies to builtin
/// `left == right`: both operands match the non-address integer type; mixed
/// types use numerical equality instead.
pub(super) fn bridged_integer(
    scalar_type: IntegerType,
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> bool {
    !scalar_type.is_address()
        && left.scalar_type() == ScalarType::Integer(scalar_type)
        && right.scalar_type() == ScalarType::Integer(scalar_type)
}

/// Meaning of one declaration in a proof check's kernel signature.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) enum Named {
    Carrier(FieldCarrier),
    Input(PlaceId),
    /// Projected scalar place passed by reference to a proof-only relation.
    BorrowedPlace(PlaceId, Vec<CanonicalStructuralPathSegment>),
    IndexedBorrow(semantic_vocabulary::ProjectedClauseInput),
    /// Input field whose entry value no clause observed: an opaque value of its type.
    Field(PlaceId, Vec<CanonicalStructuralPathSegment>),
    Scalar(ScalarTerm),
    Operation(ClauseDeclaration),
    /// A case of a sum whose kernel type is opaque, as a function of its
    /// payload fields: an uninterpreted constructor.
    CaseConstruction(StructuralTypeId, semantic_vocabulary::StructuralCaseId),
    /// Whether a value of a sum whose kernel type is opaque is in a case,
    /// `S -> bool`: an uninterpreted test.
    CaseTest(StructuralTypeId, semantic_vocabulary::StructuralCaseId),
    Law(MachineId, u32),
    /// Quotient soundness at the two representatives of one `QuotientSoundness` row.
    Soundness(usize),
    /// Builtin `==` of one computational integer type, `T -> T -> bool`.
    IntegerEquality(IntegerType),
    /// [Same-type integer identity](wiki/spec/terminal-psi/integer_proof_evidence.md#same-type-integer-identity)
    /// bridge: `Π x y : T. Id bool (x == y) true -> Id T x y`.
    IntegerIdentity(IntegerType),
    /// Converse at one subject: `Π x : T. Id bool (x == x) true`. Rewriting
    /// with an identity of `x` and `y` yields `x == y` true.
    IntegerReflexivity(IntegerType),
}

/// Kernel type of a record field: either a `ClauseCarrier` named directly by
/// clauses, or an opaque type (atomic, byte-sequence, or erased) that still
/// participates in its record's product identity.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum FieldCarrier {
    Clause(ClauseCarrier),
    Atomic(semantic_vocabulary::ScalarType),
    ByteSequence(StructuralTypeId, StructuralFieldId),
    Erased(TerminalIdentityIndex),
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum LawInput {
    Structural(PlaceId),
    Scalar(semantic_vocabulary::ValueId),
    /// Formal `k` of a law in a machine's Identity table, written
    /// `ClauseOperand::Formal(k)`.
    Formal(u32),
}

/// One field of a record denoted as the product of its fields.
#[derive(Clone, Copy)]
pub(super) struct Field {
    pub(super) id: StructuralFieldId,
    pub(super) identity: TerminalIdentityIndex,
    pub(super) carrier: FieldCarrier,
}

/// A record whose value is the tuple of its fields, in declaration order.
#[derive(Clone)]
pub(super) struct Product {
    pub(super) record: StructuralTypeId,
    pub(super) fields: Vec<Field>,
}

/// Why no proof was found: the search failed, and for an Identity of two
/// records, the first field whose identity nothing proves, outermost first.
pub(super) struct Unproved {
    pub(super) error: SearchError,
    pub(super) field: Vec<TerminalIdentityIndex>,
}

impl From<SearchError> for Unproved {
    fn from(error: SearchError) -> Self {
        Self {
            error,
            field: Vec::new(),
        }
    }
}

#[derive(Clone)]
pub(super) struct FiniteSum {
    pub(super) record: StructuralTypeId,
    pub(super) cases: Vec<semantic_vocabulary::StructuralCaseId>,
    pub(super) terms: finite_sum::Sum,
}

pub(super) enum NoBindings {}

impl crate::Bindings for NoBindings {
    type Error = crate::Unbound;
    fn value(
        &mut self,
        _: semantic_vocabulary::ValueId,
        _: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        match *self {}
    }
    fn field(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        _: PlaceId,
        _: &[CanonicalStructuralPathSegment],
        _: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        match *self {}
    }
    fn extent(
        &mut self,
        _: PlaceId,
        _: &[CanonicalStructuralPathSegment],
        _: IntegerType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        match *self {}
    }
    fn byte_predicate(
        &mut self,
        _: semantic_vocabulary::ByteSequencePredicate,
        _: PlaceId,
        _: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, crate::Unbound> {
        match *self {}
    }
    fn byte_contents(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        _: PlaceId,
        _: &[semantic_vocabulary::ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, crate::Unbound> {
        match *self {}
    }
    fn case(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        _: PlaceId,
        _: &[CanonicalStructuralPathSegment],
        _: semantic_vocabulary::StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        match *self {}
    }
}

pub(super) struct Declarations<'a, B: crate::Bindings<Error = crate::Unbound> + ?Sized = NoBindings>
{
    pub(super) module: &'a TerminalModule,
    pub(super) type_index:
        std::cell::OnceCell<terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>>,
    pub(super) machine: &'a TerminalMachine,
    /// Field values of inputs at the goal point (`None` for a machine's Identity table).
    pub(super) entry: Option<&'a mut B>,
    /// Observed input field values at the goal point; equalities over them can rebuild inputs.
    pub(super) contents: Vec<ScalarTerm>,
    /// Builtin same-type integer comparisons appearing in terms, for the identity bridge.
    pub(super) integer_comparisons: Vec<(IntegerType, TermHandle, TermHandle, TermHandle)>,
    integer_comparison_slots: Vec<u32>,
    pub(super) arena: TermArena,
    pub(super) entries: Vec<(Named, TermHandle)>,
    pub(super) entry_index: NamedEntryIndex,
    pub(super) signature: Vec<Declaration>,
    pub(super) products: RecordDeclarationTable<Product>,
    pub(super) sums: RecordDeclarationTable<FiniteSum>,
    /// Storage observation and the case test it denotes on its sum value.
    pub(super) case_values: Vec<(semantic_vocabulary::ValueId, TermHandle)>,
    case_value_slots: Vec<u32>,
    /// Records currently being declared, to reject self-referential records.
    pub(super) declaring: Vec<StructuralTypeId>,
    /// Const record parameters of the generic check form's Identity table.
    /// The table lists every operation and law they supply, so naming another fails.
    pub(super) suppliers: Option<Vec<(u32, u32)>>,
}

/// Generic check form's Identity table, checked once by the kernel
/// (`check_identity_table`). Each Identity check copies this base and adds only
/// its own inputs.
pub(crate) struct CheckedIdentityTable {
    pub(super) suppliers: Vec<(u32, u32)>,
    pub(super) arena: TermArena,
    /// Declarations checked together, including finite-sum types, constructors, and recursors.
    pub(super) declarations: Vec<Declaration>,
    pub(super) all_ordinary: bool,
    pub(super) entries: Vec<(Named, TermHandle)>,
    pub(super) entry_index: NamedEntryIndex,
    pub(super) products: RecordDeclarationTable<Product>,
    pub(super) sums: RecordDeclarationTable<FiniteSum>,
    /// Algebraic laws from const record parameters, bound to the supplier that
    /// declared both the law and its operations. Used only for automatic
    /// `RecordIndexCompatibility` proofs.
    pub(super) licenses: Vec<License>,
    pub(super) distributions: Vec<Distribution>,
    /// Unconditional unary/nullary identity laws of a supplier (neutral elements, literal links).
    pub(super) unit_laws: Vec<TermHandle>,
}

/// Checked Identity table for a generic check form, or the failure reason.
pub(crate) type IdentityTables = Result<CheckedIdentityTable, String>;

/// Module law instances and optional generic Identity tables available to Identity checks.
#[derive(Clone, Copy)]
pub(crate) struct LawScope<'t> {
    pub(crate) instances: &'t [MachineId],
    pub(crate) identities: Option<&'t IdentityTables>,
}

/// Declares and checks `table` in `module`, the module of its check form,
/// once.
pub(crate) fn check_identity_table(
    module: &TerminalModule,
    table: &IdentityTable,
) -> IdentityTables {
    let machine = module
        .machines
        .first()
        .ok_or("an Identity table for a module with no machine")?;
    let mut declarations = Declarations::<NoBindings>::new(module, machine, None);
    let read = (|| {
        for &carrier in &table.carriers {
            declarations.carrier(carrier)?;
        }
        for operation in &table.operations {
            let result = declarations.carrier(operation.result)?;
            declarations.operation(operation.declaration, result, &operation.domains)?;
        }
        for law in &table.laws {
            let count = u32::try_from(law.formals.len()).map_err(|_| "too many law formals")?;
            let binders: Vec<_> = (0..count).map(LawInput::Formal).collect();
            let mut statement = declarations.identity(&law.statement, &binders)?;
            for &carrier in law.formals.iter().rev() {
                let domain = declarations.carrier(carrier)?;
                statement = declarations.arena.insert(Term::Pi {
                    domain,
                    codomain: statement,
                });
            }
            declarations.entry(Named::Law(law.instance, law.clause), statement)?;
        }
        Ok::<_, &'static str>(())
    })();
    read.map_err(|why| format!("the machine's Identity table cannot be declared: {why}"))?;
    check_signature(
        &mut declarations.arena,
        &declarations.signature,
        &mut Budget::default(),
    )
    .map_err(|error| {
        format!("mathematical kernel refused the machine's Identity table: {error:?}")
    })?;
    const EMPTY_LICENSE_SLOT: u32 = u32::MAX;
    let mut licenses: Vec<License> = Vec::new();
    let mut license_slot_by_declaration: Vec<u32> =
        vec![EMPTY_LICENSE_SLOT; declarations.signature.len()];
    let mut distributions: Vec<Distribution> = Vec::new();
    let mut unit_laws: Vec<TermHandle> = Vec::new();
    let mut declaration_suppliers: Vec<Option<(u32, u32)>> =
        vec![None; declarations.signature.len()];
    for (named, term) in &declarations.entries {
        if let Named::Operation(ClauseDeclaration::Source {
            supplier: Some(supplier),
            ..
        }) = named
            && let Term::Constant { declaration, .. } = declarations.arena.get(*term)
            && let Some(slot) = declaration_suppliers.get_mut(declaration as usize)
        {
            *slot = Some(*supplier);
        }
    }
    let operation_supplier = |decl_index: u32| -> Option<(u32, u32)> {
        declaration_suppliers
            .get(decl_index as usize)
            .copied()
            .flatten()
    };
    let constant_for = |arena: &mut TermArena, declaration: u32| {
        arena.insert(Term::Constant {
            declaration,
            levels: vec![],
        })
    };
    let carrier_of =
        |arena: &TermArena, decls: &[Declaration], law_decl: u32| -> Option<TermHandle> {
            let mut body = decls.get(law_decl as usize)?.ty;
            while let Term::Pi { codomain, .. } = arena.get(body) {
                body = codomain;
            }
            match arena.get(body) {
                Term::Id { ty, .. } => Some(ty),
                Term::Dummy
                | Term::Variable(_)
                | Term::Sort(_)
                | Term::Pi { .. }
                | Term::Lambda { .. }
                | Term::Apply { .. }
                | Term::Sigma { .. }
                | Term::Pair { .. }
                | Term::Fst { .. }
                | Term::Snd { .. }
                | Term::Two
                | Term::TwoZero
                | Term::TwoOne
                | Term::CaseTwo { .. }
                | Term::Refl { .. }
                | Term::IdEliminate { .. }
                | Term::Empty
                | Term::EmptyEliminate { .. }
                | Term::Squash { .. }
                | Term::SquashIntro { .. }
                | Term::SquashEliminate { .. }
                | Term::Box { .. }
                | Term::BoxIntro { .. }
                | Term::BoxEliminate { .. }
                | Term::Constant { .. } => None,
            }
        };
    for law in &table.laws {
        let Some(law_supplier) = law
            .supplier
            .map(|supplier| (supplier.arena_index(), supplier.generation()))
        else {
            continue;
        };
        let Some(entry_pos) = declarations.known(&Named::Law(law.instance, law.clause)) else {
            continue;
        };
        let law_term = declarations.entries[entry_pos].1;
        let Term::Constant {
            declaration: law_decl,
            ..
        } = declarations.arena.get(law_term)
        else {
            continue;
        };
        let stated = declarations.signature[law_decl as usize].ty;
        if let Some((operation_decl, shape)) =
            terminal_check_tables::mathematics::operand_law(&declarations.arena, stated)
        {
            if operation_supplier(operation_decl) != Some(law_supplier) {
                continue;
            }
            let Some(carrier) = carrier_of(&declarations.arena, &declarations.signature, law_decl)
            else {
                continue;
            };
            let operation = constant_for(&mut declarations.arena, operation_decl);
            use terminal_check_tables::mathematics::OperandLaw;
            match shape {
                OperandLaw::Commutes => {
                    if let Some(license_index) = license_slot_by_declaration
                        .get(operation_decl as usize)
                        .copied()
                        .filter(|&slot| slot != EMPTY_LICENSE_SLOT)
                        .map(|slot| slot as usize)
                    {
                        licenses[license_index].commutes.get_or_insert(law_term);
                    } else {
                        let license_index = licenses.len();
                        licenses.push(License {
                            operation,
                            carrier,
                            associates: None,
                            commutes: Some(law_term),
                        });
                        if let Some(slot) =
                            license_slot_by_declaration.get_mut(operation_decl as usize)
                            && let Ok(encoded) = u32::try_from(license_index)
                            && encoded != EMPTY_LICENSE_SLOT
                        {
                            *slot = encoded;
                        }
                    }
                }
                OperandLaw::Associates { left_nested_first } => {
                    if let Some(license_index) = license_slot_by_declaration
                        .get(operation_decl as usize)
                        .copied()
                        .filter(|&slot| slot != EMPTY_LICENSE_SLOT)
                        .map(|slot| slot as usize)
                    {
                        licenses[license_index]
                            .associates
                            .get_or_insert((law_term, left_nested_first));
                    } else {
                        let license_index = licenses.len();
                        licenses.push(License {
                            operation,
                            carrier,
                            associates: Some((law_term, left_nested_first)),
                            commutes: None,
                        });
                        if let Some(slot) =
                            license_slot_by_declaration.get_mut(operation_decl as usize)
                            && let Ok(encoded) = u32::try_from(license_index)
                            && encoded != EMPTY_LICENSE_SLOT
                        {
                            *slot = encoded;
                        }
                    }
                }
                OperandLaw::Distributes {
                    over,
                    from_left,
                    product_first,
                } => {
                    if operation_supplier(over) != Some(law_supplier) {
                        continue;
                    }
                    let inner = constant_for(&mut declarations.arena, over);
                    distributions.push(Distribution {
                        outer: operation,
                        inner,
                        carrier,
                        law: law_term,
                        from_left,
                        product_first,
                    });
                }
            }
        } else if law.formals.len() <= 1 {
            unit_laws.push(law_term);
        }
    }
    Ok(CheckedIdentityTable {
        suppliers: table
            .suppliers
            .iter()
            .map(|supplier| (supplier.arena_index(), supplier.generation()))
            .collect(),
        arena: declarations.arena,
        all_ordinary: declarations
            .signature
            .iter()
            .all(|entry| matches!(entry.kind, DeclarationKind::Ordinary)),
        declarations: declarations.signature,
        entries: declarations.entries,
        entry_index: declarations.entry_index,
        products: declarations.products,
        sums: declarations.sums,
        licenses,
        distributions,
        unit_laws,
    })
}

impl<'a, B: crate::Bindings<Error = crate::Unbound> + ?Sized> Declarations<'a, B> {
    pub(super) fn new(
        module: &'a TerminalModule,
        machine: &'a TerminalMachine,
        entry: Option<&'a mut B>,
    ) -> Self {
        Self {
            module,
            type_index: std::cell::OnceCell::new(),
            machine,
            entry,
            contents: Vec::new(),
            integer_comparisons: Vec::new(),
            integer_comparison_slots: Vec::new(),
            arena: TermArena::default(),
            entries: Vec::new(),
            entry_index: NamedEntryIndex::default(),
            signature: Vec::new(),
            products: RecordDeclarationTable::default(),
            sums: RecordDeclarationTable::default(),
            case_values: Vec::new(),
            case_value_slots: Vec::new(),
            declaring: Vec::new(),
            suppliers: None,
        }
    }

    /// Starts a proof check for `machine` from its checked Identity table.
    pub(super) fn from_table(
        module: &'a TerminalModule,
        machine: &'a TerminalMachine,
        table: &CheckedIdentityTable,
        entry: &'a mut B,
    ) -> Self {
        Self {
            module,
            type_index: std::cell::OnceCell::new(),
            machine,
            entry: Some(entry),
            contents: Vec::new(),
            integer_comparisons: Vec::new(),
            integer_comparison_slots: Vec::new(),
            arena: table.arena.clone(),
            entries: table
                .entries
                .iter()
                .map(|(key, term)| (key.clone(), *term))
                .collect(),
            entry_index: table.entry_index.clone(),
            signature: table.declarations.clone(),
            products: table.products.clone(),
            sums: table.sums.clone(),
            case_values: Vec::new(),
            case_value_slots: Vec::new(),
            declaring: Vec::new(),
            suppliers: Some(table.suppliers.clone()),
        }
    }

    pub(super) fn type_index(
        &self,
    ) -> &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a> {
        self.type_index.get_or_init(|| {
            terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
                &self.module.types.structural_types,
            )
        })
    }

    pub(super) fn known(&self, key: &Named) -> Option<usize> {
        self.entry_index.find(&self.entries, key)
    }

    fn push_entry(&mut self, key: Named, term: TermHandle) {
        let entry_index = self.entries.len();
        self.entries.push((key, term));
        self.entry_index.insert(&self.entries, entry_index);
    }

    fn find_sum_position(&self, record: StructuralTypeId) -> Option<usize> {
        self.sums.find_position(record)
    }

    fn find_sum(&self, record: StructuralTypeId) -> Option<&FiniteSum> {
        self.sums.get(record)
    }

    fn insert_sum(&mut self, sum: FiniteSum) {
        self.sums.insert(sum.record, sum);
    }

    fn find_product(&self, record: StructuralTypeId) -> Option<&Product> {
        self.products.get(record)
    }

    fn insert_product(&mut self, product: Product) {
        self.products.insert(product.record, product);
    }

    pub(super) fn entry(
        &mut self,
        key: Named,
        value_type: TermHandle,
    ) -> Result<TermHandle, &'static str> {
        if let Some(index) = self.known(&key) {
            let Term::Constant { declaration, .. } = self.arena.get(self.entries[index].1) else {
                return Err("a named signature entry has no declaration");
            };
            if !self
                .arena
                .structurally_equal(self.signature[declaration as usize].ty, value_type)
            {
                return Err("the same signature entry has two different types");
            }
            return Ok(self.entries[index].1);
        }
        self.declare(key, Declaration::assumption(0, value_type))
    }

    pub(super) fn declare(
        &mut self,
        key: Named,
        declaration: Declaration,
    ) -> Result<TermHandle, &'static str> {
        // Reject operations or laws missing from the shared Identity table
        // instead of declaring private copies per check.
        if let Some(suppliers) = &self.suppliers {
            match &key {
                Named::Operation(semantic_vocabulary::ClauseDeclaration::Source {
                    supplier: Some(supplier),
                    ..
                }) if suppliers.contains(supplier) => {
                    return Err("a trait operation that is not in the form's Identity table");
                }
                Named::Law(..) => {
                    return Err("a cited law that is not in the form's Identity table");
                }
                Named::Carrier(_)
                | Named::Input(_)
                | Named::BorrowedPlace(..)
                | Named::IndexedBorrow(_)
                | Named::Field(..)
                | Named::Scalar(_)
                | Named::Operation(_)
                | Named::CaseConstruction(..)
                | Named::CaseTest(..)
                | Named::Soundness(_)
                | Named::IntegerEquality(_)
                | Named::IntegerIdentity(_)
                | Named::IntegerReflexivity(_) => {}
            }
        }
        let index =
            u32::try_from(self.signature.len()).map_err(|_| "signature exceeds its index width")?;
        let term = self.arena.insert(Term::Constant {
            declaration: index,
            levels: vec![],
        });
        self.signature.push(declaration);
        self.push_entry(key, term);
        Ok(term)
    }

    /// Returns fields of a concrete record treated as a field product (including
    /// erased, atomic, bounded, view, reference, sum, and array fields). Quotients
    /// and restricted scalars stay opaque; ordinary records expose every field so
    /// unproved fields fail by name
    /// ([record identity](wiki/spec/proofs/contracts.md#record-identity-from-field-identities)).
    pub(super) fn product_fields(&self, record: StructuralTypeId) -> Option<Vec<Field>> {
        use terminal_psi::StructuralTypeShape;
        let declaration = self.type_index().find(record)?;
        if declaration.quotient_carrier.is_some() || declaration.scalar_restriction.is_some() {
            return None;
        }
        let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
            return None;
        };
        if fields.is_empty() {
            return None;
        }
        Some(
            fields
                .iter()
                .map(|field| Self::field(record, field))
                .collect(),
        )
    }

    fn field(record: StructuralTypeId, field: &terminal_psi::StructuralFieldDeclaration) -> Field {
        use terminal_psi::StructuralFieldType;
        let carrier = match &field.field_type {
            StructuralFieldType::Scalar(scalar) => {
                FieldCarrier::Clause(ClauseCarrier::Scalar(*scalar))
            }
            StructuralFieldType::IeeeFloat(format) => {
                FieldCarrier::Clause(ClauseCarrier::Scalar(ScalarType::IeeeFloat(*format)))
            }
            StructuralFieldType::BoundedInteger(integer) => FieldCarrier::Clause(
                ClauseCarrier::Scalar(ScalarType::Integer(integer.integer_type())),
            ),
            StructuralFieldType::RefinedScalar(refinement) => {
                FieldCarrier::Clause(ClauseCarrier::Scalar(refinement.carrier()))
            }
            StructuralFieldType::Structural(inner) => {
                FieldCarrier::Clause(ClauseCarrier::Structural(*inner))
            }
            StructuralFieldType::Atomic(scalar) => FieldCarrier::Atomic(*scalar),
            StructuralFieldType::AtomicBoundedInteger(integer) => {
                FieldCarrier::Atomic(ScalarType::Integer(integer.integer_type()))
            }
            StructuralFieldType::ByteSequence(_)
            | StructuralFieldType::PredicateByteSequence { .. } => {
                FieldCarrier::ByteSequence(record, field.id)
            }
            StructuralFieldType::Erased { type_identity, .. } => {
                FieldCarrier::Erased(*type_identity)
            }
        };
        Field {
            id: field.id,
            identity: field.identity,
            carrier,
        }
    }

    /// A sum's constructors take its declared payload carriers. A construction
    /// whose operands have other carriers (a generic payload read at its
    /// binder's carrier) stays an uninterpreted constructor, as before payload
    /// sums had kernel constructors, so the term it forms is well typed.
    fn payloads_fit(
        &mut self,
        record: StructuralTypeId,
        case: semantic_vocabulary::StructuralCaseId,
        arguments: &[ClauseCarrier],
    ) -> Result<bool, &'static str> {
        let Some(fields) = self
            .type_index()
            .find(record)
            .and_then(|declaration| declaration.shape.sum_members())
            .and_then(|(_, cases)| cases.iter().find(|known| known.id == case))
            .map(|known| {
                known
                    .fields
                    .iter()
                    .map(|field| Self::field(record, field).carrier)
                    .collect::<Vec<_>>()
            })
        else {
            return Ok(false);
        };
        if fields.len() != arguments.len() {
            return Ok(false);
        }
        for (field, &argument) in fields.into_iter().zip(arguments) {
            if self.field_carrier(field)? != self.carrier(argument)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn carrier(&mut self, carrier: ClauseCarrier) -> Result<TermHandle, &'static str> {
        self.field_carrier(FieldCarrier::Clause(carrier))
    }

    /// Records lower to field products and sums without common fields to nominal inductive types.
    pub(super) fn field_carrier(
        &mut self,
        carrier: FieldCarrier,
    ) -> Result<TermHandle, &'static str> {
        let key = Named::Carrier(carrier);
        if let Some(index) = self.known(&key) {
            return Ok(self.entries[index].1);
        }
        let universe = self
            .arena
            .insert(Term::Sort(Sort::Type(Level::Constant(0))));
        if matches!(
            carrier,
            FieldCarrier::Clause(ClauseCarrier::Scalar(scalar)) if scalar.is_boolean()
        ) {
            let two = self.arena.insert(Term::Two);
            return self.declare(key, Declaration::definition(0, universe, two));
        }
        let FieldCarrier::Clause(ClauseCarrier::Structural(record)) = carrier else {
            return self.entry(key, universe);
        };
        if let Some(cases) = self.type_index().find(record).and_then(|declaration| {
            let (common, cases) = declaration.shape.sum_members()?;
            (common.is_empty()
                && declaration.quotient_carrier.is_none()
                && declaration.scalar_restriction.is_none()
                && !cases.is_empty())
            .then_some(cases)
        }) {
            if self.declaring.contains(&record) {
                return Err("a structural type that contains itself by value");
            }
            self.declaring.push(record);
            let mut payloads = Vec::with_capacity(cases.len());
            for case in cases {
                let mut fields = Vec::with_capacity(case.fields.len());
                for field in &case.fields {
                    let carrier = Self::field(record, field).carrier;
                    fields.push(proof_admission::PlainField::Payload(
                        self.field_carrier(carrier)?,
                    ));
                }
                payloads.push(fields);
            }
            self.declaring.pop();
            let data = PlainData::new(payloads).ok_or("the sum has no constructors")?;
            let first = u32::try_from(self.signature.len())
                .map_err(|_| "sum declaration exceeds the signature")?;
            self.signature
                .extend(data.declarations(&mut self.arena, first));
            let value_type = self.arena.insert(Term::Constant {
                declaration: first,
                levels: Vec::new(),
            });
            self.push_entry(key, value_type);
            let terms = finite_sum::Sum::of(&mut self.arena, data, first, value_type);
            self.insert_sum(FiniteSum {
                record,
                cases: cases.iter().map(|case| case.id).collect(),
                terms,
            });
            return Ok(value_type);
        }
        let Some(fields) = self.product_fields(record) else {
            return self.entry(key, universe);
        };
        if self.declaring.contains(&record) {
            return Err("a record that contains itself");
        }
        self.declaring.push(record);
        let mut components = Vec::with_capacity(fields.len());
        for field in &fields {
            components.push(self.field_carrier(field.carrier)?);
        }
        self.declaring.pop();
        let body = self
            .arena
            .product_type(&components)
            .ok_or("a product of no fields")?;
        self.insert_product(Product { record, fields });
        self.declare(key, Declaration::definition(0, universe, body))
    }

    pub(super) fn product(
        &mut self,
        carrier: FieldCarrier,
    ) -> Result<Option<&Product>, &'static str> {
        let FieldCarrier::Clause(ClauseCarrier::Structural(record)) = carrier else {
            return Ok(None);
        };
        self.field_carrier(carrier)?;
        Ok(self.find_product(record))
    }

    /// The value at a field path of a record: a projection of the term of
    /// the whole record for each field on the path. A path through anything
    /// that is not a record of fields has no such term.
    pub(super) fn field_path(
        &mut self,
        mut term: TermHandle,
        mut carrier: ClauseCarrier,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<(TermHandle, ClauseCarrier), &'static str> {
        for segment in path {
            let CanonicalStructuralPathSegment::Field(field) = segment else {
                return Err("a path step other than a field has no kernel term");
            };
            let product = self
                .product(FieldCarrier::Clause(carrier))?
                .ok_or("a field of a value that is not the product of its fields")?;
            let count = product.fields.len();
            let position = product
                .fields
                .iter()
                .position(|known| known.id == *field)
                .ok_or("a field outside its record")?;
            let FieldCarrier::Clause(next_carrier) = product.fields[position].carrier else {
                return Err(
                    "internal compiler error: path step entered a field with no clause type",
                );
            };
            carrier = next_carrier;
            term = self.arena.tuple_component(term, position, count);
        }
        Ok((term, carrier))
    }

    /// Builds a term for an input at `written`: immutable records become tuples
    /// of their entry field values, law formals become bound variables, field
    /// paths project the root, and other inputs stay opaque.
    pub(super) fn input(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        written: ClauseCarrier,
        binders: &[LawInput],
    ) -> Result<TermHandle, &'static str> {
        let carrier = if path.is_empty() {
            written
        } else {
            let enclosing = self
                .machine
                .structural_place_type(root)
                .ok_or("an input whose root has no declared record")?;
            // A callback receiving a shared scalar borrow names the selected
            // storage. Projecting the record as a product would yield its contents.
            if binders.is_empty()
                && let ClauseCarrier::Structural(storage) = written
                && self.type_index().find(storage).is_some_and(|declaration| {
                    matches!(
                        declaration.shape,
                        terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                    )
                })
                && terminal_semantics::canonical_structural_path_tip(
                    self.type_index(),
                    enclosing,
                    path,
                )
                .is_some_and(|tip| tip.id == storage)
            {
                let value_type = self.carrier(written)?;
                return self.entry(Named::BorrowedPlace(root, path.to_vec()), value_type);
            }
            // Paths through sum cases, referents, or non-product roots cannot
            // project from a product tuple; rebuild directly at `written`.
            let pure_record_projection = path
                .iter()
                .all(|segment| matches!(segment, CanonicalStructuralPathSegment::Field(_)))
                && self
                    .product(FieldCarrier::Clause(ClauseCarrier::Structural(enclosing)))?
                    .is_some();
            if binders.is_empty() && !pure_record_projection {
                let value_type = self.carrier(written)?;
                if (self.product(FieldCarrier::Clause(written))?.is_some()
                    || matches!(written, ClauseCarrier::Structural(sum) if self.find_sum_position(sum).is_some()))
                    && let Some(contents) =
                        self.contents_of(root, &mut path.to_vec(), FieldCarrier::Clause(written))?
                {
                    return Ok(contents);
                }
                return self.entry(Named::Field(root, path.to_vec()), value_type);
            }
            ClauseCarrier::Structural(enclosing)
        };
        let value_type = self.carrier(carrier)?;
        let whole = if let Some(position) = binders
            .iter()
            .position(|known| *known == LawInput::Structural(root))
        {
            self.arena.insert(Term::Variable(
                u32::try_from(binders.len() - position - 1).map_err(|_| "too many law formals")?,
            ))
        } else if !binders.is_empty() {
            return Err("law names storage outside its telescope");
        } else if (self.product(FieldCarrier::Clause(carrier))?.is_some()
            || matches!(carrier, ClauseCarrier::Structural(sum) if self.find_sum_position(sum).is_some()))
            && let Some(contents) =
                self.contents_of(root, &mut Vec::new(), FieldCarrier::Clause(carrier))?
        {
            contents
        } else {
            self.entry(Named::Input(root), value_type)?
        };
        let (term, carrier) = self.field_path(whole, carrier, path)?;
        if carrier != written {
            return Err("Identity operand does not match its declared type");
        }
        Ok(term)
    }

    /// What the field at `path` beneath `root` held at the goal point, at
    /// `carrier`: the observed value of a scalar field, the tuple of a record
    /// of fields, and otherwise one opaque value of the field.
    pub(super) fn contents_of(
        &mut self,
        root: PlaceId,
        path: &mut Vec<CanonicalStructuralPathSegment>,
        carrier: FieldCarrier,
    ) -> Result<Option<TermHandle>, &'static str> {
        if let FieldCarrier::Clause(ClauseCarrier::Scalar(scalar)) = carrier {
            let entry = self
                .entry
                .as_deref_mut()
                .ok_or("an Identity table names no input")?;
            let Ok(held) = entry.field(
                semantic_vocabulary::ContentPlaceVersion::Current,
                root,
                path,
                scalar,
            ) else {
                let value_type = self.field_carrier(carrier)?;
                return self
                    .entry(Named::Field(root, path.clone()), value_type)
                    .map(Some);
            };
            let term = self.scalar(&held, &[])?;
            self.contents.push(held);
            return Ok(Some(term));
        }
        let value_type = self.field_carrier(carrier)?;
        if let FieldCarrier::Clause(ClauseCarrier::Structural(record)) = carrier
            && let Some(position) = self.find_sum_position(record)
        {
            let key = if path.is_empty() {
                Named::Input(root)
            } else {
                Named::Field(root, path.clone())
            };
            let sum = self.sums.get_at(position);
            let mut named = Vec::new();
            if let Some(entry) = self.entry.as_deref_mut() {
                for (position, &case) in sum.cases.iter().enumerate() {
                    match entry.case(
                        semantic_vocabulary::ContentPlaceVersion::Current,
                        root,
                        path,
                        case,
                    ) {
                        Ok(crate::CaseAnswer::Holds(true)) if sum.terms.arity(position) == 0 => {
                            return Ok(Some(sum.terms.constructor(position)));
                        }
                        Ok(crate::CaseAnswer::Named(id)) => {
                            named.push((id, sum.terms.tests[position]))
                        }
                        Ok(crate::CaseAnswer::Holds(_)) | Err(_) => {}
                    }
                }
            }
            let value = self.entry(key, value_type)?;
            for (id, test) in named {
                let tested = self.arena.apply_arguments(test, &[value]);
                if self.record_case_value(id, tested) {
                    self.contents
                        .push(ScalarTerm::value(id, ScalarType::UnsizedBoolean));
                }
            }
            return Ok(Some(value));
        }
        let Some(fields) = self.product(carrier)?.map(|product| product.fields.clone()) else {
            let value_type = self.field_carrier(carrier)?;
            return self
                .entry(Named::Field(root, path.clone()), value_type)
                .map(Some);
        };
        let mut components = Vec::with_capacity(fields.len());
        for field in fields {
            path.push(CanonicalStructuralPathSegment::Field(field.id));
            let component = self.contents_of(root, path, field.carrier)?;
            path.pop();
            let Some(component) = component else {
                return Ok(None);
            };
            components.push(component);
        }
        Ok(self.arena.tuple(&components))
    }

    /// The entry of an applied declaration, a function from `domains` to
    /// `result`.
    pub(super) fn operation(
        &mut self,
        declaration: ClauseDeclaration,
        result: TermHandle,
        domains: &[ClauseCarrier],
    ) -> Result<TermHandle, &'static str> {
        let mut function_type = result;
        for &carrier in domains.iter().rev() {
            let domain = self.carrier(carrier)?;
            function_type = self.arena.insert(Term::Pi {
                domain,
                codomain: function_type,
            });
        }
        self.entry(Named::Operation(declaration), function_type)
    }

    pub(super) fn application(
        &mut self,
        declaration: ClauseDeclaration,
        result: TermHandle,
        domains: &[ClauseCarrier],
        arguments: &[TermHandle],
    ) -> Result<TermHandle, &'static str> {
        let operation = self.operation(declaration, result, domains)?;
        Ok(self.arena.apply_arguments(operation, arguments))
    }

    pub(super) fn scalar(
        &mut self,
        term: &ScalarTerm,
        binders: &[LawInput],
    ) -> Result<TermHandle, &'static str> {
        let value_type = self.carrier(ClauseCarrier::Scalar(term.scalar_type()))?;
        match term {
            ScalarTerm::DeclarationApplication {
                declaration,
                arguments,
                ..
            } => {
                let mut terms = Vec::with_capacity(arguments.len());
                let mut domains = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    domains.push(ClauseCarrier::Scalar(argument.scalar_type()));
                    terms.push(self.scalar(argument, binders)?);
                }
                self.application(*declaration, value_type, &domains, &terms)
            }
            ScalarTerm::IntegerEqual {
                scalar_type,
                left,
                right,
            } if bridged_integer(*scalar_type, left, right) => {
                let left = self.scalar(left, binders)?;
                let right = self.scalar(right, binders)?;
                let equality = self.integer_equality(*scalar_type)?;
                let applied = self.arena.apply_arguments(equality, &[left, right]);
                let compared = (*scalar_type, left, right, applied);
                self.record_integer_comparison(compared);
                Ok(applied)
            }
            ScalarTerm::Value { id, .. } if !binders.is_empty() => {
                let position = binders
                    .iter()
                    .position(|binder| *binder == LawInput::Scalar(*id))
                    .ok_or("law scalar names a foreign input")?;
                Ok(self.arena.insert(Term::Variable(
                    u32::try_from(binders.len() - position - 1)
                        .map_err(|_| "too many law formals")?,
                )))
            }
            ScalarTerm::Boolean(value) => {
                Ok(self
                    .arena
                    .insert(if *value { Term::TwoOne } else { Term::TwoZero }))
            }
            ScalarTerm::BooleanNot { operand } => {
                let operand_term = self.scalar(operand, binders)?;
                Ok(self.case_two_not(operand_term))
            }
            ScalarTerm::BooleanEqual { left, right } => {
                let left_term = self.scalar(left, binders)?;
                let right_term = self.scalar(right, binders)?;
                let negated_right = self.case_two_not(right_term);
                let two = self.arena.insert(Term::Two);
                let motive = self.arena.insert(Term::Lambda {
                    domain: two,
                    body: two,
                });
                Ok(self.arena.insert(Term::CaseTwo {
                    motive,
                    zero_branch: negated_right,
                    one_branch: right_term,
                    scrutinee: left_term,
                }))
            }
            ScalarTerm::Value { id, scalar_type } if scalar_type.is_boolean() => {
                match self.unique_case_value(*id) {
                    CaseValueMatch::Unique(test) => Ok(test),
                    CaseValueMatch::None => self.entry(Named::Scalar(term.clone()), value_type),
                    CaseValueMatch::Ambiguous => {
                        Err("a Boolean observation names more than one sum case test")
                    }
                }
            }
            semantic_vocabulary::scalar_integer_literal!() | ScalarTerm::IeeeFloatLiteral(_) => {
                self.entry(Named::Scalar(term.clone()), value_type)
            }
            _ if binders.is_empty() => self.entry(Named::Scalar(term.clone()), value_type),
            ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::IeeeFloatBits { .. } => {
                Err("no whole-value mathematical input for this scalar operand")
            }
        }
    }

    fn case_two_not(&mut self, operand: TermHandle) -> TermHandle {
        let two = self.arena.insert(Term::Two);
        let motive = self.arena.insert(Term::Lambda {
            domain: two,
            body: two,
        });
        let zero_branch = self.arena.insert(Term::TwoOne);
        let one_branch = self.arena.insert(Term::TwoZero);
        self.arena.insert(Term::CaseTwo {
            motive,
            zero_branch,
            one_branch,
            scrutinee: operand,
        })
    }

    /// Builtin `==` at one computational integer type, as an operation of
    /// the signature.
    pub(super) fn integer_equality(
        &mut self,
        scalar_type: IntegerType,
    ) -> Result<TermHandle, &'static str> {
        let subject = self.carrier(ClauseCarrier::Scalar(ScalarType::Integer(scalar_type)))?;
        let boolean = self.carrier(ClauseCarrier::Scalar(ScalarType::UnsizedBoolean))?;
        let function = self.arena.insert(Term::Pi {
            domain: subject,
            codomain: boolean,
        });
        let function = self.arena.insert(Term::Pi {
            domain: subject,
            codomain: function,
        });
        self.entry(Named::IntegerEquality(scalar_type), function)
    }

    /// Evidence of each same-type identity and true comparison the bridge
    /// gives from what `context` and `citations` already prove
    /// ([same-type integer identity](wiki/spec/terminal-psi/integer_proof_evidence.md#same-type-integer-identity)):
    /// for every comparison a premise or the goal names, its true outcome
    /// at the same subject twice, and, where the premises prove it true at
    /// two subjects, their typed identity.
    pub(super) fn integer_bridges(
        &mut self,
        context: &Context,
        citations: &[TermHandle],
        budget: &mut Budget,
    ) -> Result<Vec<TermHandle>, &'static str> {
        let mut bridged = Vec::new();
        let mut bridged_slots: Vec<u32> = Vec::new();
        for (scalar_type, left, right, applied) in self.integer_comparisons.clone() {
            let reflexivity = self.integer_reflexivity(scalar_type)?;
            for subject in [left, right] {
                let evidence = self.arena.apply_arguments(reflexivity, &[subject]);
                record_unique_term_handle(&mut bridged, &mut bridged_slots, evidence);
            }
            let boolean = self.carrier(ClauseCarrier::Scalar(ScalarType::UnsizedBoolean))?;
            let truth = self.scalar(&ScalarTerm::Boolean(true), &[])?;
            let outcome = self.arena.insert(Term::Id {
                ty: boolean,
                left: applied,
                right: truth,
            });
            let Ok(proof) = prove(&mut self.arena, context, outcome, citations, 4_096, budget)
            else {
                continue;
            };
            let identity = self.integer_identity(scalar_type)?;
            let identity_term = self.arena.apply_arguments(identity, &[left, right, proof]);
            let entry_index = bridged.len();
            bridged.push(identity_term);
            sync_pushed_term_handle_slot(&bridged, &mut bridged_slots, identity_term, entry_index);
        }
        Ok(bridged)
    }

    fn record_case_value(&mut self, id: semantic_vocabulary::ValueId, tested: TermHandle) -> bool {
        let already_seen = if self.case_value_slots.is_empty() {
            self.case_values.iter().any(|&(seen, observation)| {
                seen == id && self.arena.structurally_equal(observation, tested)
            })
        } else {
            let mask = self.case_value_slots.len() - 1;
            let mut slot_position = decl_key_hash(&id) & mask;
            let mut matched = false;
            loop {
                let entry_slot = self.case_value_slots[slot_position];
                if entry_slot == EMPTY_DECL_SLOT {
                    break;
                }
                let (seen, observation) = self.case_values[entry_slot as usize];
                if seen == id && self.arena.structurally_equal(observation, tested) {
                    matched = true;
                    break;
                }
                slot_position = (slot_position + 1) & mask;
            }
            matched
        };
        if already_seen {
            return false;
        }
        let entry_index = self.case_values.len();
        self.case_values.push((id, tested));
        let count = self.case_values.len();
        if count <= RECORD_DECLARATION_INLINE_THRESHOLD {
            return true;
        }
        if self.case_value_slots.is_empty() {
            let capacity = count
                .saturating_mul(2)
                .max(RECORD_DECLARATION_INLINE_THRESHOLD * 2)
                .next_power_of_two();
            let mut slots = vec![EMPTY_DECL_SLOT; capacity];
            for (existing_index, &(existing_id, _)) in self.case_values.iter().enumerate() {
                place_decl_slot(&mut slots, decl_key_hash(&existing_id), existing_index);
            }
            self.case_value_slots = slots;
        } else if count.saturating_mul(4) >= self.case_value_slots.len().saturating_mul(3) {
            let capacity = self.case_value_slots.len().saturating_mul(2);
            let mut slots = vec![EMPTY_DECL_SLOT; capacity];
            for (existing_index, &(existing_id, _)) in self.case_values.iter().enumerate() {
                place_decl_slot(&mut slots, decl_key_hash(&existing_id), existing_index);
            }
            self.case_value_slots = slots;
        } else {
            place_decl_slot(&mut self.case_value_slots, decl_key_hash(&id), entry_index);
        }
        true
    }

    fn unique_case_value(&self, id: semantic_vocabulary::ValueId) -> CaseValueMatch {
        if self.case_value_slots.is_empty() {
            let mut observations = self.case_values.iter().filter(|(known, _)| *known == id);
            return match (observations.next(), observations.next()) {
                (Some(&(_, test)), None) => CaseValueMatch::Unique(test),
                (None, _) => CaseValueMatch::None,
                _ => CaseValueMatch::Ambiguous,
            };
        }
        let mask = self.case_value_slots.len() - 1;
        let mut slot_position = decl_key_hash(&id) & mask;
        let mut found = None;
        loop {
            let entry_slot = self.case_value_slots[slot_position];
            if entry_slot == EMPTY_DECL_SLOT {
                break;
            }
            let (known, test) = self.case_values[entry_slot as usize];
            if known == id {
                if found.is_some() {
                    return CaseValueMatch::Ambiguous;
                }
                found = Some(test);
            }
            slot_position = (slot_position + 1) & mask;
        }
        match found {
            Some(test) => CaseValueMatch::Unique(test),
            None => CaseValueMatch::None,
        }
    }

    fn record_integer_comparison(
        &mut self,
        compared: (IntegerType, TermHandle, TermHandle, TermHandle),
    ) {
        let target_hash = decl_key_hash(&compared);
        if self.integer_comparison_slots.is_empty() {
            if self.integer_comparisons.contains(&compared) {
                return;
            }
        } else {
            let mask = self.integer_comparison_slots.len() - 1;
            let mut slot_position = target_hash & mask;
            loop {
                let entry_slot = self.integer_comparison_slots[slot_position];
                if entry_slot == EMPTY_DECL_SLOT {
                    break;
                }
                if self.integer_comparisons[entry_slot as usize] == compared {
                    return;
                }
                slot_position = (slot_position + 1) & mask;
            }
        }
        let entry_index = self.integer_comparisons.len();
        self.integer_comparisons.push(compared);
        let count = self.integer_comparisons.len();
        if count <= RECORD_DECLARATION_INLINE_THRESHOLD {
            return;
        }
        if self.integer_comparison_slots.is_empty() {
            let capacity = count
                .saturating_mul(2)
                .max(RECORD_DECLARATION_INLINE_THRESHOLD * 2)
                .next_power_of_two();
            let mut slots = vec![EMPTY_DECL_SLOT; capacity];
            for (existing_index, existing) in self.integer_comparisons.iter().enumerate() {
                place_decl_slot(&mut slots, decl_key_hash(existing), existing_index);
            }
            self.integer_comparison_slots = slots;
        } else if count.saturating_mul(4) >= self.integer_comparison_slots.len().saturating_mul(3) {
            let capacity = self.integer_comparison_slots.len().saturating_mul(2);
            let mut slots = vec![EMPTY_DECL_SLOT; capacity];
            for (existing_index, existing) in self.integer_comparisons.iter().enumerate() {
                place_decl_slot(&mut slots, decl_key_hash(existing), existing_index);
            }
            self.integer_comparison_slots = slots;
        } else {
            place_decl_slot(&mut self.integer_comparison_slots, target_hash, entry_index);
        }
    }

    /// The bridge at each integer type a comparison names, declared before
    /// the signature is checked.
    pub(super) fn declare_integer_bridges(&mut self) -> Result<(), &'static str> {
        let mut types = self
            .integer_comparisons
            .iter()
            .map(|(scalar_type, ..)| *scalar_type)
            .collect::<Vec<_>>();
        types.dedup();
        for scalar_type in types {
            self.integer_identity(scalar_type)?;
            self.integer_reflexivity(scalar_type)?;
        }
        Ok(())
    }

    /// `Π x y : T. Id bool (x == y) true -> Id T x y`.
    pub(super) fn integer_identity(
        &mut self,
        scalar_type: IntegerType,
    ) -> Result<TermHandle, &'static str> {
        let subject = self.carrier(ClauseCarrier::Scalar(ScalarType::Integer(scalar_type)))?;
        let boolean = self.carrier(ClauseCarrier::Scalar(ScalarType::UnsizedBoolean))?;
        let equality = self.integer_equality(scalar_type)?;
        let truth = self.scalar(&ScalarTerm::Boolean(true), &[])?;
        // Under the binders `x` (1) and `y` (0), then the premise (0).
        let first_argument = self.arena.insert(Term::Variable(1));
        let second_argument = self.arena.insert(Term::Variable(0));
        let compared = self
            .arena
            .apply_arguments(equality, &[first_argument, second_argument]);
        let premise = self.arena.insert(Term::Id {
            ty: boolean,
            left: compared,
            right: truth,
        });
        let first_value = self.arena.insert(Term::Variable(2));
        let second_value = self.arena.insert(Term::Variable(1));
        let conclusion = self.arena.insert(Term::Id {
            ty: subject,
            left: first_value,
            right: second_value,
        });
        let implication = self.arena.insert(Term::Pi {
            domain: premise,
            codomain: conclusion,
        });
        let over_y = self.arena.insert(Term::Pi {
            domain: subject,
            codomain: implication,
        });
        let statement = self.arena.insert(Term::Pi {
            domain: subject,
            codomain: over_y,
        });
        self.entry(Named::IntegerIdentity(scalar_type), statement)
    }

    /// `Π x : T. Id bool (x == x) true`.
    pub(super) fn integer_reflexivity(
        &mut self,
        scalar_type: IntegerType,
    ) -> Result<TermHandle, &'static str> {
        let subject = self.carrier(ClauseCarrier::Scalar(ScalarType::Integer(scalar_type)))?;
        let boolean = self.carrier(ClauseCarrier::Scalar(ScalarType::UnsizedBoolean))?;
        let equality = self.integer_equality(scalar_type)?;
        let truth = self.scalar(&ScalarTerm::Boolean(true), &[])?;
        let subject_var = self.arena.insert(Term::Variable(0));
        let compared = self
            .arena
            .apply_arguments(equality, &[subject_var, subject_var]);
        let outcome = self.arena.insert(Term::Id {
            ty: boolean,
            left: compared,
            right: truth,
        });
        let statement = self.arena.insert(Term::Pi {
            domain: subject,
            codomain: outcome,
        });
        self.entry(Named::IntegerReflexivity(scalar_type), statement)
    }

    /// Builds `left = right` between two scalar terms as a kernel Identity.
    pub(super) fn scalar_identity(
        &mut self,
        left: &ScalarTerm,
        right: &ScalarTerm,
    ) -> Result<TermHandle, &'static str> {
        if !same_equality_scalar_type(left.scalar_type(), right.scalar_type()) {
            return Err("an equality between two scalar types");
        }
        let carrier = if left.scalar_type().is_boolean() {
            ScalarType::UnsizedBoolean
        } else {
            left.scalar_type()
        };
        let ty = self.carrier(ClauseCarrier::Scalar(carrier))?;
        let left = self.scalar(left, &[])?;
        let right = self.scalar(right, &[])?;
        Ok(self.arena.insert(Term::Id { ty, left, right }))
    }

    /// A closed law quantifies over its formals. An instantiated clause
    /// names the invocation inputs to which the storage analysis traced it.
    pub(super) fn identity(
        &mut self,
        clause: &ClauseIdentity,
        binders: &[LawInput],
    ) -> Result<TermHandle, &'static str> {
        clause
            .validate()
            .map_err(|_| "malformed declaration Identity")?;
        let mut terms = Vec::<TermHandle>::with_capacity(clause.values.len());
        for value in &clause.values {
            let ty = self.carrier(value.carrier)?;
            let term = match &value.operand {
                ClauseOperand::ProjectedInput(input) => {
                    let ClauseCarrier::Structural(storage) = value.carrier else {
                        return Err("indexed borrow has no structural carrier");
                    };
                    let root_type = self
                        .machine
                        .structural_place_type(input.root)
                        .ok_or("indexed borrow has no structural root")?;
                    if !binders.is_empty()
                        || terminal_semantics::indexed_borrowed_scalar_declaration(
                            self.type_index(),
                            root_type,
                            &input.path,
                        ) != Some(storage)
                    {
                        return Err("indexed borrow has no matching endpoint");
                    }
                    self.entry(Named::IndexedBorrow(input.clone()), ty)?
                }
                ClauseOperand::Input(input) => {
                    self.input(input.root(), input.path(), value.carrier, binders)?
                }
                ClauseOperand::Scalar(term) => self.scalar(term, binders)?,
                ClauseOperand::MathematicalApplication { .. } => {
                    return Err("mathematical machine outside its signature");
                }
                // A record built from its fields is the tuple of their terms,
                // so each field reads back as its component.
                ClauseOperand::Construction {
                    case: None,
                    arguments,
                } => {
                    let fields = self
                        .product(FieldCarrier::Clause(value.carrier))?
                        .ok_or("a construction of data that is not a record of fields")?
                        .fields
                        .clone();
                    if fields.len() != arguments.len()
                        || fields.iter().zip(arguments).any(|(field, &argument)| {
                            field.carrier
                                != FieldCarrier::Clause(clause.values[argument as usize].carrier)
                        })
                    {
                        return Err("a construction whose fields differ from its record's");
                    }
                    let components = arguments
                        .iter()
                        .map(|&argument| terms[argument as usize])
                        .collect::<Vec<_>>();
                    self.arena
                        .tuple(&components)
                        .ok_or("a construction of a record without fields")?
                }
                ClauseOperand::Construction {
                    case: Some(case),
                    arguments,
                } => {
                    let ClauseCarrier::Structural(record) = value.carrier else {
                        return Err("a case construction of data that is not a sum");
                    };
                    let carriers = arguments
                        .iter()
                        .map(|&argument| clause.values[argument as usize].carrier)
                        .collect::<Vec<_>>();
                    if self.find_sum_position(record).is_some()
                        && self.payloads_fit(record, *case, &carriers)?
                    {
                        let sum = self.find_sum(record).expect("the sum was found above");
                        let position = sum
                            .cases
                            .iter()
                            .position(|known| known == case)
                            .ok_or("a case outside its sum")?;
                        let constructor = sum.terms.constructor(position);
                        if arguments.len() != sum.terms.arity(position) as usize {
                            return Err("a case construction has the wrong number of fields");
                        }
                        let fields = arguments
                            .iter()
                            .map(|&argument| terms[argument as usize])
                            .collect::<Vec<_>>();
                        terms.push(self.arena.apply_arguments(constructor, &fields));
                        continue;
                    }
                    let mut function_type = ty;
                    for &argument in arguments.iter().rev() {
                        let domain = self.carrier(clause.values[argument as usize].carrier)?;
                        function_type = self.arena.insert(Term::Pi {
                            domain,
                            codomain: function_type,
                        });
                    }
                    let constructor =
                        self.entry(Named::CaseConstruction(record, *case), function_type)?;
                    let operands = arguments
                        .iter()
                        .map(|&argument| terms[argument as usize])
                        .collect::<Vec<_>>();
                    self.arena.apply_arguments(constructor, &operands)
                }
                ClauseOperand::CaseTest { case, subject } => {
                    let ClauseCarrier::Structural(record) =
                        clause.values[*subject as usize].carrier
                    else {
                        return Err("a case test of a value that is not a sum");
                    };
                    let domain = self.carrier(ClauseCarrier::Structural(record))?;
                    // The recursor observes only the constructor and ignores its fields.
                    if let Some(sum) = self.find_sum(record) {
                        let position = sum
                            .cases
                            .iter()
                            .position(|known| known == case)
                            .ok_or("a case outside its sum")?;
                        let test = sum.terms.tests[position];
                        terms.push(
                            self.arena
                                .apply_arguments(test, &[terms[*subject as usize]]),
                        );
                        continue;
                    }
                    let function_type = self.arena.insert(Term::Pi {
                        domain,
                        codomain: ty,
                    });
                    let test = self.entry(Named::CaseTest(record, *case), function_type)?;
                    self.arena
                        .apply_arguments(test, &[terms[*subject as usize]])
                }
                ClauseOperand::Application {
                    declaration,
                    arguments,
                } => {
                    let domains = arguments
                        .iter()
                        .map(|&arg| clause.values[arg as usize].carrier)
                        .collect::<Vec<_>>();
                    let operands = arguments
                        .iter()
                        .map(|&arg| terms[arg as usize])
                        .collect::<Vec<_>>();
                    self.application(*declaration, ty, &domains, &operands)?
                }
                ClauseOperand::Formal(formal)
                    if let Some(position) = binders
                        .iter()
                        .position(|binder| *binder == LawInput::Formal(*formal)) =>
                {
                    self.arena.insert(Term::Variable(
                        u32::try_from(binders.len() - position - 1)
                            .map_err(|_| "too many law formals")?,
                    ))
                }
                ClauseOperand::Formal(_)
                | ClauseOperand::FloatMeaning(_)
                | ClauseOperand::ByteContents(_) => {
                    return Err("no whole-value mathematical input for this clause operand");
                }
            };
            terms.push(term);
        }
        let ty = self.carrier(clause.values[clause.left as usize].carrier)?;
        Ok(self.arena.insert(Term::Id {
            ty,
            left: terms[clause.left as usize],
            right: terms[clause.right as usize],
        }))
    }

    pub(super) fn cite(
        &mut self,
        machine: MachineId,
        ordinal: u32,
        original: &ClauseIdentity,
        actual: &ClauseIdentity,
        contract: &call_contracts::PublicContract<'_>,
    ) -> Result<TermHandle, &'static str> {
        if original.left != actual.left
            || original.right != actual.right
            || original.values.len() != actual.values.len()
        {
            return Err("citation changed the law's endpoints or term table");
        }
        let call_contracts::ScalarParameters::Values(scalars) = contract.scalar_parameters else {
            return Err("law has no declaration identities for its scalar inputs");
        };
        // A law read inside a generic form also takes the form's const
        // parameters after its own formals. The law quantifies only over the
        // scalar formals its equality names, as its Identity table entry
        // does (`identity_tables::law` in stage 05).
        let binders: Vec<_> = contract
            .structural_parameters
            .iter()
            .map(|formal| LawInput::Structural(formal.place))
            .chain(
                scalars
                    .iter()
                    .filter(|formal| {
                        original.values.iter().any(|value| {
                            matches!(
                                &value.operand,
                                ClauseOperand::Scalar(ScalarTerm::Value { id, .. }) if *id == formal.id
                            )
                        })
                    })
                    .map(|formal| LawInput::Scalar(formal.id)),
            )
            .collect();
        let mut actuals = vec![None; binders.len()];
        for (formal, supplied) in original.values.iter().zip(&actual.values) {
            if formal.carrier != supplied.carrier {
                return Err("proof citation changed a type");
            }
            // The supplied value has the same term it has anywhere else in
            // this obligation, so a cited field is the projection the goal
            // names.
            let (binder, operand) = match (&formal.operand, &supplied.operand) {
                (ClauseOperand::Input(input), ClauseOperand::Input(actual))
                    if input.path().is_empty() =>
                {
                    let term = self.input(actual.root(), actual.path(), supplied.carrier, &[])?;
                    (LawInput::Structural(input.root()), term)
                }
                (
                    ClauseOperand::Scalar(ScalarTerm::Value { id, .. }),
                    ClauseOperand::Scalar(actual),
                ) => (LawInput::Scalar(*id), self.scalar(actual, &[])?),
                (left, right) if left == right => continue,
                _ => return Err("citation changed the selected law operation"),
            };
            let position = binders
                .iter()
                .position(|&known| known == binder)
                .ok_or("law has a foreign formal")?;
            let value_type = self.carrier(formal.carrier)?;
            if actuals[position]
                .replace((value_type, operand))
                .is_some_and(|previous| previous != (value_type, operand))
            {
                return Err("one formal received different values at a single citation");
            }
        }
        let mut statement = self.identity(original, &binders)?;
        let actuals: Vec<_> = actuals
            .into_iter()
            .collect::<Option<_>>()
            .ok_or("law needs a supplied term for each formal")?;
        for &(domain, _) in actuals.iter().rev() {
            statement = self.arena.insert(Term::Pi {
                domain,
                codomain: statement,
            });
        }
        let law = self.entry(Named::Law(machine, ordinal), statement)?;
        Ok(self.arena.apply_arguments(
            law,
            &actuals.iter().map(|&(_, term)| term).collect::<Vec<_>>(),
        ))
    }

    /// Declares quotient soundness `related → expected` for `row`, where
    /// `related` is the quotient relation on the representatives and `expected`
    /// is the Identity of their classes.
    pub(super) fn soundness(
        &mut self,
        row: usize,
        related: &ClauseIdentity,
        expected: TermHandle,
    ) -> Result<(TermHandle, TermHandle), &'static str> {
        let statement = self.identity(related, &[])?;
        let codomain = shift(&mut self.arena, expected, 0, 1);
        let soundness = self.arena.insert(Term::Pi {
            domain: statement,
            codomain,
        });
        let sound = self.entry(Named::Soundness(row), soundness)?;
        Ok((statement, sound))
    }

    /// Proves `left = right` at `carrier`. If no direct equality proves two
    /// records equal, rebuilds each side from its field projections and proves
    /// each field equal in turn.
    pub(super) fn prove_identity(
        &mut self,
        context: &Context,
        carrier: FieldCarrier,
        left: TermHandle,
        right: TermHandle,
        citations: &[TermHandle],
        licenses: Licenses<'_>,
        budget: &mut Budget,
    ) -> Result<TermHandle, Unproved> {
        let ty = self
            .field_carrier(carrier)
            .map_err(|_| SearchError::NoProof)?;
        let goal = self.arena.insert(Term::Id { ty, left, right });
        let definitions = Definitions::plain(context);
        let mut env = EqualitySearchEnv {
            arena: &mut self.arena,
            context,
            definitions: &definitions,
            conversion: budget,
        };
        let whole = prove_licensed(&mut env, goal, citations, licenses, 65_536);
        let Err(SearchError::NoProof) = whole else {
            return whole.map_err(Unproved::from);
        };
        if let FieldCarrier::Clause(ClauseCarrier::Structural(record)) = carrier
            && let Some(sum_position) = self.find_sum_position(record)
        {
            return self
                .sums
                .get_at(sum_position)
                .terms
                .prove_from_case_tests(&mut self.arena, context, left, right, citations, budget)
                .map_err(Unproved::from);
        }
        let Some(product) = self.product(carrier).map_err(|_| SearchError::NoProof)? else {
            return Err(SearchError::NoProof.into());
        };
        let fields = product.fields.clone();
        let count = fields.len();
        let mut lefts = Vec::with_capacity(count);
        let mut rights = Vec::with_capacity(count);
        for position in 0..count {
            lefts.push(self.arena.tuple_component(left, position, count));
            rights.push(self.arena.tuple_component(right, position, count));
        }
        let rebuilt = self.arena.tuple(&lefts).ok_or(SearchError::NoProof)?;
        // `rebuilt = rebuilt`, then one field at a time from its left
        // projection to its right one.
        let mut proof = self.arena.insert(Term::Refl { ty, value: rebuilt });
        let mut reached = lefts.clone();
        for (position, field) in fields.iter().enumerate() {
            let component = self
                .prove_identity(
                    context,
                    field.carrier,
                    lefts[position],
                    rights[position],
                    citations,
                    licenses,
                    budget,
                )
                .map_err(|mut unproved| {
                    unproved.field.push(field.identity);
                    unproved.field.rotate_right(1);
                    unproved
                })?;
            let component_type = self
                .field_carrier(field.carrier)
                .map_err(|_| SearchError::NoProof)?;
            // `rebuilt = (.., z, ..)` under `z` and its proof: the fields
            // before this one already at their right projections.
            let mut at = Vec::with_capacity(count);
            for (other, &term) in reached.iter().enumerate() {
                at.push(if other == position {
                    self.arena.insert(Term::Variable(1))
                } else {
                    shift(&mut self.arena, term, 0, 2)
                });
            }
            let target = self.arena.tuple(&at).ok_or(SearchError::NoProof)?;
            let conclusion = Term::Id {
                ty: shift(&mut self.arena, ty, 0, 2),
                left: shift(&mut self.arena, rebuilt, 0, 2),
                right: target,
            };
            let conclusion = self.arena.insert(conclusion);
            proof = Equality {
                carrier: component_type,
                from: lefts[position],
                to: rights[position],
                proof: component,
            }
            .eliminate(&mut self.arena, conclusion, proof);
            reached[position] = rights[position];
        }
        Ok(proof)
    }
}

enum CaseValueMatch {
    None,
    Unique(TermHandle),
    Ambiguous,
}

fn decl_key_hash<K: Hash>(key: &K) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(key) as usize
}

fn place_decl_slot(slots: &mut [u32], key_hash: usize, entry_index: usize) {
    let entry_slot = u32::try_from(entry_index).expect("declaration slot table exceeded u32 limit");
    assert!(
        entry_slot != EMPTY_DECL_SLOT,
        "declaration slot table exceeded u32 limit"
    );
    let mask = slots.len() - 1;
    let mut slot_position = key_hash & mask;
    while slots[slot_position] != EMPTY_DECL_SLOT {
        slot_position = (slot_position + 1) & mask;
    }
    slots[slot_position] = entry_slot;
}

fn sync_pushed_term_handle_slot(
    handles: &[TermHandle],
    slots: &mut Vec<u32>,
    pushed: TermHandle,
    entry_index: usize,
) {
    let count = handles.len();
    if count <= RECORD_DECLARATION_INLINE_THRESHOLD {
        return;
    }
    if slots.is_empty() {
        let capacity = count
            .saturating_mul(2)
            .max(RECORD_DECLARATION_INLINE_THRESHOLD * 2)
            .next_power_of_two();
        let mut next_slots = vec![EMPTY_DECL_SLOT; capacity];
        for (existing_index, existing) in handles.iter().enumerate() {
            place_decl_slot(&mut next_slots, decl_key_hash(existing), existing_index);
        }
        *slots = next_slots;
    } else if count.saturating_mul(4) >= slots.len().saturating_mul(3) {
        let capacity = slots.len().saturating_mul(2);
        let mut next_slots = vec![EMPTY_DECL_SLOT; capacity];
        for (existing_index, existing) in handles.iter().enumerate() {
            place_decl_slot(&mut next_slots, decl_key_hash(existing), existing_index);
        }
        *slots = next_slots;
    } else {
        place_decl_slot(slots, decl_key_hash(&pushed), entry_index);
    }
}

fn record_unique_term_handle(
    handles: &mut Vec<TermHandle>,
    slots: &mut Vec<u32>,
    handle: TermHandle,
) {
    if slots.is_empty() {
        if handles.contains(&handle) {
            return;
        }
    } else {
        let mask = slots.len() - 1;
        let mut slot_position = decl_key_hash(&handle) & mask;
        loop {
            let entry_slot = slots[slot_position];
            if entry_slot == EMPTY_DECL_SLOT {
                break;
            }
            if handles[entry_slot as usize] == handle {
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }
    let entry_index = handles.len();
    handles.push(handle);
    sync_pushed_term_handle_slot(handles, slots, handle, entry_index);
}

#[cfg(test)]
mod entry_index_tests {
    use super::*;

    #[test]
    fn named_entry_index_handles_collisions_and_growth() {
        let mut entries = Vec::new();
        let mut index = NamedEntryIndex::default();
        let mut arena = TermArena::default();

        for raw in 1u64..=48u64 {
            let key = Named::Law(MachineId::new(raw).expect("nonzero machine id"), raw as u32);
            let term = arena.insert(Term::Constant {
                declaration: raw as u32,
                levels: Vec::new(),
            });
            let forced_hash = if raw <= 8 {
                0xdead_beef_cafe_0001
            } else {
                hash_named_key(&key)
            };
            assert_eq!(index.find_with_hash(&entries, &key, forced_hash), None);
            let entry_index = entries.len();
            entries.push((key, term));
            index.insert_with_hash(entry_index, forced_hash);
        }

        assert!(index.buckets.len() >= 128);
        for raw in 1u64..=48u64 {
            let key = Named::Law(MachineId::new(raw).expect("nonzero machine id"), raw as u32);
            let forced_hash = if raw <= 8 {
                0xdead_beef_cafe_0001
            } else {
                hash_named_key(&key)
            };
            assert_eq!(
                index.find_with_hash(&entries, &key, forced_hash),
                Some((raw - 1) as usize)
            );
        }
        let missing = Named::Law(MachineId::new(999).expect("nonzero machine id"), 999);
        assert_eq!(
            index.find_with_hash(&entries, &missing, 0xdead_beef_cafe_0001),
            None
        );
    }

    #[test]
    fn record_declaration_table_handles_inline_overwrite_and_open_spill() {
        let mut table: RecordDeclarationTable<u64> = RecordDeclarationTable::default();
        for raw in (1u64..=16u64).rev() {
            let record = StructuralTypeId::new(raw).expect("nonzero structural type id");
            assert_eq!(table.get(record), None);
            table.insert(record, raw * 10);
        }
        assert!(table.slots.is_empty());
        let record_five = StructuralTypeId::new(5).expect("nonzero structural type id");
        table.insert(record_five, 555);
        assert_eq!(table.get(record_five), Some(&555));
        assert_eq!(table.entries.len(), 16);

        // Spill past the inline-16 threshold in descending ID order.
        for raw in (17u64..=36u64).rev() {
            let record = StructuralTypeId::new(raw).expect("nonzero structural type id");
            table.insert(record, raw * 10);
        }
        assert!(!table.slots.is_empty());
        let record_twenty = StructuralTypeId::new(20).expect("nonzero structural type id");
        table.insert(record_twenty, 2020);
        assert_eq!(table.entries.len(), 36);

        for raw in 1u64..=36u64 {
            let record = StructuralTypeId::new(raw).expect("nonzero structural type id");
            let expected = match raw {
                5 => 555,
                20 => 2020,
                other => other * 10,
            };
            let position = table.find_position(record).expect("record must exist");
            assert_eq!(*table.get_at(position), expected);
            assert_eq!(table.get(record), Some(&expected));
        }
        assert_eq!(
            table.get(StructuralTypeId::new(999).expect("nonzero structural type id")),
            None
        );
    }

    #[test]
    fn unique_term_handle_dedup_promotes_past_inline_threshold() {
        let mut arena = TermArena::default();
        let mut handles = Vec::new();
        let mut slots = Vec::new();
        let mut created = Vec::new();
        for declaration in 0..40u32 {
            let term = arena.insert(Term::Constant {
                declaration,
                levels: Vec::new(),
            });
            created.push(term);
            record_unique_term_handle(&mut handles, &mut slots, term);
        }
        assert!(!slots.is_empty());
        assert_eq!(handles.len(), 40);
        for &term in &created {
            record_unique_term_handle(&mut handles, &mut slots, term);
        }
        assert_eq!(handles, created);
    }
}
