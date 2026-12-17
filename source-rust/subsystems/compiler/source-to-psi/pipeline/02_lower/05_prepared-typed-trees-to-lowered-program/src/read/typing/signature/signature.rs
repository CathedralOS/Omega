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

use arena::IdTable;
use mathematical_kernel::{
    Declaration, GenericPlainData, GenericPlainField, IndexedCase, IndexedData, IndexedField,
    Level, PlainData, PlainField, Sort, Term, TermHandle, instantiate, shift,
};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ClauseCarrier, ClauseOperand, ClauseValue, IntegerMathTerm,
    IntegerValue, MachineId, Proposition, ScalarTerm, ScalarType, StructuralCaseId,
    StructuralCaseSubject, StructuralFieldId, StructuralTypeId,
};
use symbols::SymbolHandle;
use terminal_check_tables::mathematics::{
    Citation, DeclaredLaw, Evidence, FamilyLawCase, FunctionCases, IntegerPositions, Law, LawCase,
    LawProof, LawSplit, MathematicalSignature, OperandLicense, SignatureEntry, SignatureEntryKind,
    SplitSubject, operand_law,
};
use terminal_check_tables::{Checked, Construct, Refusal};

use crate::body::{
    AppliedHead, ArmGuard, Body, CallTarget, CaseSelector, Expression, ExpressionKind, Statement,
    Target, ValueType,
};
use crate::read::Program;
use crate::read::families::{
    EvidenceUse, FamilyDomain, FamilyRecord, FamilyTerm, FamilyTheorem, FamilyValue,
};

/// Trait requirement a mathematical machine satisfies, instantiated at the trait's type arguments.
pub(crate) struct Satisfaction {
    machine: MachineId,
    declaring_trait: SymbolHandle,
    requirement: SymbolHandle,
    scope: Vec<ValueType>,
    /// Optional `as` name. Different names for the same trait and type arguments
    /// form distinct conformances (`combine as Nand` vs `combine as And`), so
    /// laws proved for one do not apply to the other.
    group: Option<String>,
    ensures: Vec<Proposition>,
}

#[derive(Clone)]
enum Read {
    Unread,
    /// Currently being read; encountering it again is a cycle.
    Reading,
    Function(u32),
    /// Indices of the laws this machine states.
    Laws(Vec<u32>),
    /// Machine with no law; its body is inlined at each call site with arguments substituted.
    Cites {
        called: bool,
    },
    /// Checked quotient op; applying it adds its definition to `functions` (`lifted_function`).
    Lifted,
    Refused,
}

/// Binding for a local name, plus whether it came from a dispatched case field (for recursion).
#[derive(Clone, Copy)]
struct Bound {
    term: TermHandle,
    field: Option<u32>,
    /// With `field`, a function-valued field applied to this argument, giving its induction child.
    applied: Option<TermHandle>,
}

struct Scope<'s> {
    /// Substitution for each formal parameter, by position.
    slots: &'s [Option<Bound>],
    /// Maps each body slot to the formal it aliases (dispatches read subjects through locals).
    aliases: &'s [usize],
    /// Active dispatch: formal index, case index, and bound case fields.
    case: Option<(usize, usize, &'s [TermHandle])>,
    /// Enclosing machine and recursive result for each case field.
    recursion: Option<Recursion<'s>>,
    /// Number of fields bound by enclosing cases in a law (bound inside the law's formals).
    depth: u32,
    /// True when `case` is the recursion/induction dispatch; nested splits yield no hypotheses.
    induction: bool,
    /// Present when reading a body as a value term.
    value: Option<&'s Valuing<'s>>,
}

/// Structural recursion info: calls to this machine (or its mutual group) on a case field yield
/// the recursive result.
#[derive(Clone, Copy)]
struct Recursion<'s> {
    machine: MachineId,
    /// Index of the dispatched formal.
    subject: usize,
    /// Recursive result for each case field holding this data or another mutual block member.
    results: &'s [Option<TermHandle>],
    /// Mutual-recursion group: `(machine, block_member, dispatched_formal)`. Empty if non-mutual.
    group: &'s [(MachineId, u32, usize)],
    /// Block member index held by each case field.
    members: &'s [Option<u32>],
}

impl Recursion<'_> {
    /// Checks if `callee` is recursive here; returns its mutual member (if any) and formal index.
    fn calls(&self, callee: MachineId) -> Option<(Option<u32>, usize)> {
        if self.group.is_empty() {
            return (callee == self.machine).then_some((None, self.subject));
        }
        self.group
            .iter()
            .find(|(machine, ..)| *machine == callee)
            .map(|&(_, member, subject)| (Some(member), subject))
    }
}

/// Variable shift for machine parameters in `scope`: enclosing case-field depth in laws,
/// and 0 in value bodies (where `by_cases` binds them per branch).
fn callable_shift(scope: &Scope<'_>) -> u32 {
    if scope.value.is_some() {
        0
    } else {
        scope.depth
    }
}

/// Extra context for reading a body as a value term.
#[derive(Clone, Copy)]
struct Valuing<'s> {
    /// Machine being defined.
    owner: MachineId,
    /// Closed types of in-scope variables, outermost first (needed when lifting a dispatch).
    context: &'s [TermHandle],
    /// Closed return type.
    result: TermHandle,
    /// Self-call info for fuel-based recursion.
    fuel: Option<Fuel>,
    /// Machine premises in this scope.
    premises: &'s [TermHandle],
    /// Enclosing dispatch equations (`subject = case`) in this scope. Computed-value
    /// dispatches (e.g. `saturating_sub(b, a)`) replace the value with the case, so
    /// branches track those facts here for callee premises and descent checks.
    facts: &'s [TermHandle],
    /// Laws cited by bodies read so far.
    cited: &'s [Citation],
}

/// Fuel-based recursive self-call: invokes `step` (one unit less fuel) or returns `default`.
#[derive(Clone, Copy)]
struct Fuel {
    machine: MachineId,
    step: Option<TermHandle>,
    default: TermHandle,
    /// Set on the pass that checks each recursive call's descent (same across fuel cases).
    descent: Option<Descent>,
    /// Set when building the recursive equation: applies fuel definition `head` at the call's
    /// ranked argument (`position`).
    ranked: Option<(TermHandle, usize)>,
}

impl Fuel {
    /// Builds a recursive call term from `actuals` (machine parameters followed by value args).
    fn call(
        &self,
        arena: &mut mathematical_kernel::TermArena,
        actuals: &[TermHandle],
    ) -> TermHandle {
        if let Some((head, position)) = self.ranked {
            let mut operands = vec![actuals[position]];
            operands.extend_from_slice(actuals);
            return arena.apply_arguments(head, &operands);
        }
        match self.step {
            Some(step) => arena.apply_arguments(step, actuals),
            None => self.default,
        }
    }
}

/// Terms for one fuel step's guard in the body's scope.
#[derive(Clone, Copy)]
struct Guard {
    /// Signature entries for the ranked formal's data type and truncated subtraction.
    data: u32,
    order: u32,
    /// Closed result type.
    result: TermHandle,
    /// Caller's ranked formal and remaining fuel.
    ranked: TermHandle,
    rest: TermHandle,
    /// Definition at the remaining fuel, applied to all arguments.
    step: TermHandle,
    /// Total argument count: machine parameters plus formals.
    all: u32,
}

/// Citation context for a recursive call in a fuel equation (`Converter::equation`)
/// or a fuel-induction law (`Converter::within`).
#[derive(Clone, Copy)]
struct Unfolding {
    machine: MachineId,
    /// Position of the ranked formal and total formal count.
    measure: usize,
    formals: usize,
    /// Statement entries for the fuel bound (equations only) and order lemmas:
    /// `not_succ_le_zero`/`le_of_succ_le_succ` for equations,
    /// `not_lt_of_le_zero`/`le_of_lt_of_sub_between` for induction.
    bound: Option<u32>,
    exhausted: u32,
    step: u32,
    /// True in the successor case (`S p` for equations, `S k` with guard `w` for induction);
    /// false for zero.
    successor: bool,
}

/// Fuel-induction data for a law citing itself at a computed natural (`Converter::within`):
/// ranked data/subtraction entries, formal index, zero/successor scripts, and `sub_self`.
struct Within {
    data: u32,
    order: u32,
    measure: usize,
    zero: LawCase,
    successor: LawCase,
    sub_self: u32,
}

/// Order lemma cited by fuel-based laws: its core name and statement under `formals` naturals.
struct NaturalLemma<'l> {
    name: &'static str,
    formals: usize,
    premises: &'l [TermHandle],
    goal: TermHandle,
    /// Error message when the data type's order lacks this lemma.
    refused: &'static str,
}

/// Descent check for a computed-natural recursive call:
/// `saturating_sub(Succ(next), ranked) = Zero`
/// (`wiki/spec/language/termination.md`, "Computed recursive arguments in proofs").
#[derive(Clone, Copy)]
struct Descent {
    /// Index of the ranked formal.
    measure: usize,
    /// Caller's ranked formal in the body's scope.
    ranked: TermHandle,
    /// Signature entry of the ranked formal's data type.
    nat: u32,
}

/// Maps a quotient operation's formals to its representative operation (`Converter::lift_shape`).
struct LiftShape {
    /// Underlying operation on representatives.
    operation: MachineId,
    /// Type and signature entry for each quotient-class formal.
    formals: Vec<(TermHandle, u32)>,
    /// Type and signature entry for each representative parameter.
    parameters: Vec<(TermHandle, u32)>,
    /// Target parameter index for each formal when passed 1-to-1 unchanged.
    receives: Option<Vec<usize>>,
    /// Quotient `(base_type, relation)` for each parameter whose formal is a class.
    classes: Vec<Option<(u32, u32)>>,
    /// Result type and signature entry of the quotient operation.
    result: TermHandle,
    result_entry: u32,
    /// Quotient `(base_type, relation)` of the result, if it is a class.
    result_class: Option<(u32, u32)>,
    /// Signature entry of the representative operation's definition.
    defined: u32,
}

/// Context for the machine currently being defined.
struct Defining<'d> {
    id: MachineId,
    symbol: SymbolHandle,
    name: &'d str,
    formals: &'d [(TermHandle, u32)],
    /// Types of generic machine parameters, bound before formals.
    callables: &'d [TermHandle],
    result: TermHandle,
    premises: &'d [TermHandle],
}

#[derive(Clone, Copy)]
struct HeldPremise {
    ty: TermHandle,
    /// Present in definitions or theorems that can use the proof as a value.
    proof: Option<TermHandle>,
}

struct SignatureBuilder<'p, Source> {
    type_parameters: Vec<Option<u32>>,
    program: Source,
    bodies: &'p IdTable<MachineId, Body>,
    satisfactions: &'p [Satisfaction],
    /// Sorted `((arena_index, generation), earliest MachineId)` lookup over `program.symbols`.
    symbol_to_machine: Vec<((u32, u32), MachineId)>,
    /// Sorted `((arena_index, generation), earliest MachineId)` lookup over `entered_machine(symbol)`.
    entered_to_machine: Vec<((u32, u32), MachineId)>,
    signature: MathematicalSignature,
    named_definitions: Vec<Read>,
    named_machine_families: Vec<(MachineId, u32)>,
    /// Declared data records and their signature entries, in declaration order.
    data: Vec<(StructuralTypeId, u32)>,
    /// Signature entry of `bool`, added when a machine uses a Boolean formal or result.
    boolean: Option<u32>,
    /// Mathematical function fields declared in this signature.
    function_types: Vec<(semantic_vocabulary::CallableContractId, u32)>,
    /// Read state of each machine as a law or citation-only helper.
    machines: IdTable<MachineId, Read>,
    /// Read state of each value-returning machine (machines with value and law appear in both).
    functions: IdTable<MachineId, Read>,
    /// Fuel-recursive machines: `(machine, fuel_def_entry, fuel_data_entry, ranked_formal)`.
    fueled: Vec<(MachineId, u32, u32, u32)>,
    /// Fuel-recursive machines and their recursive-equation entries (auto-cited by callers).
    equations: Vec<(MachineId, u32)>,
    /// Active unfolding context while reading a machine's recursive-equation script.
    unfolding: Option<Unfolding>,
    /// Fuel-induction data set by `script` when a law cites itself at a computed natural.
    within: Option<Within>,
    /// Active machine and `result` substitution while reading a law's fuel induction.
    result_as: Option<(MachineId, TermHandle)>,
    /// Generic machine parameters in scope as bound variables under the machine's formals.
    callable_scope: Vec<(SymbolHandle, TermHandle)>,
    /// Variables bound by universal propositions (`Proposition::Universal`), keyed by place.
    bound_values: Vec<(semantic_vocabulary::PlaceId, TermHandle)>,
    /// Premises of each generic machine under its parameters and formals (checked at calls).
    generic_premises: Vec<(MachineId, Vec<TermHandle>)>,
    /// Premises read so far for the current machine, available to justify calls in later clauses.
    held: Vec<HeldPremise>,
    witness_functions: Vec<MachineId>,
    /// Theorem laws sealed as pointwise: `(original_entry, pointwise_entry)` for callers to cite.
    pointwise_laws: Vec<(u32, u32)>,
    /// True while building a callee's premises at call args (their own calls checked at decl).
    stating_premises: bool,
    /// Integer theory, declared when the program uses value-indexed data.
    integers: Option<proof_admission::SourceIntegerTheory>,
    /// Value-indexed data declarations, in declaration order.
    families: Vec<FamilyDeclared>,
    /// Generic data declarations: `(symbol, inductive_entry, fields)`.
    generic: Vec<(SymbolHandle, u32, GenericPlainData)>,
    /// Record type formers read from a mathematical definition, with an empty entry during construction.
    named_records: Vec<(SymbolHandle, Option<u32>)>,
    /// Data records currently being declared, outermost first.
    declaring: Vec<StructuralTypeId>,
    /// Lazy-synced owner-bucket index over `signature.laws` for O(owner_laws) obligation lookup.
    owner_law_buckets: OwnerLawBucketIndex,
}

impl<'p, Source> SignatureBuilder<'p, Source> {
    fn new(program: Source, bodies: &'p IdTable<MachineId, Body>) -> Self {
        Self {
            program,
            bodies,
            satisfactions: &[],
            symbol_to_machine: Vec::new(),
            entered_to_machine: Vec::new(),
            named_definitions: Vec::new(),
            named_machine_families: Vec::new(),
            signature: MathematicalSignature::default(),
            type_parameters: Vec::new(),
            data: Vec::new(),
            boolean: None,
            function_types: Default::default(),
            machines: IdTable::default(),
            functions: IdTable::default(),
            fueled: Vec::new(),
            equations: Vec::new(),
            unfolding: None,
            within: None,
            result_as: None,
            callable_scope: Vec::new(),
            bound_values: Vec::new(),
            generic_premises: Vec::new(),
            held: Vec::new(),
            witness_functions: Vec::new(),
            pointwise_laws: Vec::new(),
            stating_premises: false,
            integers: None,
            families: Vec::new(),
            generic: Vec::new(),
            named_records: Vec::new(),
            declaring: Vec::new(),
            owner_law_buckets: OwnerLawBucketIndex::default(),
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
        let bodies = IdTable::default();
        let mut builder = SignatureBuilder::new(self, &bodies);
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

const OWNER_LAW_INLINE_THRESHOLD: usize = 16;

fn symbol_pair_hash(key: (u32, u32)) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(key) as usize
}

const EMPTY_SLOT: u32 = u32::MAX;

#[derive(Default)]
struct OwnerLawBucketIndex {
    indexed_law_count: usize,
    buckets: Vec<((u32, u32), u32)>,
    slots: Vec<u32>,
    next_in_bucket: Vec<u32>,
}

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

/// Resolves slot-to-slot aliases in `body` and returns the remaining statements.
fn spine(body: &Body) -> (Vec<usize>, Vec<&Statement>) {
    let mut aliases: Vec<usize> = (0..body.slots.len()).collect();
    let mut statements = Vec::with_capacity(body.statements.len());
    for statement in &body.statements {
        match statement {
            Statement::Bind { slot, value }
                if matches!(value.kind, ExpressionKind::Slot(source) if source < aliases.len())
                    && *slot < aliases.len() =>
            {
                let ExpressionKind::Slot(source) = value.kind else {
                    unreachable!("matched above")
                };
                aliases[*slot] = aliases[source];
            }
            other => statements.push(other),
        }
    }
    (aliases, statements)
}

fn index(id: MachineId, length: usize) -> Checked<u32> {
    u32::try_from(length)
        .map_err(|_| foreign_signature(id, "mathematical signature index overflow"))
}

#[inline]
fn symbol_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

fn finalize_machine_index(rows: &mut Vec<((u32, u32), MachineId)>) {
    if rows.len() > 1 {
        rows.sort_unstable_by_key(|&(key, machine)| (key, machine));
        rows.dedup_by_key(|row| row.0);
    }
}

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
