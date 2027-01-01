// Hash-consed proposition arena for one machine's knowledge rows. Every
// `semantic_vocabulary::Proposition` interned here is flattened into compact
// `Node` rows referencing child `PropId`s, `TermId`s (`scalar`), erased math
// and identity operands (`operands`), and deduplicated slices (`arena`).
// Calling `share_body` freezes all body-phase arenas behind `Arc` so later
// contract/join phases append after the same prefix with stable `PropId`s and
// zero body cloning.
//
// Each interned node also records its sorted, deduplicated `ValueId` and
// `StructuralCaseSubject` dependencies in the parallel `inputs` column
// (`SharedColumn<((Span, Span, bool), terminal_psi::PropositionFeatures)>`)
// bottom-up on first insertion. Compound propositions reuse or merge their
// children's slices instead of re-walking deep trees on every query. The methods
// `intern_ref`, `lookup_existing` and `get` recurse inline up to `INLINE_RECURSION_DEPTH` (32)
// and switch to a cold heap-backed `postorder` loop on deeper trees so
// pathological formulas cannot overflow the Rust call stack.

// Scope boundary: this arena only stores machine-local knowledge propositions.
// Source contracts and proof evidence still cross module boundaries as owned
// `semantic_vocabulary::Proposition` values, reconstructed on demand by `get`
// or `conjuncts`.
mod arena;
mod operands;
mod scalar;

use self::arena::{INLINE_RECURSION_DEPTH, Rows, SharedColumn, Slices, Span, postorder};
use self::operands::{Identities, Mathematics};
use self::scalar::Terms;
pub use self::scalar::{ScalarTermView, TermId};
use ::arena::FlatFnvMap;
use numerics::float_projection::FloatProjectionContractIdentity;
use numerics::float_semantics::FloatSemanticContractIdentity;
use semantic_vocabulary::{
    ContentConservation, FloatIntegerConversion, IeeeFloatComparisonKind, IeeeFloatFormat,
    IeeeFloatStructuralField, IntegerType, PlaceId, Proposition, PropositionId, StructuralCaseId,
    StructuralCaseSubject, StructuralTypeId, ValueId,
};
use std::sync::Arc;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct PropId(u32);

impl PropId {
    pub fn offset(self) -> usize {
        self.0 as usize
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Truth,
    Falsehood,
    CpuSupports(language_core::cpu_features::CpuFeature),
    Atom(PropositionId),
    Equal(TermId, TermId),
    LessThan(TermId, TermId),
    LessOrEqual(TermId, TermId),
    MathEqual(u32, u32),
    MathLessThan(u32, u32),
    MathLessOrEqual(u32, u32),
    FloatFields(IeeeFloatComparisonKind, IeeeFloatFormat, u32, u32),
    FloatScalars(IeeeFloatComparisonKind, IeeeFloatFormat, TermId, TermId),
    Case(u32, StructuralCaseId),
    Conjunction(Span),
    Disjunction(Span),
    Implication(PropId, PropId),
    Content(u32),
    Conversion(u32),
    FloatIntegerExact(u32),
    IntegerFloatExact(TermId, IeeeFloatFormat),
    Identity(u32),
    IsMere(PropId),
    Squash(PropId),
    Boxed(PropId),
    Universal(u32),
    PortWritten(TermId, TermId),
    ModelSpecificWritten(TermId, TermId),
}

const _: () = assert!(std::mem::size_of::<Node>() <= 16 && !std::mem::needs_drop::<Node>());

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct MathTermId(u32);
impl MathTermId {
    pub fn offset(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FactView<'a> {
    Truth,
    Falsehood,
    CpuSupports(language_core::cpu_features::CpuFeature),
    Atom(PropositionId),
    Equal(TermId, TermId),
    LessThan(TermId, TermId),
    LessOrEqual(TermId, TermId),
    MathEqual(MathTermId, MathTermId),
    MathLessThan(MathTermId, MathTermId),
    MathLessOrEqual(MathTermId, MathTermId),
    Conjunction(&'a [PropId]),
    Disjunction(&'a [PropId]),
    Implication(PropId, PropId),
    Case {
        subject_row: u32,
        case: StructuralCaseId,
    },
    Other,
}

impl<'a> FactView<'a> {
    pub fn conjunction(self) -> Option<&'a [PropId]> {
        if let Self::Conjunction(parts) = self {
            Some(parts)
        } else {
            None
        }
    }
    pub fn equality(self) -> Option<(TermId, TermId)> {
        if let Self::Equal(left, right) = self {
            Some((left, right))
        } else {
            None
        }
    }
    pub fn strict_order(self) -> Option<(TermId, TermId)> {
        if let Self::LessThan(left, right) = self {
            Some((left, right))
        } else {
            None
        }
    }
}

type Conversion = (
    TermId,
    TermId,
    FloatProjectionContractIdentity,
    FloatSemanticContractIdentity,
);

/// Lowering needs no proposition columns until a machine is checked. Empty
/// arenas hold `None` (zero heap allocation and zero shared refcount traffic),
/// allocating `PropositionColumns` lazily on first write. A frozen body retains
/// its shared prefix when a later proof adds phase rows.
#[derive(Debug, Clone, Default)]
pub struct MachinePropositions {
    columns: Option<Arc<PropositionColumns>>,
}

const _: () = assert!(std::mem::size_of::<MachinePropositions>() == 8);

impl std::hash::Hash for MachinePropositions {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match &self.columns {
            Some(columns) => columns.hash(state),
            None => PropositionColumns::hash_empty(state),
        }
    }
}

#[derive(Debug, Clone, Default)]
struct ColdPropositionColumns {
    input_case_subjects: Slices<u32>, // Sorted, deduplicated `subjects` row IDs addressed by `inputs`.
    math: Mathematics,
    identities: Identities,
    subjects: Rows<StructuralCaseSubject>,
    float_fields: Rows<IeeeFloatStructuralField>,
    contents: Rows<ContentConservation>,
    conversions: Rows<Conversion>,
    float_int_exacts: Rows<(TermId, IntegerType)>,
    universals: Rows<(StructuralTypeId, PlaceId, PropId)>,
}

impl ColdPropositionColumns {
    fn share_body(&mut self) {
        self.input_case_subjects.share_body();
        self.math.share_body();
        self.identities.share_body();
        self.subjects.share_body();
        self.float_fields.share_body();
        self.contents.share_body();
        self.conversions.share_body();
        self.float_int_exacts.share_body();
        self.universals.share_body();
    }

    fn is_body_packed(&self) -> bool {
        self.input_case_subjects.is_body_packed()
            && self.math.is_body_packed()
            && self.identities.is_body_packed()
            && self.subjects.is_body_packed()
            && self.float_fields.is_body_packed()
            && self.contents.is_body_packed()
            && self.conversions.is_body_packed()
            && self.float_int_exacts.is_body_packed()
            && self.universals.is_body_packed()
    }
}

#[derive(Debug, Clone, Default)]
struct PropositionColumns {
    rows: Rows<Node>,
    // Dense per-node value and case-subject dependencies computed bottom-up
    // once when a node is first interned, so compound propositions reuse their
    // children's slices. The bool tracks whether dependency tracking saw every
    // operand (false for opaque forms like `Atom`, `CpuSupports`,
    // `IeeeFloatComparison`, `ContentConservation`, or structural reads).
    inputs: SharedColumn<((Span, Span, bool), terminal_psi::PropositionFeatures)>, // Parallel to `rows`; pushed whenever `rows.intern` allocates a new ID.
    input_values: Slices<ValueId>, // Sorted, deduplicated `ValueId` slices addressed by `inputs`.
    members: Slices<PropId>,       // Child lists for `Node::Conjunction` and `Node::Disjunction`.
    terms: Terms,
    cold: Option<Box<ColdPropositionColumns>>,
}

const _: () = assert!(std::mem::size_of::<PropositionColumns>() <= 256);

impl std::hash::Hash for PropositionColumns {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.rows.hash(state);
        self.inputs.hash(state);
        self.input_values.hash(state);
        self.members.hash(state);
        self.terms.hash(state);
        if let Some(cold) = &self.cold {
            cold.input_case_subjects.hash(state);
            cold.math.hash(state);
            cold.identities.hash(state);
            cold.subjects.hash(state);
            cold.float_fields.hash(state);
            cold.contents.hash(state);
            cold.conversions.hash(state);
            cold.float_int_exacts.hash(state);
            cold.universals.hash(state);
        } else {
            // 1 input_case_subjects + 1 math + 6 identities + 6 cold Rows = 14 empty arenas.
            for _ in 0..14 {
                0usize.hash(state);
            }
        }
    }
}

impl PropositionColumns {
    fn hash_empty<H: std::hash::Hasher>(state: &mut H) {
        use std::hash::Hash as _;
        // 4 hot arenas (rows, inputs, input_values, members) + Terms + 14 cold arenas.
        for _ in 0..4 {
            0usize.hash(state);
        }
        Terms::hash_empty(state);
        for _ in 0..14 {
            0usize.hash(state);
        }
    }

    fn is_body_packed(&self) -> bool {
        self.rows.is_body_packed()
            && self.inputs.is_body_packed()
            && self.input_values.is_body_packed()
            && self.members.is_body_packed()
            && self.terms.is_body_packed()
            && self
                .cold
                .as_deref()
                .is_none_or(ColdPropositionColumns::is_body_packed)
    }

    fn pack_wave(columns_list: &mut [&mut Self]) {
        if columns_list.iter().all(|columns| columns.is_body_packed()) {
            return;
        }
        Rows::pack_wave(columns_list.iter_mut().map(|c| &mut c.rows));
        SharedColumn::pack_wave(columns_list.iter_mut().map(|c| &mut c.inputs));
        Slices::pack_wave(columns_list.iter_mut().map(|c| &mut c.input_values));
        Slices::pack_wave(columns_list.iter_mut().map(|c| &mut c.members));
        let mut terms: Vec<&mut Terms> = columns_list.iter_mut().map(|c| &mut c.terms).collect();
        Terms::pack_wave(&mut terms);

        let mut cold_list: Vec<&mut ColdPropositionColumns> = columns_list
            .iter_mut()
            .filter_map(|c| c.cold.as_deref_mut())
            .collect();
        if cold_list.is_empty() || cold_list.iter().all(|c| c.is_body_packed()) {
            return;
        }
        Slices::pack_wave(cold_list.iter_mut().map(|c| &mut c.input_case_subjects));
        Mathematics::pack_wave(cold_list.iter_mut().map(|c| &mut c.math));
        let mut identities: Vec<&mut Identities> =
            cold_list.iter_mut().map(|c| &mut c.identities).collect();
        Identities::pack_wave(&mut identities);
        Rows::pack_wave(cold_list.iter_mut().map(|c| &mut c.subjects));
        Rows::pack_wave(cold_list.iter_mut().map(|c| &mut c.float_fields));
        Rows::pack_wave(cold_list.iter_mut().map(|c| &mut c.contents));
        Rows::pack_wave(cold_list.iter_mut().map(|c| &mut c.conversions));
        Rows::pack_wave(cold_list.iter_mut().map(|c| &mut c.float_int_exacts));
        Rows::pack_wave(cold_list.iter_mut().map(|c| &mut c.universals));
    }
}

impl MachinePropositions {
    pub fn is_empty(&self) -> bool {
        self.columns
            .as_deref()
            .is_none_or(|columns| columns.rows.len() == 0)
    }

    pub fn is_packed(&self) -> bool {
        self.columns
            .as_deref()
            .is_none_or(PropositionColumns::is_body_packed)
    }

    /// Wave-packs frozen body columns across a wave of `MachinePropositions`
    /// into shared wave slabs while preserving `Arc` sharing between clones.
    pub fn pack_wave<'a>(tables: impl Iterator<Item = &'a mut Self>) {
        let mut tables: Vec<&'a mut Self> = tables.collect();
        if tables.iter().all(|table| table.is_packed()) {
            return;
        }
        let mut seen: FlatFnvMap<usize, usize> = FlatFnvMap::default();
        let mut duplicates: Vec<(usize, usize)> = Vec::new();
        let mut leader_indices: Vec<usize> = Vec::new();

        for (index, table) in tables.iter_mut().enumerate() {
            let Some(columns) = &table.columns else {
                continue;
            };
            if columns.rows.len() == 0 {
                table.columns = None;
                continue;
            }
            if columns.is_body_packed() {
                continue;
            }
            let ptr = Arc::as_ptr(columns) as usize;
            if let Some(&leader) = seen.get(ptr) {
                duplicates.push((index, leader));
                continue;
            }
            if Arc::strong_count(columns) > 1 {
                seen.insert(ptr, index);
            }
            leader_indices.push(index);
        }

        if leader_indices.is_empty() {
            return;
        }
        let mut owned_columns: Vec<PropositionColumns> = Vec::with_capacity(leader_indices.len());
        for &leader in &leader_indices {
            let arc = tables[leader].columns.take().expect("leader has columns");
            let owned = match Arc::try_unwrap(arc) {
                Ok(owned) => owned,
                Err(still_shared) => (*still_shared).clone(),
            };
            owned_columns.push(owned);
        }
        let mut refs: Vec<&mut PropositionColumns> = owned_columns.iter_mut().collect();
        PropositionColumns::pack_wave(&mut refs);
        for (leader, packed) in leader_indices.into_iter().zip(owned_columns) {
            tables[leader].columns = Some(Arc::new(packed));
        }
        for (dup_index, leader) in duplicates {
            tables[dup_index].columns = tables[leader].columns.clone();
        }
    }

    pub fn share_body(&mut self) {
        let Some(columns_arc) = &mut self.columns else {
            return;
        };
        if columns_arc.rows.len() == 0 {
            self.columns = None;
            return;
        }
        let columns = Arc::make_mut(columns_arc);
        columns.rows.share_body();
        columns.inputs.share_body();
        columns.input_values.share_body();
        columns.members.share_body();
        columns.terms.share_body();
        if let Some(cold) = &mut columns.cold {
            cold.share_body();
        }
    }

    pub fn intern(&mut self, value: Proposition) -> PropId {
        self.intern_ref(&value)
    }

    pub fn intern_ref(&mut self, value: &Proposition) -> PropId {
        let columns = Arc::make_mut(
            self.columns
                .get_or_insert_with(|| Arc::new(PropositionColumns::default())),
        );
        columns.intern_bounded(
            value,
            INLINE_RECURSION_DEPTH,
            &mut Vec::new(),
            &mut Vec::new(),
        )
    }
}

impl PropositionColumns {
    fn append_children<'a>(term: &'a Proposition, work: &mut Vec<&'a Proposition>) {
        use Proposition as P;
        match term {
            P::Conjunction(parts) | P::Disjunction(parts) => work.extend(parts),
            P::Implication {
                premise,
                conclusion,
            } => work.extend([premise.as_ref(), conclusion.as_ref()]),
            P::IsMere(inner)
            | P::Squash(inner)
            | P::Boxed(inner)
            | P::Universal { body: inner, .. } => work.push(inner),
            P::Truth
            | P::Falsehood
            | P::Atom(_)
            | P::CpuSupports(_)
            | P::Equal(..)
            | P::LessThan(..)
            | P::LessOrEqual(..)
            | P::IntegerMathEqual(..)
            | P::IntegerMathLessThan(..)
            | P::IntegerMathLessOrEqual(..)
            | P::IeeeFloatComparison { .. }
            | P::ScalarIeeeFloatComparison { .. }
            | P::StructuralCaseMembership { .. }
            | P::ContentConservation(_)
            | P::FloatIntegerConversion(_)
            | P::IeeeFloatIntegerExact { .. }
            | P::IntegerIeeeFloatExact { .. }
            | P::DeclarationIdentity(_)
            | P::PortWritten { .. }
            | P::ModelSpecificWritten { .. } => {}
        }
    }

    fn combine_child_inputs(
        &mut self,
        parts: &[PropId],
        value_scratch: &mut Vec<ValueId>,
        case_scratch: &mut Vec<u32>,
    ) -> (Span, Span, bool) {
        if parts.is_empty() {
            return (Span::EMPTY, Span::EMPTY, true);
        }
        if let [only] = parts {
            return self
                .inputs
                .get(only.0)
                .expect("child proposition interned before parent")
                .0;
        }
        let mut complete = true;
        let mut single_value_span: Option<Span> = None;
        let mut needs_value_merge = false;
        let mut single_case_span: Option<Span> = None;
        let mut needs_case_merge = false;
        for &child in parts {
            let (value_span, case_span, child_complete) = self
                .inputs
                .get(child.0)
                .expect("child proposition interned before parent")
                .0;
            complete &= child_complete;
            if !value_span.is_empty() {
                match single_value_span {
                    None => single_value_span = Some(value_span),
                    Some(existing) if existing == value_span => {}
                    Some(_) => needs_value_merge = true,
                }
            }
            if !case_span.is_empty() {
                match single_case_span {
                    None => single_case_span = Some(case_span),
                    Some(existing) if existing == case_span => {}
                    Some(_) => needs_case_merge = true,
                }
            }
        }
        let value_span = if !needs_value_merge {
            single_value_span.unwrap_or(Span::EMPTY)
        } else {
            value_scratch.clear();
            for &child in parts {
                let (span, _, _) = self
                    .inputs
                    .get(child.0)
                    .expect("child proposition interned before parent")
                    .0;
                if !span.is_empty() {
                    value_scratch.extend_from_slice(self.input_values.get(span));
                }
            }
            value_scratch.sort_unstable();
            value_scratch.dedup();
            self.input_values.intern(value_scratch)
        };
        let case_span = if !needs_case_merge {
            single_case_span.unwrap_or(Span::EMPTY)
        } else {
            case_scratch.clear();
            let cold = self
                .cold
                .as_deref_mut()
                .expect("case subjects allocated before merging");
            for &child in parts {
                let (_, span, _) = self
                    .inputs
                    .get(child.0)
                    .expect("child proposition interned before parent")
                    .0;
                if !span.is_empty() {
                    case_scratch.extend_from_slice(cold.input_case_subjects.get(span));
                }
            }
            case_scratch.sort_unstable();
            case_scratch.dedup();
            cold.input_case_subjects.intern(case_scratch)
        };
        (value_span, case_span, complete)
    }

    fn record_interned_node(
        &mut self,
        term: &Proposition,
        parts: &[PropId],
        node: Node,
        value_scratch: &mut Vec<ValueId>,
        case_scratch: &mut Vec<u32>,
    ) -> PropId {
        use Proposition as P;
        let raw = self.rows.intern(node);
        if raw as usize == self.inputs.len() {
            let entry = match term {
                P::Conjunction(_)
                | P::Disjunction(_)
                | P::Implication { .. }
                | P::IsMere(_)
                | P::Squash(_)
                | P::Boxed(_)
                | P::Universal { .. } => {
                    self.combine_child_inputs(parts, value_scratch, case_scratch)
                }
                P::Truth | P::Falsehood => (Span::EMPTY, Span::EMPTY, true),
                P::StructuralCaseMembership { .. } => {
                    let Node::Case(subject_row, _) = node else {
                        unreachable!("structural case membership interns to Node::Case");
                    };
                    let case_span = self
                        .cold
                        .get_or_insert_with(|| Box::new(ColdPropositionColumns::default()))
                        .input_case_subjects
                        .intern(&[subject_row]);
                    (Span::EMPTY, case_span, true)
                }
                P::Atom(_)
                | P::CpuSupports(_)
                | P::IeeeFloatComparison { .. }
                | P::ContentConservation(_) => (Span::EMPTY, Span::EMPTY, false),
                P::Equal(..)
                | P::LessThan(..)
                | P::LessOrEqual(..)
                | P::IntegerMathEqual(..)
                | P::IntegerMathLessThan(..)
                | P::IntegerMathLessOrEqual(..)
                | P::ScalarIeeeFloatComparison { .. }
                | P::FloatIntegerConversion(_)
                | P::IeeeFloatIntegerExact { .. }
                | P::IntegerIeeeFloatExact { .. }
                | P::DeclarationIdentity(_)
                | P::PortWritten { .. }
                | P::ModelSpecificWritten { .. } => {
                    // Most atomic propositions reference at most 4 values; collect
                    // them on the stack and only spill to `value_scratch` for wider terms.
                    let mut inline_value_ids = [ValueId::new(1).unwrap(); 4];
                    let mut inline_value_count = 0usize;
                    let mut using_spill_buffer = false;
                    let complete = term.visit_value_ids(|value_id| {
                        if using_spill_buffer {
                            value_scratch.push(value_id);
                        } else if inline_value_count < inline_value_ids.len() {
                            inline_value_ids[inline_value_count] = value_id;
                            inline_value_count += 1;
                        } else {
                            value_scratch.clear();
                            value_scratch.extend_from_slice(&inline_value_ids);
                            value_scratch.push(value_id);
                            using_spill_buffer = true;
                        }
                    });
                    let value_span = if using_spill_buffer {
                        value_scratch.sort_unstable();
                        value_scratch.dedup();
                        self.input_values.intern(value_scratch)
                    } else {
                        let inline_values = &mut inline_value_ids[..inline_value_count];
                        if inline_values.len() > 1 {
                            inline_values.sort_unstable();
                            let mut unique_value_count = 1usize;
                            for value_index in 1..inline_values.len() {
                                if inline_values[value_index]
                                    != inline_values[unique_value_count - 1]
                                {
                                    inline_values[unique_value_count] = inline_values[value_index];
                                    unique_value_count += 1;
                                }
                            }
                            self.input_values
                                .intern(&inline_values[..unique_value_count])
                        } else {
                            self.input_values.intern(inline_values)
                        }
                    };
                    let case_span = if let P::DeclarationIdentity(identity) = term {
                        case_scratch.clear();
                        for clause_value in &identity.values {
                            if let semantic_vocabulary::ClauseOperand::Input(subject) =
                                &clause_value.operand
                            {
                                let cold = self.cold.get_or_insert_with(|| {
                                    Box::new(ColdPropositionColumns::default())
                                });
                                case_scratch.push(cold.subjects.intern_ref(subject));
                            }
                        }
                        if case_scratch.is_empty() {
                            Span::EMPTY
                        } else {
                            if case_scratch.len() > 1 {
                                case_scratch.sort_unstable();
                                case_scratch.dedup();
                            }
                            self.cold
                                .get_or_insert_with(|| Box::new(ColdPropositionColumns::default()))
                                .input_case_subjects
                                .intern(case_scratch)
                        }
                    } else {
                        Span::EMPTY
                    };
                    (value_span, case_span, complete)
                }
            };
            let features = terminal_psi::PropositionFeatures::summarize(
                term,
                parts.iter().map(|child| {
                    self.features(*child)
                        .expect("child proposition interned before parent")
                }),
            );
            self.inputs.push((entry, features));
        }
        PropId(raw)
    }

    fn find(&self, term: &Proposition, depth: u8) -> Option<PropId> {
        if depth > 0 {
            return self.probe(term, depth, None);
        }
        postorder(term, Self::append_children, |term, output, count| {
            let start = output.len() - count;
            let result = self.probe(term, 0, Some(&output[start..]));
            output.truncate(start);
            result
        })
    }

    fn probe(
        &self,
        term: &Proposition,
        depth: u8,
        children: Option<&[Option<PropId>]>,
    ) -> Option<PropId> {
        use Proposition as P;
        let child = |index: usize, part: &Proposition| match children {
            Some(ids) => ids[index],
            None => self.find(part, depth - 1),
        };
        let node = match term {
            P::Truth => Node::Truth,
            P::Falsehood => Node::Falsehood,
            P::CpuSupports(feature) => Node::CpuSupports(*feature),
            P::Atom(id) => Node::Atom(*id),
            P::Equal(left, right) => Node::Equal(self.terms.find(left)?, self.terms.find(right)?),
            P::LessThan(left, right) => {
                Node::LessThan(self.terms.find(left)?, self.terms.find(right)?)
            }
            P::LessOrEqual(left, right) => {
                Node::LessOrEqual(self.terms.find(left)?, self.terms.find(right)?)
            }
            P::IntegerMathEqual(left, right) => {
                let cold = self.cold.as_deref()?;
                Node::MathEqual(
                    cold.math.find(left, &self.terms)?,
                    cold.math.find(right, &self.terms)?,
                )
            }
            P::IntegerMathLessThan(left, right) => {
                let cold = self.cold.as_deref()?;
                Node::MathLessThan(
                    cold.math.find(left, &self.terms)?,
                    cold.math.find(right, &self.terms)?,
                )
            }
            P::IntegerMathLessOrEqual(left, right) => {
                let cold = self.cold.as_deref()?;
                Node::MathLessOrEqual(
                    cold.math.find(left, &self.terms)?,
                    cold.math.find(right, &self.terms)?,
                )
            }
            P::IeeeFloatComparison {
                kind,
                format,
                left,
                right,
            } => {
                let cold = self.cold.as_deref()?;
                Node::FloatFields(
                    *kind,
                    *format,
                    cold.float_fields.find(left)?,
                    cold.float_fields.find(right)?,
                )
            }
            P::ScalarIeeeFloatComparison {
                kind,
                format,
                left,
                right,
            } => Node::FloatScalars(
                *kind,
                *format,
                self.terms.find(left)?,
                self.terms.find(right)?,
            ),
            P::StructuralCaseMembership { subject, case } => {
                Node::Case(self.cold.as_deref()?.subjects.find(subject)?, *case)
            }
            P::ContentConservation(content) => {
                Node::Content(self.cold.as_deref()?.contents.find(content)?)
            }
            P::FloatIntegerConversion(conversion) => {
                let cold = self.cold.as_deref()?;
                Node::Conversion(cold.conversions.find(&(
                    self.terms.find(&conversion.source)?,
                    self.terms.find(&conversion.result)?,
                    conversion.projection,
                    conversion.operation,
                ))?)
            }
            P::IeeeFloatIntegerExact { source, target } => Node::FloatIntegerExact(
                self.cold
                    .as_deref()?
                    .float_int_exacts
                    .find(&(self.terms.find(source)?, *target))?,
            ),
            P::IntegerIeeeFloatExact { source, target } => {
                Node::IntegerFloatExact(self.terms.find(source)?, *target)
            }
            P::DeclarationIdentity(identity) => Node::Identity(
                self.cold
                    .as_deref()?
                    .identities
                    .find(identity, &self.terms)?,
            ),
            P::PortWritten { port, byte } => {
                Node::PortWritten(self.terms.find(port)?, self.terms.find(byte)?)
            }
            P::ModelSpecificWritten { index, value } => {
                Node::ModelSpecificWritten(self.terms.find(index)?, self.terms.find(value)?)
            }
            P::Conjunction(parts) | P::Disjunction(parts) => {
                let span = if let Some(ids) = children {
                    self.members.find_mapped(ids.iter().copied())?
                } else if parts.len() <= 8 {
                    let mut ids = [PropId(0); 8];
                    for (slot, part) in ids.iter_mut().zip(parts) {
                        *slot = self.find(part, depth - 1)?;
                    }
                    self.members.find(&ids[..parts.len()])?
                } else {
                    self.members
                        .find_mapped(parts.iter().map(|part| self.find(part, depth / 2)))?
                };
                if matches!(term, P::Conjunction(_)) {
                    Node::Conjunction(span)
                } else {
                    Node::Disjunction(span)
                }
            }
            P::Implication {
                premise,
                conclusion,
            } => Node::Implication(child(0, premise)?, child(1, conclusion)?),
            P::IsMere(body) => Node::IsMere(child(0, body)?),
            P::Squash(body) => Node::Squash(child(0, body)?),
            P::Boxed(body) => Node::Boxed(child(0, body)?),
            P::Universal {
                carrier,
                binder,
                body,
            } => Node::Universal(self.cold.as_deref()?.universals.find(&(
                *carrier,
                *binder,
                child(0, body)?,
            ))?),
        };
        self.rows.find(&node).map(PropId)
    }

    fn intern_atomic_node(&mut self, term: &Proposition) -> Node {
        use Proposition as P;
        match term {
            P::Truth => Node::Truth,
            P::Falsehood => Node::Falsehood,
            P::CpuSupports(feature) => Node::CpuSupports(*feature),
            P::Atom(id) => Node::Atom(*id),
            P::Equal(left, right) => Node::Equal(self.terms.intern(left), self.terms.intern(right)),
            P::LessThan(left, right) => {
                Node::LessThan(self.terms.intern(left), self.terms.intern(right))
            }
            P::LessOrEqual(left, right) => {
                Node::LessOrEqual(self.terms.intern(left), self.terms.intern(right))
            }
            P::IntegerMathEqual(left, right) => {
                let cold = self
                    .cold
                    .get_or_insert_with(|| Box::new(ColdPropositionColumns::default()));
                Node::MathEqual(
                    cold.math.intern(left, &mut self.terms),
                    cold.math.intern(right, &mut self.terms),
                )
            }
            P::IntegerMathLessThan(left, right) => {
                let cold = self
                    .cold
                    .get_or_insert_with(|| Box::new(ColdPropositionColumns::default()));
                Node::MathLessThan(
                    cold.math.intern(left, &mut self.terms),
                    cold.math.intern(right, &mut self.terms),
                )
            }
            P::IntegerMathLessOrEqual(left, right) => {
                let cold = self
                    .cold
                    .get_or_insert_with(|| Box::new(ColdPropositionColumns::default()));
                Node::MathLessOrEqual(
                    cold.math.intern(left, &mut self.terms),
                    cold.math.intern(right, &mut self.terms),
                )
            }
            P::IeeeFloatComparison {
                kind,
                format,
                left,
                right,
            } => {
                let cold = self
                    .cold
                    .get_or_insert_with(|| Box::new(ColdPropositionColumns::default()));
                Node::FloatFields(
                    *kind,
                    *format,
                    cold.float_fields.intern_ref(left),
                    cold.float_fields.intern_ref(right),
                )
            }
            P::ScalarIeeeFloatComparison {
                kind,
                format,
                left,
                right,
            } => Node::FloatScalars(
                *kind,
                *format,
                self.terms.intern(left),
                self.terms.intern(right),
            ),
            P::StructuralCaseMembership { subject, case } => {
                let cold = self
                    .cold
                    .get_or_insert_with(|| Box::new(ColdPropositionColumns::default()));
                Node::Case(cold.subjects.intern_ref(subject), *case)
            }
            P::ContentConservation(content) => {
                let cold = self
                    .cold
                    .get_or_insert_with(|| Box::new(ColdPropositionColumns::default()));
                Node::Content(cold.contents.intern_ref(content))
            }
            P::FloatIntegerConversion(conversion) => {
                let source = self.terms.intern(&conversion.source);
                let result = self.terms.intern(&conversion.result);
                let cold = self
                    .cold
                    .get_or_insert_with(|| Box::new(ColdPropositionColumns::default()));
                Node::Conversion(cold.conversions.intern((
                    source,
                    result,
                    conversion.projection,
                    conversion.operation,
                )))
            }
            P::IeeeFloatIntegerExact { source, target } => {
                let source = self.terms.intern(source);
                let cold = self
                    .cold
                    .get_or_insert_with(|| Box::new(ColdPropositionColumns::default()));
                Node::FloatIntegerExact(cold.float_int_exacts.intern((source, *target)))
            }
            P::IntegerIeeeFloatExact { source, target } => {
                Node::IntegerFloatExact(self.terms.intern(source), *target)
            }
            P::DeclarationIdentity(identity) => {
                let cold = self
                    .cold
                    .get_or_insert_with(|| Box::new(ColdPropositionColumns::default()));
                Node::Identity(cold.identities.intern(identity, &mut self.terms))
            }
            P::PortWritten { port, byte } => {
                Node::PortWritten(self.terms.intern(port), self.terms.intern(byte))
            }
            P::ModelSpecificWritten { index, value } => {
                Node::ModelSpecificWritten(self.terms.intern(index), self.terms.intern(value))
            }
            P::Conjunction(_)
            | P::Disjunction(_)
            | P::Implication { .. }
            | P::IsMere(_)
            | P::Squash(_)
            | P::Boxed(_)
            | P::Universal { .. } => unreachable!("compound proposition handled by caller"),
        }
    }

    fn intern_bounded(
        &mut self,
        term: &Proposition,
        depth: u8,
        value_scratch: &mut Vec<ValueId>,
        case_scratch: &mut Vec<u32>,
    ) -> PropId {
        use Proposition as P;
        if depth == 0 {
            return self.intern_iterative(term, value_scratch, case_scratch);
        }
        let next = depth - 1;
        match term {
            P::Conjunction(parts) | P::Disjunction(parts) => {
                let is_conj = matches!(term, P::Conjunction(_));
                if parts.len() <= 4 {
                    let mut inline = [PropId(0); 4];
                    for (slot, part) in inline.iter_mut().zip(parts) {
                        *slot = self.intern_bounded(part, next, value_scratch, case_scratch);
                    }
                    let slice = &inline[..parts.len()];
                    let span = self.members.intern(slice);
                    let node = if is_conj {
                        Node::Conjunction(span)
                    } else {
                        Node::Disjunction(span)
                    };
                    self.record_interned_node(term, slice, node, value_scratch, case_scratch)
                } else {
                    let mut ids = Vec::with_capacity(parts.len());
                    for part in parts {
                        ids.push(self.intern_bounded(part, next, value_scratch, case_scratch));
                    }
                    let span = self.members.intern(&ids);
                    let node = if is_conj {
                        Node::Conjunction(span)
                    } else {
                        Node::Disjunction(span)
                    };
                    self.record_interned_node(term, &ids, node, value_scratch, case_scratch)
                }
            }
            P::Implication {
                premise,
                conclusion,
            } => {
                let premise_id = self.intern_bounded(premise, next, value_scratch, case_scratch);
                let conclusion_id =
                    self.intern_bounded(conclusion, next, value_scratch, case_scratch);
                self.record_interned_node(
                    term,
                    &[premise_id, conclusion_id],
                    Node::Implication(premise_id, conclusion_id),
                    value_scratch,
                    case_scratch,
                )
            }
            P::IsMere(body) => {
                let body_id = self.intern_bounded(body, next, value_scratch, case_scratch);
                self.record_interned_node(
                    term,
                    &[body_id],
                    Node::IsMere(body_id),
                    value_scratch,
                    case_scratch,
                )
            }
            P::Squash(body) => {
                let body_id = self.intern_bounded(body, next, value_scratch, case_scratch);
                self.record_interned_node(
                    term,
                    &[body_id],
                    Node::Squash(body_id),
                    value_scratch,
                    case_scratch,
                )
            }
            P::Boxed(body) => {
                let body_id = self.intern_bounded(body, next, value_scratch, case_scratch);
                self.record_interned_node(
                    term,
                    &[body_id],
                    Node::Boxed(body_id),
                    value_scratch,
                    case_scratch,
                )
            }
            P::Universal {
                carrier,
                binder,
                body,
            } => {
                let body_id = self.intern_bounded(body, next, value_scratch, case_scratch);
                let row = self
                    .cold
                    .get_or_insert_with(|| Box::new(ColdPropositionColumns::default()))
                    .universals
                    .intern((*carrier, *binder, body_id));
                self.record_interned_node(
                    term,
                    &[body_id],
                    Node::Universal(row),
                    value_scratch,
                    case_scratch,
                )
            }
            P::Truth
            | P::Falsehood
            | P::Atom(_)
            | P::CpuSupports(_)
            | P::Equal(..)
            | P::LessThan(..)
            | P::LessOrEqual(..)
            | P::IntegerMathEqual(..)
            | P::IntegerMathLessThan(..)
            | P::IntegerMathLessOrEqual(..)
            | P::IeeeFloatComparison { .. }
            | P::ScalarIeeeFloatComparison { .. }
            | P::StructuralCaseMembership { .. }
            | P::ContentConservation(_)
            | P::FloatIntegerConversion(_)
            | P::IeeeFloatIntegerExact { .. }
            | P::IntegerIeeeFloatExact { .. }
            | P::DeclarationIdentity(_)
            | P::PortWritten { .. }
            | P::ModelSpecificWritten { .. } => {
                let node = self.intern_atomic_node(term);
                self.record_interned_node(term, &[], node, value_scratch, case_scratch)
            }
        }
    }

    #[cold]
    fn intern_iterative(
        &mut self,
        value: &Proposition,
        value_scratch: &mut Vec<ValueId>,
        case_scratch: &mut Vec<u32>,
    ) -> PropId {
        use Proposition as P;
        postorder(value, Self::append_children, |term, output, count| {
            let start = output.len() - count;
            let parts = &output[start..];
            let node = match term {
                P::Conjunction(_) => Node::Conjunction(self.members.intern(parts)),
                P::Disjunction(_) => Node::Disjunction(self.members.intern(parts)),
                P::Implication { .. } => Node::Implication(parts[0], parts[1]),
                P::IsMere(_) => Node::IsMere(parts[0]),
                P::Squash(_) => Node::Squash(parts[0]),
                P::Boxed(_) => Node::Boxed(parts[0]),
                P::Universal {
                    carrier, binder, ..
                } => Node::Universal(
                    self.cold
                        .get_or_insert_with(|| Box::new(ColdPropositionColumns::default()))
                        .universals
                        .intern((*carrier, *binder, parts[0])),
                ),
                P::Truth
                | P::Falsehood
                | P::Atom(_)
                | P::CpuSupports(_)
                | P::Equal(..)
                | P::LessThan(..)
                | P::LessOrEqual(..)
                | P::IntegerMathEqual(..)
                | P::IntegerMathLessThan(..)
                | P::IntegerMathLessOrEqual(..)
                | P::IeeeFloatComparison { .. }
                | P::ScalarIeeeFloatComparison { .. }
                | P::StructuralCaseMembership { .. }
                | P::ContentConservation(_)
                | P::FloatIntegerConversion(_)
                | P::IeeeFloatIntegerExact { .. }
                | P::IntegerIeeeFloatExact { .. }
                | P::DeclarationIdentity(_)
                | P::PortWritten { .. }
                | P::ModelSpecificWritten { .. } => self.intern_atomic_node(term),
            };
            let id = self.record_interned_node(term, parts, node, value_scratch, case_scratch);
            output.truncate(start);
            id
        })
    }

    fn features(&self, id: PropId) -> Option<terminal_psi::PropositionFeatures> {
        self.inputs.get(id.0).map(|(_, features)| features)
    }

    fn expand_atomic_node(&self, node: Node) -> Proposition {
        use Proposition as P;
        match node {
            Node::Truth => P::Truth,
            Node::Falsehood => P::Falsehood,
            Node::CpuSupports(feature) => P::CpuSupports(feature),
            Node::Atom(id) => P::Atom(id),
            Node::Equal(left, right) => P::Equal(self.terms.term(left), self.terms.term(right)),
            Node::LessThan(left, right) => {
                P::LessThan(self.terms.term(left), self.terms.term(right))
            }
            Node::LessOrEqual(left, right) => {
                P::LessOrEqual(self.terms.term(left), self.terms.term(right))
            }
            Node::MathEqual(left, right) => {
                let cold = self
                    .cold
                    .as_deref()
                    .expect("cold columns exist for MathEqual");
                P::IntegerMathEqual(
                    cold.math.term(left, &self.terms),
                    cold.math.term(right, &self.terms),
                )
            }
            Node::MathLessThan(left, right) => {
                let cold = self
                    .cold
                    .as_deref()
                    .expect("cold columns exist for MathLessThan");
                P::IntegerMathLessThan(
                    cold.math.term(left, &self.terms),
                    cold.math.term(right, &self.terms),
                )
            }
            Node::MathLessOrEqual(left, right) => {
                let cold = self
                    .cold
                    .as_deref()
                    .expect("cold columns exist for MathLessOrEqual");
                P::IntegerMathLessOrEqual(
                    cold.math.term(left, &self.terms),
                    cold.math.term(right, &self.terms),
                )
            }
            Node::FloatFields(kind, format, left, right) => {
                let cold = self
                    .cold
                    .as_deref()
                    .expect("cold columns exist for FloatFields");
                P::IeeeFloatComparison {
                    kind,
                    format,
                    left: cold.float_fields.get(left).clone(),
                    right: cold.float_fields.get(right).clone(),
                }
            }
            Node::FloatScalars(kind, format, left, right) => P::ScalarIeeeFloatComparison {
                kind,
                format,
                left: self.terms.term(left),
                right: self.terms.term(right),
            },
            Node::Case(subject, case) => {
                let cold = self.cold.as_deref().expect("cold columns exist for Case");
                P::StructuralCaseMembership {
                    subject: cold.subjects.get(subject).clone(),
                    case,
                }
            }
            Node::Content(id) => {
                let cold = self
                    .cold
                    .as_deref()
                    .expect("cold columns exist for Content");
                P::ContentConservation(cold.contents.get(id).clone())
            }
            Node::Conversion(id) => {
                let cold = self
                    .cold
                    .as_deref()
                    .expect("cold columns exist for Conversion");
                let (source, result, projection, operation) = *cold.conversions.get(id);
                P::FloatIntegerConversion(Box::new(FloatIntegerConversion {
                    source: self.terms.term(source),
                    result: self.terms.term(result),
                    projection,
                    operation,
                }))
            }
            Node::FloatIntegerExact(row) => {
                let cold = self
                    .cold
                    .as_deref()
                    .expect("cold columns exist for FloatIntegerExact");
                let (id, target) = *cold.float_int_exacts.get(row);
                P::IeeeFloatIntegerExact {
                    source: self.terms.term(id),
                    target,
                }
            }
            Node::IntegerFloatExact(id, target) => P::IntegerIeeeFloatExact {
                source: self.terms.term(id),
                target,
            },
            Node::Identity(identity) => {
                let cold = self
                    .cold
                    .as_deref()
                    .expect("cold columns exist for Identity");
                P::DeclarationIdentity(cold.identities.value(identity, &self.terms))
            }
            Node::PortWritten(port, byte) => P::PortWritten {
                port: self.terms.term(port),
                byte: self.terms.term(byte),
            },
            Node::ModelSpecificWritten(index, value) => P::ModelSpecificWritten {
                index: self.terms.term(index),
                value: self.terms.term(value),
            },
            Node::Conjunction(_)
            | Node::Disjunction(_)
            | Node::Implication(..)
            | Node::IsMere(_)
            | Node::Squash(_)
            | Node::Boxed(_)
            | Node::Universal(..) => unreachable!("compound node handled by caller"),
        }
    }

    fn get_bounded(&self, id: PropId, depth: u8) -> Proposition {
        use Proposition as P;
        if depth == 0 {
            return self.get_iterative(id);
        }
        let next = depth - 1;
        let node = *self.rows.get(id.0);
        match node {
            Node::Conjunction(span) => P::Conjunction(
                self.members
                    .get(span)
                    .iter()
                    .map(|&child| self.get_bounded(child, next))
                    .collect(),
            ),
            Node::Disjunction(span) => P::Disjunction(
                self.members
                    .get(span)
                    .iter()
                    .map(|&child| self.get_bounded(child, next))
                    .collect(),
            ),
            Node::Implication(premise_id, conclusion_id) => P::Implication {
                premise: Box::new(self.get_bounded(premise_id, next)),
                conclusion: Box::new(self.get_bounded(conclusion_id, next)),
            },
            Node::IsMere(body_id) => P::IsMere(Box::new(self.get_bounded(body_id, next))),
            Node::Squash(body_id) => P::Squash(Box::new(self.get_bounded(body_id, next))),
            Node::Boxed(body_id) => P::Boxed(Box::new(self.get_bounded(body_id, next))),
            Node::Universal(row) => {
                let (carrier, binder, body_id) = *self
                    .cold
                    .as_deref()
                    .expect("cold columns exist for Universal")
                    .universals
                    .get(row);
                P::Universal {
                    carrier,
                    binder,
                    body: Box::new(self.get_bounded(body_id, next)),
                }
            }
            Node::Truth
            | Node::Falsehood
            | Node::CpuSupports(_)
            | Node::Atom(_)
            | Node::Equal(..)
            | Node::LessThan(..)
            | Node::LessOrEqual(..)
            | Node::MathEqual(..)
            | Node::MathLessThan(..)
            | Node::MathLessOrEqual(..)
            | Node::FloatFields(..)
            | Node::FloatScalars(..)
            | Node::Case(..)
            | Node::Content(_)
            | Node::Conversion(_)
            | Node::FloatIntegerExact(..)
            | Node::IntegerFloatExact(..)
            | Node::Identity(_)
            | Node::PortWritten(..)
            | Node::ModelSpecificWritten(..) => self.expand_atomic_node(node),
        }
    }

    #[cold]
    fn get_iterative(&self, id: PropId) -> Proposition {
        use Proposition as P;
        postorder(
            id,
            |id, work| match *self.rows.get(id.0) {
                Node::Conjunction(span) | Node::Disjunction(span) => {
                    work.extend(self.members.get(span))
                }
                Node::Implication(premise_id, conclusion_id) => {
                    work.extend([premise_id, conclusion_id])
                }
                Node::IsMere(body_id) | Node::Squash(body_id) | Node::Boxed(body_id) => {
                    work.push(body_id)
                }
                Node::Universal(row) => work.push(
                    self.cold
                        .as_deref()
                        .expect("cold columns exist for Universal")
                        .universals
                        .get(row)
                        .2,
                ),
                Node::Truth
                | Node::Falsehood
                | Node::CpuSupports(_)
                | Node::Atom(_)
                | Node::Equal(..)
                | Node::LessThan(..)
                | Node::LessOrEqual(..)
                | Node::MathEqual(..)
                | Node::MathLessThan(..)
                | Node::MathLessOrEqual(..)
                | Node::FloatFields(..)
                | Node::FloatScalars(..)
                | Node::Case(..)
                | Node::Content(_)
                | Node::Conversion(_)
                | Node::FloatIntegerExact(..)
                | Node::IntegerFloatExact(..)
                | Node::Identity(_)
                | Node::PortWritten(..)
                | Node::ModelSpecificWritten(..) => {}
            },
            |id, output, count| {
                let start = output.len() - count;
                let mut children = output.drain(start..);
                let mut child = || Box::new(children.next().expect("proposition child"));
                let node = *self.rows.get(id.0);
                match node {
                    Node::Conjunction(_) => P::Conjunction(children.collect()),
                    Node::Disjunction(_) => P::Disjunction(children.collect()),
                    Node::Implication(..) => P::Implication {
                        premise: child(),
                        conclusion: child(),
                    },
                    Node::IsMere(_) => P::IsMere(child()),
                    Node::Squash(_) => P::Squash(child()),
                    Node::Boxed(_) => P::Boxed(child()),
                    Node::Universal(row) => {
                        let (carrier, binder, _) = *self
                            .cold
                            .as_deref()
                            .expect("cold columns exist for Universal")
                            .universals
                            .get(row);
                        P::Universal {
                            carrier,
                            binder,
                            body: child(),
                        }
                    }
                    Node::Truth
                    | Node::Falsehood
                    | Node::CpuSupports(_)
                    | Node::Atom(_)
                    | Node::Equal(..)
                    | Node::LessThan(..)
                    | Node::LessOrEqual(..)
                    | Node::MathEqual(..)
                    | Node::MathLessThan(..)
                    | Node::MathLessOrEqual(..)
                    | Node::FloatFields(..)
                    | Node::FloatScalars(..)
                    | Node::Case(..)
                    | Node::Content(_)
                    | Node::Conversion(_)
                    | Node::FloatIntegerExact(..)
                    | Node::IntegerFloatExact(..)
                    | Node::Identity(_)
                    | Node::PortWritten(..)
                    | Node::ModelSpecificWritten(..) => self.expand_atomic_node(node),
                }
            },
        )
    }
}

impl MachinePropositions {
    pub fn features(&self, id: PropId) -> Option<terminal_psi::PropositionFeatures> {
        self.columns.as_deref()?.features(id)
    }

    /// Only the left scalar leaf is read. A defining right-hand expression
    /// was checked for self-reference when the equality was interned.
    pub fn defined_value(&self, id: PropId) -> Option<ValueId> {
        let columns = self.columns.as_deref()?;
        if !columns.features(id)?.defines_value {
            return None;
        }
        let Node::Equal(left, _) = *columns.rows.get(id.0) else {
            unreachable!("only an equality defines a value")
        };
        columns.terms.as_value_id(left)
    }

    /// A copy between distinct values can be peeled too, even though it
    /// does not count as a defining expression in PropositionFeatures.
    pub fn equal_lhs_value_not_in_rhs(&self, id: PropId) -> Option<ValueId> {
        let columns = self.columns.as_deref()?;
        let (left, right) = self.view(id)?.equality()?;
        let value = columns.terms.as_value_id(left)?;
        if let Some(other) = columns.terms.as_value_id(right) {
            return (other != value).then_some(value);
        }
        columns.features(id)?.defines_value.then_some(value)
    }

    pub fn scalar_view(&self, id: TermId) -> Option<ScalarTermView> {
        self.columns.as_deref()?.terms.view(id)
    }
    pub fn lookup_scalar(&self, term: &semantic_vocabulary::ScalarTerm) -> Option<TermId> {
        self.columns.as_deref()?.terms.find(term)
    }
    pub fn lookup_existing(&self, value: &Proposition) -> Option<PropId> {
        self.columns.as_deref()?.find(value, INLINE_RECURSION_DEPTH)
    }

    pub fn view(&self, id: PropId) -> Option<FactView<'_>> {
        let columns = self.columns.as_deref()?;
        if id.offset() >= columns.rows.len() {
            return None;
        }
        Some(match *columns.rows.get(id.0) {
            Node::Truth => FactView::Truth,
            Node::Falsehood => FactView::Falsehood,
            Node::Atom(atom) => FactView::Atom(atom),
            Node::CpuSupports(feature) => FactView::CpuSupports(feature),
            Node::Equal(left, right) => FactView::Equal(left, right),
            Node::LessThan(left, right) => FactView::LessThan(left, right),
            Node::LessOrEqual(left, right) => FactView::LessOrEqual(left, right),
            Node::MathEqual(left, right) => {
                FactView::MathEqual(MathTermId(left), MathTermId(right))
            }
            Node::MathLessThan(left, right) => {
                FactView::MathLessThan(MathTermId(left), MathTermId(right))
            }
            Node::MathLessOrEqual(left, right) => {
                FactView::MathLessOrEqual(MathTermId(left), MathTermId(right))
            }
            Node::Case(subject_row, case) => FactView::Case { subject_row, case },
            Node::Conjunction(span) => FactView::Conjunction(columns.members.get(span)),
            Node::Disjunction(span) => FactView::Disjunction(columns.members.get(span)),
            Node::Implication(left, right) => FactView::Implication(left, right),
            Node::FloatFields(..)
            | Node::FloatScalars(..)
            | Node::Content(_)
            | Node::Conversion(_)
            | Node::FloatIntegerExact(_)
            | Node::IntegerFloatExact(..)
            | Node::Identity(_)
            | Node::IsMere(_)
            | Node::Squash(_)
            | Node::Boxed(_)
            | Node::Universal(_)
            | Node::PortWritten(..)
            | Node::ModelSpecificWritten(..) => FactView::Other,
        })
    }

    pub fn value_inputs(&self, id: PropId) -> Option<(&[ValueId], bool)> {
        let columns = self.columns.as_deref()?;
        let ((value_span, _, complete), _) = columns.inputs.get(id.0)?;
        Some((columns.input_values.get(value_span), complete))
    }

    /// Returns the sorted, deduplicated `(ValueId, CaseSubjectRow)` dependencies
    /// and dependency completeness flag for an interned proposition.
    /// `StructuralCaseMembership` is tracked via its `subjects` row ID and marks
    /// `complete = true` so sum-type matches remain partitioned during narrowing.
    pub fn dependency_inputs(&self, id: PropId) -> Option<(&[ValueId], &[u32], bool)> {
        let columns = self.columns.as_deref()?;
        let ((value_span, case_span, complete), _) = columns.inputs.get(id.0)?;
        let case_subjects = if case_span.is_empty() {
            &[]
        } else {
            columns
                .cold
                .as_deref()
                .expect("cold columns exist for non-empty case span")
                .input_case_subjects
                .get(case_span)
        };
        Some((
            columns.input_values.get(value_span),
            case_subjects,
            complete,
        ))
    }

    pub fn lookup_case_subject(&self, subject: &StructuralCaseSubject) -> Option<u32> {
        self.columns
            .as_deref()?
            .cold
            .as_deref()?
            .subjects
            .find(subject)
    }

    pub fn get(&self, id: PropId) -> Option<Proposition> {
        let columns = self.columns.as_deref()?;
        if id.0 as usize >= columns.rows.len() {
            return None;
        }
        Some(columns.get_bounded(id, INLINE_RECURSION_DEPTH))
    }

    pub fn is_declaration_identity(&self, id: PropId) -> bool {
        let Some(columns) = self.columns.as_deref() else {
            return false;
        };
        (id.0 as usize) < columns.rows.len() && matches!(columns.rows.get(id.0), Node::Identity(_))
    }

    /// Preserve conjunct order while extracting just the premises consumed by
    /// entry inference. Parent conjunctions stay in the arena.
    pub fn conjuncts(&self, id: PropId, output: &mut Vec<Proposition>) -> bool {
        let Some(columns) = self.columns.as_deref() else {
            return false;
        };
        if id.0 as usize >= columns.rows.len() {
            return false;
        }
        let Node::Conjunction(root_span) = *columns.rows.get(id.0) else {
            output.push(self.get(id).expect("interned conjunct"));
            return true;
        };
        let root_members = columns.members.get(root_span);
        let mut pending = Vec::with_capacity(root_members.len());
        pending.extend(root_members.iter().rev().copied());
        while let Some(id) = pending.pop() {
            match *columns.rows.get(id.0) {
                Node::Conjunction(span) => pending.extend(columns.members.get(span).iter().rev()),
                Node::Truth
                | Node::Falsehood
                | Node::CpuSupports(_)
                | Node::Atom(_)
                | Node::Equal(..)
                | Node::LessThan(..)
                | Node::LessOrEqual(..)
                | Node::MathEqual(..)
                | Node::MathLessThan(..)
                | Node::MathLessOrEqual(..)
                | Node::FloatFields(..)
                | Node::FloatScalars(..)
                | Node::Case(..)
                | Node::Disjunction(_)
                | Node::Implication(..)
                | Node::Content(_)
                | Node::Conversion(_)
                | Node::FloatIntegerExact(..)
                | Node::IntegerFloatExact(..)
                | Node::Identity(_)
                | Node::IsMere(_)
                | Node::Squash(_)
                | Node::Boxed(_)
                | Node::Universal(..)
                | Node::PortWritten(..)
                | Node::ModelSpecificWritten(..) => {
                    output.push(self.get(id).expect("interned conjunct"))
                }
            }
        }
        true
    }

    pub fn checked(
        &self,
        fact: PropId,
        machine: super::MachineId,
        concerns: super::Construct,
    ) -> super::Checked<Proposition> {
        self.get(fact).ok_or_else(|| super::Refusal {
            reason: super::RefusalReason::ForeignIdentity,
            site: crate::RefusalSite::Machine(machine, concerns),
            source_span: None,
            detail: Box::from("identity is past the end of this machine's table"),
            obligation: None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        IntegerMathTerm, IntegerSign, ScalarTerm, ScalarType, StructuralCaseSubject,
    };

    fn u64_type() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"))
    }

    fn scalar_for_value_id(raw: u64) -> ScalarTerm {
        ScalarTerm::value(ValueId::new(raw).expect("non-zero value id"), u64_type())
    }

    #[test]
    fn compact_facts_probe_shared_and_phase_rows_without_detaching() {
        let mut table = MachinePropositions::default();
        let ty = u64_type().as_integer().unwrap();
        let sum = ScalarTerm::ExactIntegerAdd {
            scalar_type: ty,
            left: Box::new(scalar_for_value_id(2)),
            right: Box::new(scalar_for_value_id(3)),
        };
        let body = Proposition::Universal {
            carrier: StructuralTypeId::new(1).unwrap(),
            binder: PlaceId::new(1).unwrap(),
            body: Box::new(Proposition::IeeeFloatIntegerExact {
                source: sum.clone(),
                target: ty,
            }),
        };
        let first = table.intern_ref(&body);
        let literal = semantic_vocabulary::IntegerValue::Unsigned(u128::MAX);
        let literal_type = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
        let literal_fact = Proposition::Equal(
            ScalarTerm::Integer {
                scalar_type: literal_type,
                value: literal,
            },
            ScalarTerm::Boolean(false),
        );
        let literal_id = table.intern_ref(&literal_fact);
        table.share_body();
        let equality = Proposition::Equal(scalar_for_value_id(1), sum);
        let second = table.intern_ref(&equality);
        let shared = table.clone();
        let (left, right) = table.view(literal_id).unwrap().equality().unwrap();
        assert_eq!(
            table.scalar_view(left),
            Some(ScalarTermView::Integer(literal_type, literal))
        );
        assert_eq!(
            table.scalar_view(right),
            Some(ScalarTermView::Boolean(false))
        );
        for (id, prop) in [
            (first, &body),
            (second, &equality),
            (literal_id, &literal_fact),
        ] {
            assert_eq!(table.lookup_existing(prop), Some(id));
            assert_eq!(table.get(id).as_ref(), Some(prop));
        }
        assert_eq!(table.lookup_existing(&Proposition::Falsehood), None);
        assert!(Arc::ptr_eq(
            shared.columns.as_ref().unwrap(),
            table.columns.as_ref().unwrap()
        ));
        assert_eq!(table.defined_value(second), ValueId::new(1));
        let (_, right) = table.view(second).unwrap().equality().unwrap();
        assert!(matches!(
            table.scalar_view(right),
            Some(ScalarTermView::ExactAdd(..))
        ));
    }

    #[test]
    fn peeling_accepts_distinct_copies_and_rejects_self_references() {
        let mut table = MachinePropositions::default();
        let mut equality = |rhs| table.intern(Proposition::Equal(scalar_for_value_id(1), rhs));
        let copy = equality(scalar_for_value_id(2));
        let same = equality(scalar_for_value_id(1));
        let recursive = equality(ScalarTerm::ExactIntegerAdd {
            scalar_type: u64_type().as_integer().unwrap(),
            left: Box::new(scalar_for_value_id(2)),
            right: Box::new(scalar_for_value_id(1)),
        });
        assert_eq!(table.defined_value(copy), None);
        assert_eq!(table.equal_lhs_value_not_in_rhs(copy), ValueId::new(1));
        assert_eq!(table.equal_lhs_value_not_in_rhs(same), None);
        assert_eq!(table.equal_lhs_value_not_in_rhs(recursive), None);
    }

    #[test]
    fn identity_and_indexed_read_round_trip_across_sharing() {
        use semantic_vocabulary::{
            ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue, ScalarReadProjection,
        };
        let read = ScalarTerm::StructuralRead {
            version: semantic_vocabulary::ContentPlaceVersion::Entry,
            root: PlaceId::new(2).unwrap(),
            path: vec![
                ScalarReadProjection::Referent,
                ScalarReadProjection::Index(Box::new(scalar_for_value_id(3))),
            ],
            scalar_type: u64_type(),
        };
        let identity = Proposition::DeclarationIdentity(ClauseIdentity {
            values: [read, scalar_for_value_id(5)]
                .into_iter()
                .map(|term| ClauseValue {
                    carrier: ClauseCarrier::Scalar(u64_type()),
                    operand: ClauseOperand::Scalar(term),
                })
                .collect(),
            left: 0,
            right: 1,
        });
        let mut table = MachinePropositions::default();
        let id = table.intern_ref(&identity);
        table.share_body();
        let mut phase = table.clone();
        phase.intern(Proposition::Truth);
        assert_eq!(phase.lookup_existing(&identity), Some(id));
        assert_eq!(phase.intern_ref(&identity), id);
        assert!(phase.is_declaration_identity(id));
        assert_eq!(phase.get(id), Some(identity));
    }

    fn expected_inputs(proposition: &Proposition) -> (Vec<ValueId>, bool) {
        let mut values = Vec::new();
        let complete = proposition.visit_value_ids(|id| values.push(id));
        values.sort_unstable();
        values.dedup();
        (values, complete)
    }

    #[test]
    fn empty_columns_are_unallocated_until_the_first_fact() {
        use std::hash::BuildHasher;
        let empty = MachinePropositions::default();
        let mut first = MachinePropositions::default();
        first.share_body();
        assert!(empty.columns.is_none());
        assert!(first.columns.is_none());
        assert_eq!(
            ::arena::BuildIndexHasher.hash_one(&empty),
            ::arena::BuildIndexHasher.hash_one(PropositionColumns::default())
        );

        let id = first.intern(Proposition::Truth);
        assert_eq!(id.offset(), 0);
        assert!(first.columns.is_some());
        assert!(first.columns.as_deref().unwrap().cold.is_none());
        assert_eq!(empty.get(id), None);
        let another = MachinePropositions::default();
        assert!(another.columns.is_none());
        assert!(another.features(id).is_none());
    }

    #[test]
    fn cloning_and_extending_preserve_ids_and_content_hashes() {
        use std::hash::BuildHasher;

        let hasher = ::arena::BuildIndexHasher;
        let equality = Proposition::Equal(scalar_for_value_id(1), scalar_for_value_id(2));
        let mut original = MachinePropositions::default();
        let first = original.intern_ref(&equality);
        let original_hash = hasher.hash_one(&original);
        assert_eq!(
            original_hash,
            hasher.hash_one(original.columns.as_deref().unwrap())
        );

        let mut edited = original.clone();
        assert!(Arc::ptr_eq(
            original.columns.as_ref().unwrap(),
            edited.columns.as_ref().unwrap()
        ));
        let second = edited.intern(Proposition::Falsehood);
        assert!(!Arc::ptr_eq(
            original.columns.as_ref().unwrap(),
            edited.columns.as_ref().unwrap()
        ));
        assert_eq!(edited.intern_ref(&equality), first);
        assert_eq!(edited.value_inputs(first), original.value_inputs(first));
        assert_eq!(second.offset(), first.offset() + 1);
        assert_eq!(original.get(second), None);
        assert_eq!(hasher.hash_one(&original), original_hash);

        original.share_body();
        assert_eq!(hasher.hash_one(&original), original_hash);
        assert_eq!(original.intern(Proposition::Falsehood), second);
        assert_eq!(hasher.hash_one(&original), hasher.hash_one(&edited));
        assert_eq!(
            hasher.hash_one(&edited),
            hasher.hash_one(edited.columns.as_deref().unwrap())
        );
    }

    #[test]
    fn bottom_up_value_inputs_match_visit_value_ids_across_forms() {
        let mut table = MachinePropositions::default();
        let first_scalar = scalar_for_value_id(1);
        let second_scalar = scalar_for_value_id(2);
        let third_scalar = scalar_for_value_id(3);
        let fourth_scalar = scalar_for_value_id(4);
        let first_equals_second = Proposition::Equal(first_scalar.clone(), second_scalar.clone());
        let second_less_than_third =
            Proposition::LessThan(second_scalar.clone(), third_scalar.clone());
        let third_at_most_fourth =
            Proposition::LessOrEqual(third_scalar.clone(), fourth_scalar.clone());
        let math_eq = Proposition::IntegerMathEqual(
            IntegerMathTerm::embed(first_scalar.clone()).expect("embed v1"),
            IntegerMathTerm::embed(fourth_scalar.clone()).expect("embed v4"),
        );
        let atom = Proposition::Atom(PropositionId::new(7).expect("prop id"));
        let case_subject_a =
            StructuralCaseSubject::new(PlaceId::new(1).expect("place id"), Vec::new());
        let case_subject_b =
            StructuralCaseSubject::new(PlaceId::new(2).expect("place id"), Vec::new());
        let case_prop = Proposition::StructuralCaseMembership {
            subject: case_subject_a.clone(),
            case: StructuralCaseId::new(2).expect("case id"),
        };
        let case_prop_b = Proposition::StructuralCaseMembership {
            subject: case_subject_b.clone(),
            case: StructuralCaseId::new(3).expect("case id"),
        };
        let port = Proposition::PortWritten {
            port: first_scalar.clone(),
            byte: third_scalar.clone(),
        };
        let msr = Proposition::ModelSpecificWritten {
            index: second_scalar.clone(),
            value: fourth_scalar.clone(),
        };
        let samples = vec![
            Proposition::Truth,
            Proposition::Falsehood,
            atom.clone(),
            case_prop.clone(),
            first_equals_second.clone(),
            second_less_than_third.clone(),
            third_at_most_fourth.clone(),
            math_eq.clone(),
            port.clone(),
            msr.clone(),
            Proposition::Conjunction(Vec::new()),
            Proposition::Disjunction(Vec::new()),
            Proposition::Conjunction(vec![first_equals_second.clone()]),
            Proposition::Conjunction(vec![
                first_equals_second.clone(),
                first_equals_second.clone(),
            ]),
            Proposition::Conjunction(vec![
                first_equals_second.clone(),
                second_less_than_third.clone(),
                Proposition::Truth,
            ]),
            Proposition::Disjunction(vec![
                second_less_than_third.clone(),
                atom.clone(),
                third_at_most_fourth.clone(),
            ]),
            Proposition::Implication {
                premise: Box::new(first_equals_second.clone()),
                conclusion: Box::new(Proposition::Implication {
                    premise: Box::new(second_less_than_third.clone()),
                    conclusion: Box::new(third_at_most_fourth.clone()),
                }),
            },
            Proposition::Implication {
                premise: Box::new(case_prop.clone()),
                conclusion: Box::new(first_equals_second.clone()),
            },
            Proposition::Disjunction(vec![
                Proposition::Conjunction(vec![case_prop.clone(), first_equals_second.clone()]),
                Proposition::Conjunction(vec![case_prop_b.clone(), second_less_than_third.clone()]),
            ]),
            Proposition::IsMere(Box::new(first_equals_second.clone())),
            Proposition::Squash(Box::new(Proposition::Conjunction(vec![
                second_less_than_third.clone(),
                atom.clone(),
            ]))),
            Proposition::Boxed(Box::new(math_eq.clone())),
            Proposition::Universal {
                carrier: StructuralTypeId::new(5).expect("type id"),
                binder: PlaceId::new(9).expect("place id"),
                body: Box::new(Proposition::Conjunction(vec![port, msr])),
            },
        ];

        fn expected_case_subjects(proposition: &Proposition) -> Vec<StructuralCaseSubject> {
            let mut subjects = Vec::new();
            let mut pending = vec![proposition];
            while let Some(current) = pending.pop() {
                match current {
                    Proposition::StructuralCaseMembership { subject, .. } => {
                        subjects.push(subject.clone());
                    }
                    Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                        pending.extend(parts);
                    }
                    Proposition::Implication {
                        premise,
                        conclusion,
                    } => {
                        pending.push(premise);
                        pending.push(conclusion);
                    }
                    Proposition::IsMere(inner)
                    | Proposition::Squash(inner)
                    | Proposition::Boxed(inner)
                    | Proposition::Universal { body: inner, .. } => pending.push(inner),
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::Equal(..)
                    | Proposition::LessThan(..)
                    | Proposition::LessOrEqual(..)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..)
                    | Proposition::IeeeFloatComparison { .. }
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::ContentConservation(_)
                    | Proposition::FloatIntegerConversion(_)
                    | Proposition::IeeeFloatIntegerExact { .. }
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::DeclarationIdentity(_)
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. } => {}
                }
            }
            subjects
        }

        for prop in &samples {
            let id = table.intern_ref(prop);
            assert_eq!(table.lookup_existing(prop), Some(id));
            let (actual_values, actual_cases, actual_complete) =
                table.dependency_inputs(id).expect("inputs recorded");
            let (value_only, value_complete) = table.value_inputs(id).expect("value inputs");
            assert_eq!(actual_values, value_only);
            assert_eq!(actual_complete, value_complete);
            let (expected_values, visit_complete) = expected_inputs(prop);
            let mut expected_case_rows: Vec<u32> = expected_case_subjects(prop)
                .iter()
                .map(|subject| {
                    table
                        .lookup_case_subject(subject)
                        .expect("interned case subject")
                })
                .collect();
            expected_case_rows.sort_unstable();
            expected_case_rows.dedup();
            // `StructuralCaseMembership` is tracked completely via `input_case_subjects`,
            // while opaque `Atom` forms remain incomplete.
            let expected_complete = visit_complete || !expected_case_rows.is_empty();
            assert_eq!(
                actual_values,
                expected_values.as_slice(),
                "values mismatch for {prop:?}"
            );
            assert_eq!(
                actual_cases,
                expected_case_rows.as_slice(),
                "case subjects mismatch for {prop:?}"
            );
            assert_eq!(
                actual_complete, expected_complete,
                "completeness mismatch for {prop:?}"
            );
            assert_eq!(table.get(id).as_ref(), Some(prop));
        }
        assert!(table.lookup_case_subject(&case_subject_a).is_some());
        assert!(table.lookup_case_subject(&case_subject_b).is_some());
        assert_ne!(
            table.lookup_case_subject(&case_subject_a),
            table.lookup_case_subject(&case_subject_b)
        );
    }

    #[test]
    fn share_body_and_deep_chains_preserve_exact_value_inputs() {
        let mut base = MachinePropositions::default();
        let leaf_a = Proposition::Equal(scalar_for_value_id(10), scalar_for_value_id(20));
        let leaf_b = Proposition::LessThan(scalar_for_value_id(20), scalar_for_value_id(30));
        let body_id = base.intern_ref(&leaf_a);
        base.share_body();

        let mut phase = base.clone();
        assert_eq!(phase.intern_ref(&leaf_a), body_id);
        let mut chain = leaf_a.clone();
        for step in 0..128u64 {
            let extra = Proposition::LessOrEqual(
                scalar_for_value_id(10 + (step % 5)),
                scalar_for_value_id(20 + (step % 3)),
            );
            chain = Proposition::Conjunction(vec![chain, extra, leaf_b.clone()]);
        }
        let chain = Proposition::Universal {
            carrier: StructuralTypeId::new(3).expect("type id"),
            binder: PlaceId::new(4).expect("place id"),
            body: Box::new(Proposition::Implication {
                premise: Box::new(Proposition::IsMere(Box::new(leaf_b))),
                conclusion: Box::new(Proposition::Boxed(Box::new(chain))),
            }),
        };
        let chain_id = phase.intern_ref(&chain);
        assert_eq!(phase.lookup_existing(&chain), Some(chain_id));
        assert_eq!(phase.get(chain_id).as_ref(), Some(&chain));
        let (actual, actual_complete) = phase.value_inputs(chain_id).expect("chain inputs");
        let (expected, expected_complete) = expected_inputs(&chain);
        assert_eq!(actual, expected.as_slice());
        assert_eq!(actual_complete, expected_complete);

        let (body_actual, body_complete) = phase.value_inputs(body_id).expect("body inputs");
        assert_eq!(
            body_actual,
            &[ValueId::new(10).unwrap(), ValueId::new(20).unwrap()]
        );
        assert!(body_complete);
    }

    #[test]
    fn conjuncts_fast_path_nesting_and_spill_inputs_preserve_exact_semantics() {
        let mut table = MachinePropositions::default();
        let leaf_a = Proposition::Equal(scalar_for_value_id(5), scalar_for_value_id(2));
        let leaf_b = Proposition::LessThan(scalar_for_value_id(2), scalar_for_value_id(9));
        let leaf_c = Proposition::Truth;
        let a_id = table.intern_ref(&leaf_a);
        let nested = Proposition::Conjunction(vec![
            Proposition::Conjunction(vec![leaf_a.clone(), leaf_b.clone()]),
            leaf_c.clone(),
        ]);
        let nested_id = table.intern_ref(&nested);

        // Leaf fast path avoids conjunction expansion and preserves identity.
        let mut out = Vec::new();
        assert!(table.conjuncts(a_id, &mut out));
        assert_eq!(out, vec![leaf_a.clone()]);

        // Nested conjunction preserves left-to-right conjunct order.
        out.clear();
        assert!(table.conjuncts(nested_id, &mut out));
        assert_eq!(out, vec![leaf_a, leaf_b, leaf_c]);

        // Out-of-range PropId is refused.
        assert!(!table.conjuncts(PropId(999), &mut out));

        // Leaf proposition with >4 distinct ValueIds exercises spill-to-scratch path.
        let sum_left = IntegerMathTerm::Add(
            Box::new(IntegerMathTerm::Add(
                Box::new(IntegerMathTerm::embed(scalar_for_value_id(50)).unwrap()),
                Box::new(IntegerMathTerm::embed(scalar_for_value_id(10)).unwrap()),
            )),
            Box::new(IntegerMathTerm::embed(scalar_for_value_id(30)).unwrap()),
        );
        let sum_right = IntegerMathTerm::Add(
            Box::new(IntegerMathTerm::Add(
                Box::new(IntegerMathTerm::embed(scalar_for_value_id(20)).unwrap()),
                Box::new(IntegerMathTerm::embed(scalar_for_value_id(40)).unwrap()),
            )),
            Box::new(IntegerMathTerm::embed(scalar_for_value_id(10)).unwrap()),
        );
        let wide = Proposition::IntegerMathEqual(sum_left, sum_right);
        let wide_id = table.intern_ref(&wide);
        let (actual, complete) = table.value_inputs(wide_id).expect("wide inputs");
        let (expected, expected_complete) = expected_inputs(&wide);
        assert_eq!(actual, expected.as_slice());
        assert_eq!(complete, expected_complete);
    }

    #[test]
    fn wave_pack_and_cold_boxing_preserve_propositions_inputs_and_hashes() {
        use std::hash::BuildHasher;
        let hasher = ::arena::BuildIndexHasher;

        // Verify None vs Some(empty ColdPropositionColumns) hash identically.
        let bare = PropositionColumns::default();
        let with_empty_cold = PropositionColumns {
            cold: Some(Box::new(ColdPropositionColumns::default())),
            ..Default::default()
        };
        assert_eq!(hasher.hash_one(&bare), hasher.hash_one(&with_empty_cold));

        let mut hot_only = MachinePropositions::default();
        let eq = Proposition::Equal(scalar_for_value_id(1), scalar_for_value_id(2));
        let eq_id = hot_only.intern_ref(&eq);
        assert!(hot_only.columns.as_deref().unwrap().cold.is_none());
        hot_only.share_body();

        let mut with_cold = MachinePropositions::default();
        let case_subject = StructuralCaseSubject::new(PlaceId::new(1).unwrap(), Vec::new());
        let case_prop = Proposition::StructuralCaseMembership {
            subject: case_subject.clone(),
            case: StructuralCaseId::new(2).unwrap(),
        };
        let math_prop = Proposition::IntegerMathEqual(
            IntegerMathTerm::embed(scalar_for_value_id(3)).unwrap(),
            IntegerMathTerm::embed(scalar_for_value_id(4)).unwrap(),
        );
        let case_id = with_cold.intern_ref(&case_prop);
        let math_id = with_cold.intern_ref(&math_prop);
        with_cold.share_body();

        let shared_clone = with_cold.clone();
        let empty = MachinePropositions::default();

        let hashes_before = [
            hasher.hash_one(&hot_only),
            hasher.hash_one(&with_cold),
            hasher.hash_one(&shared_clone),
            hasher.hash_one(&empty),
        ];

        let mut wave = [hot_only, with_cold, shared_clone, empty];
        MachinePropositions::pack_wave(wave.iter_mut());
        assert!(wave.iter().all(MachinePropositions::is_packed));
        assert!(Arc::ptr_eq(
            wave[1].columns.as_ref().unwrap(),
            wave[2].columns.as_ref().unwrap()
        ));
        assert!(wave[3].columns.is_none());

        for (table, expected_hash) in wave.iter().zip(hashes_before) {
            assert_eq!(hasher.hash_one(table), expected_hash);
        }

        assert_eq!(wave[0].get(eq_id), Some(eq.clone()));
        assert_eq!(wave[0].lookup_existing(&eq), Some(eq_id));
        assert_eq!(wave[1].get(case_id), Some(case_prop.clone()));
        assert_eq!(wave[1].get(math_id), Some(math_prop.clone()));
        assert!(wave[1].lookup_case_subject(&case_subject).is_some());

        // Appending phase propositions after wave-pack keeps packed body intact.
        let extra = Proposition::LessThan(scalar_for_value_id(2), scalar_for_value_id(5));
        let extra_id = wave[0].intern_ref(&extra);
        assert_eq!(wave[0].get(extra_id), Some(extra.clone()));
        assert_eq!(wave[0].lookup_existing(&eq), Some(eq_id));
        assert_eq!(wave[0].lookup_existing(&extra), Some(extra_id));
    }
}
