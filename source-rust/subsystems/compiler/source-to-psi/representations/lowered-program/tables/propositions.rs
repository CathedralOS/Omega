// Hash-consed proposition arena for one machine's knowledge rows. Every
// `semantic_vocabulary::Proposition` interned here is flattened into compact
// `Node` rows referencing child `FactId`s, `TermId`s (`scalar`), erased math
// and identity operands (`operands`), and deduplicated slices (`arena`).
// Calling `share_body` freezes all body-phase arenas behind `Arc` so later
// contract/join phases append after the same prefix with stable `FactId`s and
// zero body cloning.
//
// Each interned node also records its sorted, deduplicated `ValueId`
// dependencies in the parallel `inputs` column (`SharedColumn<((Span, bool), terminal_psi::PropositionFeatures)>`)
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
use numerics::float_projection::FloatProjectionContractIdentity;
use numerics::float_semantics::FloatSemanticContractIdentity;
use semantic_vocabulary::{
    ContentConservation, FloatIntegerConversion, IeeeFloatComparisonKind, IeeeFloatFormat,
    IeeeFloatStructuralField, IntegerType, PlaceId, Proposition, PropositionId, StructuralCaseId,
    StructuralCaseSubject, StructuralTypeId, ValueId,
};
use std::sync::{Arc, OnceLock};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct PropId(u32);

impl PropId {
    pub fn offset(self) -> usize {
        self.0 as usize
    }
}

pub use PropId as FactId;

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
    Implication(FactId, FactId),
    Content(u32),
    Conversion(u32),
    FloatIntegerExact(u32),
    IntegerFloatExact(TermId, IeeeFloatFormat),
    Identity(u32),
    IsMere(FactId),
    Squash(FactId),
    Boxed(FactId),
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

/// Lowering needs no proposition columns until a machine is checked. Share
/// one empty arena, then detach the columns on the first write. A frozen
/// body retains its shared prefix when a later proof adds phase rows.
#[derive(Debug, Clone, Hash)]
pub struct MachinePropositions {
    columns: Arc<PropositionColumns>,
}

impl Default for MachinePropositions {
    fn default() -> Self {
        static EMPTY: OnceLock<Arc<PropositionColumns>> = OnceLock::new();
        Self {
            columns: Arc::clone(EMPTY.get_or_init(|| Arc::new(PropositionColumns::default()))),
        }
    }
}

#[derive(Debug, Clone, Default, Hash)]
struct PropositionColumns {
    rows: Rows<Node>,
    // Dense per-node value dependencies computed bottom-up once when a node is
    // first interned, so compound propositions reuse their children's slices.
    // The bool tracks whether `visit_value_ids` saw every operand (false for
    // opaque forms like `Atom` or `StructuralCaseMembership`).
    inputs: SharedColumn<((Span, bool), terminal_psi::PropositionFeatures)>, // Parallel to `rows`; pushed whenever `rows.intern` allocates a new ID.
    input_values: Slices<ValueId>, // Sorted, deduplicated `ValueId` slices addressed by `inputs`.
    members: Slices<FactId>,       // Child lists for `Node::Conjunction` and `Node::Disjunction`.
    terms: Terms,
    math: Mathematics,
    identities: Identities,
    subjects: Rows<StructuralCaseSubject>,
    float_fields: Rows<IeeeFloatStructuralField>,
    contents: Rows<ContentConservation>,
    conversions: Rows<Conversion>,
    float_int_exacts: Rows<(TermId, IntegerType)>,
    universals: Rows<(StructuralTypeId, PlaceId, FactId)>,
}

impl MachinePropositions {
    pub fn is_empty(&self) -> bool {
        self.columns.rows.len() == 0
    }

    pub fn share_body(&mut self) {
        if self.columns.rows.len() == 0 {
            return;
        }
        let columns = Arc::make_mut(&mut self.columns);
        columns.rows.share_body();
        columns.inputs.share_body();
        columns.input_values.share_body();
        columns.members.share_body();
        columns.terms.share_body();
        columns.math.share_body();
        columns.identities.share_body();
        columns.subjects.share_body();
        columns.float_fields.share_body();
        columns.contents.share_body();
        columns.conversions.share_body();
        columns.float_int_exacts.share_body();
        columns.universals.share_body();
    }

    pub fn intern(&mut self, value: Proposition) -> FactId {
        self.intern_ref(&value)
    }

    pub fn intern_ref(&mut self, value: &Proposition) -> FactId {
        let columns = Arc::make_mut(&mut self.columns);
        columns.intern_bounded(value, INLINE_RECURSION_DEPTH, &mut Vec::new())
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
        parts: &[FactId],
        scratch: &mut Vec<ValueId>,
    ) -> (Span, bool) {
        if parts.is_empty() {
            return (Span::EMPTY, true);
        }
        if let [only] = parts {
            return self
                .inputs
                .get(only.0)
                .expect("child proposition interned before parent")
                .0;
        }
        let mut complete = true;
        let mut single_span: Option<Span> = None;
        let mut needs_merge = false;
        for &child in parts {
            let (span, child_complete) = self
                .inputs
                .get(child.0)
                .expect("child proposition interned before parent")
                .0;
            complete &= child_complete;
            if span.is_empty() {
                continue;
            }
            match single_span {
                None => single_span = Some(span),
                Some(existing) if existing == span => {}
                Some(_) => needs_merge = true,
            }
        }
        let span = if !needs_merge {
            single_span.unwrap_or(Span::EMPTY)
        } else {
            scratch.clear();
            for &child in parts {
                let (span, _) = self
                    .inputs
                    .get(child.0)
                    .expect("child proposition interned before parent")
                    .0;
                if !span.is_empty() {
                    scratch.extend_from_slice(self.input_values.get(span));
                }
            }
            scratch.sort_unstable();
            scratch.dedup();
            self.input_values.intern(scratch)
        };
        (span, complete)
    }

    fn record_interned_node(
        &mut self,
        term: &Proposition,
        parts: &[FactId],
        node: Node,
        scratch: &mut Vec<ValueId>,
    ) -> FactId {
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
                | P::Universal { .. } => self.combine_child_inputs(parts, scratch),
                P::Truth | P::Falsehood => (Span::EMPTY, true),
                P::Atom(_)
                | P::CpuSupports(_)
                | P::IeeeFloatComparison { .. }
                | P::StructuralCaseMembership { .. }
                | P::ContentConservation(_) => (Span::EMPTY, false),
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
                    // them on the stack and only spill to `scratch` for wider terms.
                    let mut inline_value_ids = [ValueId::new(1).unwrap(); 4];
                    let mut inline_value_count = 0usize;
                    let mut using_spill_buffer = false;
                    let complete = term.visit_value_ids(|value_id| {
                        if using_spill_buffer {
                            scratch.push(value_id);
                        } else if inline_value_count < inline_value_ids.len() {
                            inline_value_ids[inline_value_count] = value_id;
                            inline_value_count += 1;
                        } else {
                            scratch.clear();
                            scratch.extend_from_slice(&inline_value_ids);
                            scratch.push(value_id);
                            using_spill_buffer = true;
                        }
                    });
                    let span = if using_spill_buffer {
                        scratch.sort_unstable();
                        scratch.dedup();
                        self.input_values.intern(scratch)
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
                    (span, complete)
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
        FactId(raw)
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
            P::IntegerMathEqual(left, right) => Node::MathEqual(
                self.math.find(left, &self.terms)?,
                self.math.find(right, &self.terms)?,
            ),
            P::IntegerMathLessThan(left, right) => Node::MathLessThan(
                self.math.find(left, &self.terms)?,
                self.math.find(right, &self.terms)?,
            ),
            P::IntegerMathLessOrEqual(left, right) => Node::MathLessOrEqual(
                self.math.find(left, &self.terms)?,
                self.math.find(right, &self.terms)?,
            ),
            P::IeeeFloatComparison {
                kind,
                format,
                left,
                right,
            } => Node::FloatFields(
                *kind,
                *format,
                self.float_fields.find(left)?,
                self.float_fields.find(right)?,
            ),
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
                Node::Case(self.subjects.find(subject)?, *case)
            }
            P::ContentConservation(content) => Node::Content(self.contents.find(content)?),
            P::FloatIntegerConversion(conversion) => Node::Conversion(self.conversions.find(&(
                self.terms.find(&conversion.source)?,
                self.terms.find(&conversion.result)?,
                conversion.projection,
                conversion.operation,
            ))?),
            P::IeeeFloatIntegerExact { source, target } => Node::FloatIntegerExact(
                self.float_int_exacts
                    .find(&(self.terms.find(source)?, *target))?,
            ),
            P::IntegerIeeeFloatExact { source, target } => {
                Node::IntegerFloatExact(self.terms.find(source)?, *target)
            }
            P::DeclarationIdentity(identity) => {
                Node::Identity(self.identities.find(identity, &self.terms)?)
            }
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
            } => Node::Universal(
                self.universals
                    .find(&(*carrier, *binder, child(0, body)?))?,
            ),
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
            P::IntegerMathEqual(left, right) => Node::MathEqual(
                self.math.intern(left, &mut self.terms),
                self.math.intern(right, &mut self.terms),
            ),
            P::IntegerMathLessThan(left, right) => Node::MathLessThan(
                self.math.intern(left, &mut self.terms),
                self.math.intern(right, &mut self.terms),
            ),
            P::IntegerMathLessOrEqual(left, right) => Node::MathLessOrEqual(
                self.math.intern(left, &mut self.terms),
                self.math.intern(right, &mut self.terms),
            ),
            P::IeeeFloatComparison {
                kind,
                format,
                left,
                right,
            } => Node::FloatFields(
                *kind,
                *format,
                self.float_fields.intern_ref(left),
                self.float_fields.intern_ref(right),
            ),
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
                Node::Case(self.subjects.intern_ref(subject), *case)
            }
            P::ContentConservation(content) => Node::Content(self.contents.intern_ref(content)),
            P::FloatIntegerConversion(conversion) => Node::Conversion(self.conversions.intern((
                self.terms.intern(&conversion.source),
                self.terms.intern(&conversion.result),
                conversion.projection,
                conversion.operation,
            ))),
            P::IeeeFloatIntegerExact { source, target } => Node::FloatIntegerExact(
                self.float_int_exacts
                    .intern((self.terms.intern(source), *target)),
            ),
            P::IntegerIeeeFloatExact { source, target } => {
                Node::IntegerFloatExact(self.terms.intern(source), *target)
            }
            P::DeclarationIdentity(identity) => {
                Node::Identity(self.identities.intern(identity, &mut self.terms))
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
        scratch: &mut Vec<ValueId>,
    ) -> FactId {
        use Proposition as P;
        if depth == 0 {
            return self.intern_iterative(term, scratch);
        }
        let next = depth - 1;
        match term {
            P::Conjunction(parts) | P::Disjunction(parts) => {
                let is_conj = matches!(term, P::Conjunction(_));
                if parts.len() <= 4 {
                    let mut inline = [FactId(0); 4];
                    for (slot, part) in inline.iter_mut().zip(parts) {
                        *slot = self.intern_bounded(part, next, scratch);
                    }
                    let slice = &inline[..parts.len()];
                    let span = self.members.intern(slice);
                    let node = if is_conj {
                        Node::Conjunction(span)
                    } else {
                        Node::Disjunction(span)
                    };
                    self.record_interned_node(term, slice, node, scratch)
                } else {
                    let mut ids = Vec::with_capacity(parts.len());
                    for part in parts {
                        ids.push(self.intern_bounded(part, next, scratch));
                    }
                    let span = self.members.intern(&ids);
                    let node = if is_conj {
                        Node::Conjunction(span)
                    } else {
                        Node::Disjunction(span)
                    };
                    self.record_interned_node(term, &ids, node, scratch)
                }
            }
            P::Implication {
                premise,
                conclusion,
            } => {
                let premise_id = self.intern_bounded(premise, next, scratch);
                let conclusion_id = self.intern_bounded(conclusion, next, scratch);
                self.record_interned_node(
                    term,
                    &[premise_id, conclusion_id],
                    Node::Implication(premise_id, conclusion_id),
                    scratch,
                )
            }
            P::IsMere(body) => {
                let body_id = self.intern_bounded(body, next, scratch);
                self.record_interned_node(term, &[body_id], Node::IsMere(body_id), scratch)
            }
            P::Squash(body) => {
                let body_id = self.intern_bounded(body, next, scratch);
                self.record_interned_node(term, &[body_id], Node::Squash(body_id), scratch)
            }
            P::Boxed(body) => {
                let body_id = self.intern_bounded(body, next, scratch);
                self.record_interned_node(term, &[body_id], Node::Boxed(body_id), scratch)
            }
            P::Universal {
                carrier,
                binder,
                body,
            } => {
                let body_id = self.intern_bounded(body, next, scratch);
                let row = self.universals.intern((*carrier, *binder, body_id));
                self.record_interned_node(term, &[body_id], Node::Universal(row), scratch)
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
                self.record_interned_node(term, &[], node, scratch)
            }
        }
    }

    #[cold]
    fn intern_iterative(&mut self, value: &Proposition, scratch: &mut Vec<ValueId>) -> FactId {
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
                } => Node::Universal(self.universals.intern((*carrier, *binder, parts[0]))),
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
            let id = self.record_interned_node(term, parts, node, scratch);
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
            Node::MathEqual(left, right) => P::IntegerMathEqual(
                self.math.term(left, &self.terms),
                self.math.term(right, &self.terms),
            ),
            Node::MathLessThan(left, right) => P::IntegerMathLessThan(
                self.math.term(left, &self.terms),
                self.math.term(right, &self.terms),
            ),
            Node::MathLessOrEqual(left, right) => P::IntegerMathLessOrEqual(
                self.math.term(left, &self.terms),
                self.math.term(right, &self.terms),
            ),
            Node::FloatFields(kind, format, left, right) => P::IeeeFloatComparison {
                kind,
                format,
                left: self.float_fields.get(left).clone(),
                right: self.float_fields.get(right).clone(),
            },
            Node::FloatScalars(kind, format, left, right) => P::ScalarIeeeFloatComparison {
                kind,
                format,
                left: self.terms.term(left),
                right: self.terms.term(right),
            },
            Node::Case(subject, case) => P::StructuralCaseMembership {
                subject: self.subjects.get(subject).clone(),
                case,
            },
            Node::Content(id) => P::ContentConservation(self.contents.get(id).clone()),
            Node::Conversion(id) => {
                let (source, result, projection, operation) = *self.conversions.get(id);
                P::FloatIntegerConversion(Box::new(FloatIntegerConversion {
                    source: self.terms.term(source),
                    result: self.terms.term(result),
                    projection,
                    operation,
                }))
            }
            Node::FloatIntegerExact(row) => {
                let (id, target) = *self.float_int_exacts.get(row);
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
                P::DeclarationIdentity(self.identities.value(identity, &self.terms))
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

    fn get_bounded(&self, id: FactId, depth: u8) -> Proposition {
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
                let (carrier, binder, body_id) = *self.universals.get(row);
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
    fn get_iterative(&self, id: FactId) -> Proposition {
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
                Node::Universal(row) => work.push(self.universals.get(row).2),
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
                        let (carrier, binder, _) = *self.universals.get(row);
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
        self.columns.features(id)
    }

    /// Only the left scalar leaf is read. A defining right-hand expression
    /// was checked for self-reference when the equality was interned.
    pub fn defined_value(&self, id: PropId) -> Option<ValueId> {
        if !self.features(id)?.defines_value {
            return None;
        }
        let Node::Equal(left, _) = *self.columns.rows.get(id.0) else {
            unreachable!("only an equality defines a value")
        };
        self.columns.terms.as_value_id(left)
    }

    /// A copy between distinct values can be peeled too, even though it
    /// does not count as a defining expression in PropositionFeatures.
    pub fn equal_lhs_value_not_in_rhs(&self, id: PropId) -> Option<ValueId> {
        let (left, right) = self.view(id)?.equality()?;
        let value = self.columns.terms.as_value_id(left)?;
        if let Some(other) = self.columns.terms.as_value_id(right) {
            return (other != value).then_some(value);
        }
        self.features(id)?.defines_value.then_some(value)
    }

    pub fn scalar_view(&self, id: TermId) -> Option<ScalarTermView> {
        self.columns.terms.view(id)
    }
    pub fn lookup_scalar(&self, term: &semantic_vocabulary::ScalarTerm) -> Option<TermId> {
        self.columns.terms.find(term)
    }
    pub fn lookup_existing(&self, value: &Proposition) -> Option<PropId> {
        self.columns.find(value, INLINE_RECURSION_DEPTH)
    }

    pub fn view(&self, id: PropId) -> Option<FactView<'_>> {
        if id.offset() >= self.columns.rows.len() {
            return None;
        }
        Some(match *self.columns.rows.get(id.0) {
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
            Node::Conjunction(span) => FactView::Conjunction(self.columns.members.get(span)),
            Node::Disjunction(span) => FactView::Disjunction(self.columns.members.get(span)),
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

    pub fn value_inputs(&self, id: FactId) -> Option<(&[ValueId], bool)> {
        let ((span, complete), _) = self.columns.inputs.get(id.0)?;
        Some((self.columns.input_values.get(span), complete))
    }

    pub fn get(&self, id: FactId) -> Option<Proposition> {
        if id.0 as usize >= self.columns.rows.len() {
            return None;
        }
        Some(self.columns.get_bounded(id, INLINE_RECURSION_DEPTH))
    }

    pub fn is_declaration_identity(&self, id: FactId) -> bool {
        (id.0 as usize) < self.columns.rows.len()
            && matches!(self.columns.rows.get(id.0), Node::Identity(_))
    }

    /// Preserve conjunct order while extracting just the premises consumed by
    /// entry inference. Parent conjunctions stay in the arena.
    pub fn conjuncts(&self, id: FactId, output: &mut Vec<Proposition>) -> bool {
        let columns = &self.columns;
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
        fact: FactId,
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
        assert!(Arc::ptr_eq(&shared.columns, &table.columns));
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
    fn empty_columns_are_shared_until_the_first_fact() {
        let empty = MachinePropositions::default();
        let mut first = MachinePropositions::default();
        first.share_body();
        assert!(Arc::ptr_eq(&empty.columns, &first.columns));

        let id = first.intern(Proposition::Truth);
        assert_eq!(id.offset(), 0);
        assert!(!Arc::ptr_eq(&empty.columns, &first.columns));
        assert_eq!(empty.get(id), None);
        let another = MachinePropositions::default();
        assert!(Arc::ptr_eq(&empty.columns, &another.columns));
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
        assert_eq!(original_hash, hasher.hash_one(original.columns.as_ref()));

        let mut edited = original.clone();
        assert!(Arc::ptr_eq(&original.columns, &edited.columns));
        let second = edited.intern(Proposition::Falsehood);
        assert!(!Arc::ptr_eq(&original.columns, &edited.columns));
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
            hasher.hash_one(edited.columns.as_ref())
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
        let case_prop = Proposition::StructuralCaseMembership {
            subject: StructuralCaseSubject::new(PlaceId::new(1).expect("place id"), Vec::new()),
            case: StructuralCaseId::new(2).expect("case id"),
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

        for prop in &samples {
            let id = table.intern_ref(prop);
            assert_eq!(table.lookup_existing(prop), Some(id));
            let (actual, actual_complete) = table.value_inputs(id).expect("inputs recorded");
            let (expected, expected_complete) = expected_inputs(prop);
            assert_eq!(actual, expected.as_slice(), "values mismatch for {prop:?}");
            assert_eq!(
                actual_complete, expected_complete,
                "completeness mismatch for {prop:?}"
            );
            assert_eq!(table.get(id).as_ref(), Some(prop));
        }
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

        // Out-of-range FactId is refused.
        assert!(!table.conjuncts(FactId(999), &mut out));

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
}
