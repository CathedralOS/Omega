// Equality transport and premise normalization at one program point, shared by
// proof search and private-input description. A taken Boolean comparison can
// expose another Boolean's value, including a join parameter: `(b == true) ==
// true` establishes `b == true` before a predicate about `b` crosses a call.
//
// `Known::prepare` flattens assumptions and semantic axioms in postorder,
// discharges implications whose premises are already known or hold by
// reflexivity or closed constant evaluation, and builds an acyclic `definitions`
// table (at most one definition per value, with operation definitions taking
// precedence over branch literals) so equality transport always terminates. A
// worklist (`normalize`) then applies `check_value_equality_denotation` and
// uses sparse per-value user lists (`ValueRows`) to revisit only affected
// predicates whenever a derived literal or integer alias appears. Every `Fact`
// keeps its `Origin` and caches its materialized `Arc<ProofNode>` in a
// `ProofCell` (inline for ordinary contexts, promoted to a shared `Arc` slab on
// branch splits) so proof reconstruction stays linear even across diamond
// transport chains.
//
// Submodules split the supporting storage and pipeline steps:
// - `value_rows`: bounds per-context tables to the active `ValueFamily`.
// - `normalization`: caches parent-branch simplified premises for case splits.
// - `facts`: `ProofValues`, `ProofCell`, `FactProp`, and `Fact` proof reconstruction.
// - `flattening`: premise flattening, closed evaluation, cycle detection, and scratch indexing.
// - `assembly`: `Known::prepare`, implication discharge, definition selection, and aliases.
// - `transport`: transitive equation selection and worklist/incremental normalization.

// Scope boundary: this module computes no new domain, authority, or assumption.
// Every derived fact carries its exact transport or elimination recipe, and
// final obligation discharge still verifies the reconstructed proof with the
// proof kernel.

mod assembly;
mod facts;
mod flattening;
mod normalization;
mod transport;
pub(crate) use transport::IncrementalBranchState;
mod value_rows {
    impl ValueFamily {
        // Keep large machine namespaces sparse. For a compact dense namespace
        // the immutable slot roster depends only on the first ID and length.
        pub(super) fn compact(values: ProofValues<'_>, cached: &mut Option<Self>) -> Option<Self> {
            let count = values.count();
            if count > SMALL_DENSE_MAX_SPAN {
                return None;
            }
            let first = values.identity(0)?.get();
            // Offset namespaces expose only named members through ValueRows.
            if first != 1 {
                return None;
            }
            let end = first.checked_add(count as u64)?;
            if values.identity(count - 1)?.get() != end - 1 {
                return None;
            }
            let namespace = first..end;
            if let Some(family) = cached
                && family.namespace == namespace
            {
                return Some(family.clone());
            }
            let family = Self {
                members: namespace
                    .clone()
                    .map(|raw| ValueId::new(raw).expect("dense proof identity"))
                    .collect(),
                namespace,
                index: FamilyIndex::Contiguous(first),
            };
            *cached = Some(family.clone());
            Some(family)
        }

        pub(super) fn definitions(self, mut rows: Vec<Option<usize>>) -> ValueRows<Option<usize>> {
            rows.resize(self.len(), None);
            ValueRows {
                family: self,
                rows,
                overflow: arena::InlineProbeTable::new(),
                default: None,
            }
        }
    }

    impl ValueRows<Option<usize>> {
        pub(super) fn into_empty_rows(self) -> Vec<Option<usize>> {
            super::cleared(self.rows)
        }
    }
    include!("value_rows.rs");
}

use std::collections::VecDeque;
use std::sync::{Arc, OnceLock};

use arena::IdTable;
use proof_admission::ProofNode;
use semantic_vocabulary::{Proposition, ScalarApplicationId, ScalarType, ValueId};
use terminal_check_tables::values::ValueRow;

pub(crate) use flattening::is_branch_fact;
pub(crate) use normalization::{BranchPreparation, NormalizedPremises};
pub(crate) use value_rows::{ValueFamily, ValueRows};

#[cfg(test)]
mod tests;

/// Declaration terms have logical inputs even when they have no executable
/// producer. The prover borrows their types from the owner supplying them.
#[derive(Clone, Copy)]
pub(crate) enum ProofValues<'a> {
    Machine(&'a terminal_check_tables::MachineValues),
    Rows(&'a IdTable<ValueId, ValueRow>),
    ScalarTypes(&'a [ScalarType]),
    #[cfg(test)]
    Range {
        start: u64,
        count: usize,
    },
}

/// A recipe for an ordinary proof evidence, owned by this preparation only.
/// Equations and derived facts cite fact positions instead of copying trees.
#[derive(Clone, Debug)]
enum Origin {
    Assumption(usize),
    SemanticAxiom(usize),
    PendingConjunct,
    Conjunction {
        parent: usize,
        conjunct: usize,
    },
    IntegerEquality {
        premise: usize,
    },
    TypedIntegerIdentity {
        premise: usize,
    },
    EqualitySymmetry {
        premise: usize,
    },
    ImplicationElimination {
        implication: usize,
        premise: usize,
    },
    /// Equalities of a term with itself, which hold by reflexivity alone.
    Reflexivity,
    /// A closed constant premise proved directly by primitive kernel rules.
    Closed(Arc<ProofNode>),
    Transport {
        premise: usize,
        equalities: Vec<usize>,
    },
}

/// Proof-node cell for a `Fact`: stays inline for ordinary non-splitting
/// provers (zero heap allocation) and promotes in one shared slab when a
/// prover forks split branches so sibling arms share identical `Arc<ProofNode>`
/// pointers.
#[derive(Debug)]
pub(super) enum ProofCell {
    Inline(OnceLock<Arc<ProofNode>>),
    Shared {
        table: Arc<[OnceLock<Arc<ProofNode>>]>,
        slot: usize,
    },
}

/// One hypothesis or conjunct, with enough origin to reconstruct its proof.
/// Borrowed input proposition or reference-counted derived proposition.
/// Keeping derived propositions behind `Arc` shrinks `Fact` and lets child
/// case-split branches inherit normalized disjunctions without deep cloning.
#[derive(Clone, Debug)]
enum FactProp<'source> {
    Borrowed(&'source Proposition),
    Shared(Arc<Proposition>),
}

#[derive(Debug)]
pub(crate) struct Fact<'source> {
    proposition: FactProp<'source>,
    origin: Origin,
    /// Conjuncts, derived transport chains, and inherited branch facts share
    /// one `OnceLock<Arc<ProofNode>>` slot so proof materialization stays linear.
    proof_cell: ProofCell,
    /// The index of a whole semantic axiom, cited by definition-bound rules.
    pub(crate) axiom: Option<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum DisjunctionOrigin {
    Assumption { index: usize, conjuncts: Vec<usize> },
    SemanticAxiom { index: usize, conjuncts: Vec<usize> },
}

/// Work owned by one fact-tree construction, never shared implicitly.
#[derive(Debug, Default)]
pub(crate) struct FactProofWork {
    #[cfg(test)]
    pub(crate) nodes: usize,
}

#[derive(Debug)]
pub(crate) struct Known<'source> {
    #[cfg(test)]
    pub(crate) normalization_checks: usize,
    pub(crate) facts: Vec<Fact<'source>>,
    /// Fact positions, in the original selected equation order.
    pub(crate) equations: Vec<usize>,
    /// The first checked definition of each value, retained from normalization
    /// so proof transport selects the same reachable equation family.
    pub(crate) definitions: ValueRows<Option<usize>>,
    /// `equations` followed by each compound integer equality an arrival
    /// supplied for a value nothing above defines, with `definitions`
    /// extended to cite them. Normalization never substitutes these: they
    /// stay premises for bound search. A goal the definitions alone cannot
    /// transport may still cite one, as `length == count - 0` from a match
    /// arm that read its window's length. Empty when there is none.
    pub(crate) arrival_equations: Vec<usize>,
    pub(crate) arrival_definitions: ValueRows<Option<usize>>,
    /// Keep the equation index built by normalization for this same proof context.
    pub(crate) transport: TransportInputs,
}

/// One context's reusable equation traversal. Queries clear only the preceding
/// reachable family, rather than allocating and zeroing the full roster again.
#[derive(Debug, Default)]
pub(crate) struct TransportInputs {
    used: Vec<bool>, // Per-equation visited flags; only indices drained from `selected` are reset between queries.
    pub(crate) selected: Vec<usize>, // Sorted indices into `equations` transitively referenced by the current proposition.
    pub(crate) matched: bool, // False when no equation matched and index `0` was pushed only to satisfy the transport rule.
    pending: Vec<usize>, // DFS worklist of equation indices whose RHS terms still need scanning.
    /// Sorted `(subject_hash, equation_index)` cache for non-`Value` equation
    /// subjects (`ScalarTerm::Application` and `ScalarTerm::StructuralRead`).
    /// Lookups verify exact subject equality against `facts[equations[index]]`.
    special_equations: Vec<(u64, usize)>,
    indexed_equations: usize, // High-water prefix of `equations` already scanned into `special_equations`.
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DefinitionSubject {
    Value(ValueId),
    Application(ScalarApplicationId, ScalarType),
}

const EMPTY_FACT_INDEX: u32 = u32::MAX;
const MAX_KNOWN_SCRATCH_CAPACITY: usize = 4096;

#[derive(Clone, Copy)]
struct FactHashSlot {
    hash: u64,
    index: u32,
}

const EMPTY_FACT_SLOT: FactHashSlot = FactHashSlot {
    hash: 0,
    index: EMPTY_FACT_INDEX,
};
const _: () = assert!(std::mem::size_of::<FactHashSlot>() == 16);

#[derive(Default)]
pub(crate) struct KnownScratch {
    spare_facts: Vec<Fact<'static>>,
    spare_equations: Vec<usize>,
    spare_arrivals: Vec<usize>,
    spare_definitions: Vec<Option<usize>>,
    spare_transport: TransportInputs,
    compact_family: Option<ValueFamily>,
    conjuncts: Vec<usize>,
    pending_implications: Vec<usize>,
    discharged_implications: Vec<bool>,
    next_pending: Vec<usize>,
    new_implications: Vec<usize>,
    fact_hash_slots: Vec<FactHashSlot>,
    fact_hash_dirty: Vec<u32>,
    queued: Vec<bool>,
    pending_queue: VecDeque<usize>,
    user_nodes: Vec<(u32, u32)>,
    user_drain: Vec<usize>,
    undefined_ids: Vec<ValueId>,
    deferred_storage_aliases: Vec<usize>,
    application_equations: Vec<usize>,
    selected_applications: Vec<(DefinitionSubject, usize)>,
    bool_states: Vec<(ValueId, u8)>,
    inactive_implications: Vec<bool>,
    fast_eq_map: Vec<Option<usize>>,
    fast_child_equations: Vec<usize>,
    family_members: Vec<ValueId>,
}

impl KnownScratch {
    pub(crate) fn trim_for_reuse(&mut self) {
        const RETAIN_LIMIT: usize = 1024;
        macro_rules! trim_vec_cap {
            ($field:expr) => {
                if $field.capacity() > RETAIN_LIMIT {
                    $field = Vec::new();
                } else {
                    $field.clear();
                }
            };
        }
        trim_vec_cap!(self.conjuncts);
        trim_vec_cap!(self.pending_implications);
        trim_vec_cap!(self.discharged_implications);
        trim_vec_cap!(self.next_pending);
        trim_vec_cap!(self.new_implications);
        trim_vec_cap!(self.fact_hash_slots);
        trim_vec_cap!(self.fact_hash_dirty);
        trim_vec_cap!(self.queued);
        if self.pending_queue.capacity() > RETAIN_LIMIT {
            self.pending_queue = VecDeque::new();
        } else {
            self.pending_queue.clear();
        }
        trim_vec_cap!(self.user_nodes);
        trim_vec_cap!(self.user_drain);
        trim_vec_cap!(self.undefined_ids);
        trim_vec_cap!(self.deferred_storage_aliases);
        trim_vec_cap!(self.application_equations);
        trim_vec_cap!(self.selected_applications);
        trim_vec_cap!(self.bool_states);
        trim_vec_cap!(self.inactive_implications);
        trim_vec_cap!(self.fast_eq_map);
        trim_vec_cap!(self.fast_child_equations);
    }
}

struct FactHashIndex<'scratch> {
    slots: &'scratch mut Vec<FactHashSlot>,
    dirty: &'scratch mut Vec<u32>,
    len: usize,
}

pub(crate) struct FactUserIndex {
    pub(crate) base_len: usize,
    heads: ValueRows<u32>,
    nodes: Vec<(u32, u32)>,
}

fn cleared<T>(mut buffer: Vec<T>) -> Vec<T> {
    if buffer.capacity() > 8192 {
        return Vec::new();
    }
    buffer.clear();
    buffer
}

impl KnownScratch {
    pub(crate) fn recycle(
        &mut self,
        facts: Vec<Fact<'_>>,
        equations: Vec<usize>,
        arrivals: Vec<usize>,
        definitions: ValueRows<Option<usize>>,
        transport: TransportInputs,
    ) {
        // Clearing drops every borrowed proposition. The in-place collector
        // can then reuse the allocation with a fresh source lifetime.
        self.spare_facts = cleared(facts)
            .into_iter()
            .map(|_| unreachable!("cleared fact buffer"))
            .collect();
        self.spare_equations = cleared(equations);
        self.spare_arrivals = cleared(arrivals);
        self.spare_definitions = definitions.into_empty_rows();
        self.spare_transport = TransportInputs {
            used: cleared(transport.used),
            selected: cleared(transport.selected),
            pending: cleared(transport.pending),
            special_equations: cleared(transport.special_equations),
            ..Default::default()
        };
    }
}
