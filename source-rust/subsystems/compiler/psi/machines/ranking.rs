// Support module defining lexicographic natural-number ranking witnesses for cyclic SCCs.

use arena::{Arena, HandleSpan};
use semantic_vocabulary::{BlockId, EdgeId, IntegerType, ValueId};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalRankedScc {
    Natural(Vec<TerminalNaturalCycle>),
    SynchronizationRetry(Vec<TerminalSynchronizationRetryCycle>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalSynchronizationRetryCycle {
    pub blocks: Vec<BlockId>,
    pub edges: Vec<TerminalSynchronizationRetryEdge>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TerminalSynchronizationRetryEdge {
    pub edge: EdgeId,
    pub source: BlockId,
    pub target: BlockId,
    pub kind: TerminalSynchronizationRetryKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TerminalSynchronizationRetryKind {
    ControlFlow,
    ParkedWait,
    CompareExchangeContention,
}

#[derive(Debug, Clone)]
pub struct TerminalNaturalCycle {
    pub observations: Arena<TerminalIntegerRankValue>, // Backing arena for every `HandleSpan` in `ranks` and `edges`.
    pub ranks: Vec<TerminalBlockNaturalRank>, // Every block rank must match the tuple arity and integer types of `ranks[0]`.
    pub edges: Vec<TerminalNaturalRankEdge>, // Back-edges and cycle-internal transitions with preserving or strict decrease.
}

impl TerminalNaturalCycle {
    // Reject spans whose length or integer-type signature drifts from the
    // cycle's first block rank so lexicographic comparisons stay well-typed.
    pub fn rank_values(
        &self,
        values: HandleSpan<TerminalIntegerRankValue>,
    ) -> Option<&[TerminalIntegerRankValue]> {
        let signature = self.observations.span(self.ranks.first()?.values)?;
        let values = self.observations.span(values)?;
        if signature.is_empty() || values.len() != signature.len() {
            return None;
        }
        if std::ptr::eq(values.as_ptr(), signature.as_ptr())
            || values
                .iter()
                .zip(signature)
                .all(|(value, expected)| value.integer_type == expected.integer_type)
        {
            Some(values)
        } else {
            None
        }
    }

    pub fn scalar_rank_value(
        &self,
        values: HandleSpan<TerminalIntegerRankValue>,
    ) -> Option<&TerminalIntegerRankValue> {
        let [value] = self.rank_values(values)? else {
            return None;
        };
        Some(value)
    }
}

// Compare resolved observation slices rather than raw arena handle offsets so
// logically identical cycles compare equal regardless of insertion order.
impl PartialEq for TerminalNaturalCycle {
    fn eq(&self, other: &Self) -> bool {
        self.ranks.len() == other.ranks.len()
            && self.edges.len() == other.edges.len()
            && self.ranks.iter().zip(&other.ranks).all(|(left, right)| {
                left.block == right.block
                    && self.observations.span(left.values) == other.observations.span(right.values)
            })
            && self.edges.iter().zip(&other.edges).all(|(left, right)| {
                left.edge == right.edge
                    && left.source == right.source
                    && left.target == right.target
                    && left.comparison == right.comparison
                    && self.observations.span(left.successor_ranks)
                        == other.observations.span(right.successor_ranks)
            })
    }
}
impl Eq for TerminalNaturalCycle {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TerminalIntegerRankValue {
    pub integer_type: IntegerType,
    pub value: ValueId,
}

impl Default for TerminalIntegerRankValue {
    fn default() -> Self {
        Self {
            integer_type: IntegerType::supported_address_representation(),
            value: ValueId::FIRST,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TerminalBlockNaturalRank {
    pub block: BlockId,
    pub values: HandleSpan<TerminalIntegerRankValue>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TerminalNaturalRankEdge {
    pub edge: EdgeId,
    pub source: BlockId,
    pub target: BlockId,
    pub successor_ranks: HandleSpan<TerminalIntegerRankValue>,
    pub comparison: TerminalNaturalRankComparison,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TerminalNaturalRankComparison {
    Preserving,
    Strict,
}
