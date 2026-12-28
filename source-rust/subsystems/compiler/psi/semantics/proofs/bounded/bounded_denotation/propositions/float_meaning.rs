// Proof-producing e-graph and closed-operation kernel witnesses for float meaning normalization.

use std::collections::VecDeque;
use std::hash::BuildHasher;

use arena::BuildIndexHasher;
use mathematical_kernel::arithmetic::bin_int_literal;
use mathematical_kernel::arithmetic::bin_pos_literal;
use numerics::float_projection::FloatProjectionContractIdentity;
use numerics::float_semantics::{
    FloatFormat, FloatMeaning, FloatSemanticContractIdentity, FloatSemanticName,
    FloatSemanticOperand, FloatSemanticOperation, FloatSemanticResult, FloatSemanticValueKind,
};
use semantic_vocabulary::{
    ClauseIdentity, FloatMeaningClauseOperand, FloatMeaningClauseValue, IeeeFloatFormat,
    IeeeFloatValue, IntegerMathLiteral, IntegerValue, Proposition, ScalarTerm,
};

use super::equality::Equation;
use super::*;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum RawOperand {
    Format(IeeeFloatFormat),
    Meaning(usize),
    Integer(ScalarTerm),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum RawValue {
    Literal(IeeeFloatValue),
    Projection(ScalarTerm, FloatProjectionContractIdentity),
    Application {
        contract: FloatSemanticContractIdentity,
        format: IeeeFloatFormat,
        operands: Vec<RawOperand>,
    },
}

impl RawValue {
    fn format(&self) -> IeeeFloatFormat {
        match self {
            Self::Literal(literal) => literal.format(),
            Self::Projection(source, _) => source
                .scalar_type()
                .as_ieee_float()
                .expect("validated float projection"),
            Self::Application { format, .. } => *format,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct CanonAppKey {
    contract: FloatSemanticContractIdentity,
    format: IeeeFloatFormat,
    operands: Vec<RawOperand>,
}

#[derive(Debug, Clone)]
enum MergeReason {
    Premise {
        index: usize,
    },
    LiteralProjection,
    Congruence,
    MultiplyThenAdd,
    WidenNarrowRoundtrip {
        source: usize,
    },
    ClosedEval {
        meaning_literals: Vec<usize>,
        result: IeeeFloatValue,
    },
}

#[derive(Debug, Clone)]
struct ProofEdge {
    left: usize,
    right: usize,
    reason: MergeReason,
}

const NO_LIST_NODE: u32 = u32::MAX;

// Proof-producing congruence closure for `ProofRule::FloatMeaningNormalization`.
//
// We mirror the exact normalization rules checked by
// `check_float_meaning_normalization`, while retaining every raw node's exact
// kernel `TermHandle` and an acyclic timestamped proof forest so every merged
// pair extracts a checked `mathematical-kernel` identity term with zero
// `rule_instance` or `CoreLaw` assumptions.
struct FloatMeaningEGraph {
    values: Vec<RawValue>,
    terms: Vec<TermHandle>,
    raw_buckets: Vec<u32>, // Power-of-two open-addressed table storing `id + 1` (0 = empty), keyed by `values[id]`.
    parents: Vec<usize>,
    sizes: Vec<usize>,
    user_head: Vec<u32>, // Intrusive singly-linked user list per e-class root (`NO_LIST_NODE` = empty).
    user_tail: Vec<u32>,
    user_nodes: Vec<(usize, u32)>,
    literals: Vec<Option<(IeeeFloatValue, usize)>>, // Canonical literal value and its node id per e-class root.
    represented: Vec<bool>, // True once the class contains a literal or source projection in its format.
    key_buckets: Vec<u32>, // Power-of-two open-addressed table storing `id + 1` (0 = empty), with backward-shift deletion.
    key_count: usize,
    active_keys: Vec<Option<CanonAppKey>>,
    pending: VecDeque<usize>,
    queued: Vec<bool>,
    proof_edges: Vec<ProofEdge>, // Append-only merge log; edge indices act as timestamps to keep proof extraction acyclic.
    adj_head: Vec<u32>, // Intrusive proof-forest adjacency list per node (`NO_LIST_NODE` = empty).
    adj_nodes: Vec<(usize, usize, u32)>,
    edge_proofs: Vec<Option<TermHandle>>, // Memoized kernel evidence per proof edge index.
    convert: FloatSemanticContractIdentity,
    multiply_then_add: FloatSemanticContractIdentity,
    multiply: FloatSemanticContractIdentity,
    add: FloatSemanticContractIdentity,
}

impl FloatMeaningEGraph {
    fn new() -> Result<Self, BoundedDenotationError> {
        use FloatSemanticValueKind::{Format, Meaning};
        let lookup = |name: &str, params: &[FloatSemanticValueKind]| {
            FloatSemanticOperation::from_source_identity("FloatSemantics", name, params, Meaning)
                .map(|operation| operation.contract_identity())
                .ok_or(BoundedDenotationError::Unsupported(
                    "missing float semantic catalog operation",
                ))
        };
        Ok(Self {
            values: Vec::new(),
            terms: Vec::new(),
            raw_buckets: Vec::new(),
            parents: Vec::new(),
            sizes: Vec::new(),
            user_head: Vec::new(),
            user_tail: Vec::new(),
            user_nodes: Vec::new(),
            literals: Vec::new(),
            represented: Vec::new(),
            key_buckets: Vec::new(),
            key_count: 0,
            active_keys: Vec::new(),
            pending: VecDeque::new(),
            queued: Vec::new(),
            proof_edges: Vec::new(),
            adj_head: Vec::new(),
            adj_nodes: Vec::new(),
            edge_proofs: Vec::new(),
            convert: lookup("convert", &[Format, Meaning])?,
            multiply_then_add: lookup("multiply_then_add", &[Format, Meaning, Meaning, Meaning])?,
            multiply: lookup("multiply", &[Format, Meaning, Meaning])?,
            add: lookup("add", &[Format, Meaning, Meaning])?,
        })
    }

    #[inline]
    fn push_user(&mut self, class_root: usize, user_id: usize) {
        let node_index = self.user_nodes.len() as u32;
        self.user_nodes.push((user_id, NO_LIST_NODE));
        let prev_tail = self.user_tail[class_root];
        if prev_tail == NO_LIST_NODE {
            self.user_head[class_root] = node_index;
        } else {
            self.user_nodes[prev_tail as usize].1 = node_index;
        }
        self.user_tail[class_root] = node_index;
    }

    #[inline]
    fn push_adj(&mut self, from_value: usize, to_value: usize, proof_edge_index: usize) {
        let node_index = self.adj_nodes.len() as u32;
        let next = self.adj_head[from_value];
        self.adj_nodes.push((to_value, proof_edge_index, next));
        self.adj_head[from_value] = node_index;
    }

    fn root(&mut self, value_index: usize) -> usize {
        let mut root_index = value_index;
        while self.parents[root_index] != root_index {
            root_index = self.parents[root_index];
        }
        let mut node_index = value_index;
        while self.parents[node_index] != root_index {
            let previous_parent = self.parents[node_index];
            self.parents[node_index] = root_index;
            node_index = previous_parent;
        }
        root_index
    }

    fn queue(&mut self, value: usize) {
        if !self.queued[value] {
            self.pending.push_back(value);
            self.queued[value] = true;
        }
    }

    fn join(&mut self, left_value_index: usize, right_value_index: usize, reason: MergeReason) {
        let mut left_root_index = self.root(left_value_index);
        let mut right_root_index = self.root(right_value_index);
        if left_root_index == right_root_index {
            return;
        }
        let proof_edge_index = self.proof_edges.len();
        self.proof_edges.push(ProofEdge {
            left: left_value_index,
            right: right_value_index,
            reason,
        });
        self.edge_proofs.push(None);
        self.push_adj(left_value_index, right_value_index, proof_edge_index);
        self.push_adj(right_value_index, left_value_index, proof_edge_index);

        if self.sizes[left_root_index] < self.sizes[right_root_index] {
            std::mem::swap(&mut left_root_index, &mut right_root_index);
        }
        self.parents[right_root_index] = left_root_index;
        self.sizes[left_root_index] += self.sizes[right_root_index];

        let gains_literal =
            self.literals[left_root_index].is_none() && self.literals[right_root_index].is_some();
        let gains_representation =
            !self.represented[left_root_index] && self.represented[right_root_index];
        if gains_literal {
            self.literals[left_root_index] = self.literals[right_root_index];
        }
        self.represented[left_root_index] |= self.represented[right_root_index];
        if gains_literal || gains_representation {
            let mut cursor = self.user_head[left_root_index];
            while cursor != NO_LIST_NODE {
                let (user, next) = self.user_nodes[cursor as usize];
                self.queue(user);
                cursor = next;
            }
        }
        let right_head = self.user_head[right_root_index];
        if right_head != NO_LIST_NODE {
            let right_tail = self.user_tail[right_root_index];
            self.user_head[right_root_index] = NO_LIST_NODE;
            self.user_tail[right_root_index] = NO_LIST_NODE;
            let mut cursor = right_head;
            while cursor != NO_LIST_NODE {
                let (user, next) = self.user_nodes[cursor as usize];
                self.queue(user);
                cursor = next;
            }
            let left_tail = self.user_tail[left_root_index];
            if left_tail == NO_LIST_NODE {
                self.user_head[left_root_index] = right_head;
            } else {
                self.user_nodes[left_tail as usize].1 = right_head;
            }
            self.user_tail[left_root_index] = right_tail;
        }
    }

    fn canonical_app_key(
        &mut self,
        contract: FloatSemanticContractIdentity,
        format: IeeeFloatFormat,
        operands: &[RawOperand],
    ) -> CanonAppKey {
        CanonAppKey {
            contract,
            format,
            operands: operands
                .iter()
                .map(|operand| match operand {
                    RawOperand::Format(format) => RawOperand::Format(*format),
                    RawOperand::Meaning(id) => RawOperand::Meaning(self.root(*id)),
                    RawOperand::Integer(scalar) => RawOperand::Integer(scalar.clone()),
                })
                .collect(),
        }
    }

    #[inline]
    fn hash_raw(value: &RawValue) -> usize {
        BuildIndexHasher.hash_one(value) as usize
    }

    #[inline]
    fn hash_key(key: &CanonAppKey) -> usize {
        BuildIndexHasher.hash_one(key) as usize
    }

    fn find_raw(&self, value: &RawValue) -> Option<usize> {
        if self.raw_buckets.is_empty() {
            return None;
        }
        let mask = self.raw_buckets.len() - 1;
        let mut slot = Self::hash_raw(value) & mask;
        loop {
            let stored = self.raw_buckets[slot];
            if stored == 0 {
                return None;
            }
            let id = (stored - 1) as usize;
            if self.values[id] == *value {
                return Some(id);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert_raw_index(&mut self, id: usize) {
        if self.raw_buckets.is_empty() {
            self.raw_buckets = vec![0u32; 32];
        } else if self.values.len() * 4 >= self.raw_buckets.len() * 3 {
            let next_cap = self.raw_buckets.len() * 2;
            let mut buckets = vec![0u32; next_cap];
            let mask = next_cap - 1;
            for (existing_id, value) in self.values.iter().enumerate() {
                let mut slot = Self::hash_raw(value) & mask;
                while buckets[slot] != 0 {
                    slot = (slot + 1) & mask;
                }
                buckets[slot] = (existing_id + 1) as u32;
            }
            self.raw_buckets = buckets;
            return;
        }
        let mask = self.raw_buckets.len() - 1;
        let mut slot = Self::hash_raw(&self.values[id]) & mask;
        while self.raw_buckets[slot] != 0 {
            slot = (slot + 1) & mask;
        }
        self.raw_buckets[slot] = (id + 1) as u32;
    }

    fn rehash_keys(&mut self, next_cap: usize) {
        let mut buckets = vec![0u32; next_cap];
        let mask = next_cap - 1;
        for &stored in &self.key_buckets {
            if stored == 0 {
                continue;
            }
            let id = (stored - 1) as usize;
            let key = self.active_keys[id]
                .as_ref()
                .expect("indexed e-graph node has active key");
            let mut slot = Self::hash_key(key) & mask;
            while buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            buckets[slot] = stored;
        }
        self.key_buckets = buckets;
    }

    fn insert_key_or_existing(&mut self, id: usize) -> Option<usize> {
        if self.key_buckets.is_empty() {
            self.key_buckets = vec![0u32; 32];
        } else if (self.key_count + 1) * 4 >= self.key_buckets.len() * 3 {
            let next_cap = self.key_buckets.len() * 2;
            self.rehash_keys(next_cap);
        }
        let key = self.active_keys[id]
            .as_ref()
            .expect("inserted e-graph node has active key");
        let mask = self.key_buckets.len() - 1;
        let mut slot = Self::hash_key(key) & mask;
        loop {
            let stored = self.key_buckets[slot];
            if stored == 0 {
                self.key_buckets[slot] = (id + 1) as u32;
                self.key_count += 1;
                return None;
            }
            let other = (stored - 1) as usize;
            if self.active_keys[other].as_ref() == Some(key) {
                return Some(other);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn remove_key_if_owner(&mut self, id: usize) {
        if self.key_buckets.is_empty() {
            return;
        }
        let Some(old_key) = self.active_keys[id].as_ref() else {
            return;
        };
        let mask = self.key_buckets.len() - 1;
        let mut slot = Self::hash_key(old_key) & mask;
        loop {
            let stored = self.key_buckets[slot];
            if stored == 0 {
                return;
            }
            let other = (stored - 1) as usize;
            if other == id {
                self.key_count -= 1;
                let mut empty = slot;
                let mut cursor = (empty + 1) & mask;
                loop {
                    let cur_stored = self.key_buckets[cursor];
                    if cur_stored == 0 {
                        self.key_buckets[empty] = 0;
                        return;
                    }
                    let cur_id = (cur_stored - 1) as usize;
                    let cur_key = self.active_keys[cur_id]
                        .as_ref()
                        .expect("indexed e-graph node has active key");
                    let home = Self::hash_key(cur_key) & mask;
                    if empty.wrapping_sub(home) & mask < cursor.wrapping_sub(home) & mask {
                        self.key_buckets[empty] = cur_stored;
                        empty = cursor;
                    }
                    cursor = (cursor + 1) & mask;
                }
            }
            if self.active_keys[other].as_ref() == Some(old_key) {
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn intern(
        &mut self,
        denotation: &mut Denotation,
        value: RawValue,
    ) -> Result<usize, BoundedDenotationError> {
        if let Some(existing) = self.find_raw(&value) {
            return Ok(existing);
        }
        let term = match &value {
            RawValue::Literal(literal) => denotation.ieee_literal_meaning_term(*literal)?,
            RawValue::Projection(source, _) => denotation.projected_float(source)?,
            RawValue::Application {
                contract,
                format,
                operands,
            } => {
                let mut meaning_arg_formats = Vec::with_capacity(operands.len());
                let mut argument_terms = Vec::with_capacity(operands.len());
                for operand in operands {
                    match operand {
                        RawOperand::Format(_) => {}
                        RawOperand::Meaning(id) => {
                            meaning_arg_formats.push(self.values[*id].format());
                            argument_terms.push(self.terms[*id]);
                        }
                        RawOperand::Integer(source) => {
                            argument_terms.push(denotation.fixed_scalar_term(source)?);
                        }
                    }
                }
                denotation
                    .denote_float_meaning_application(
                        *contract,
                        *format,
                        &meaning_arg_formats,
                        &argument_terms,
                    )?
                    .ok_or(BoundedDenotationError::Unsupported(
                        "float meaning application denotation",
                    ))?
            }
        };

        let id = self.values.len();
        self.parents.push(id);
        self.sizes.push(1);
        self.user_head.push(NO_LIST_NODE);
        self.user_tail.push(NO_LIST_NODE);
        self.queued.push(false);
        self.active_keys.push(None);
        self.adj_head.push(NO_LIST_NODE);
        self.literals.push(match &value {
            RawValue::Literal(literal) => Some((*literal, id)),
            RawValue::Projection(..) | RawValue::Application { .. } => None,
        });
        self.represented.push(matches!(
            &value,
            RawValue::Projection(..) | RawValue::Literal(_)
        ));
        let mut inline_srcs = [0usize; 4];
        let mut inline_src_len = 0usize;
        let mut overflow_srcs = Vec::new();
        let mut is_app = false;
        let mut proj_lit = None;
        match &value {
            RawValue::Application { operands, .. } => {
                is_app = true;
                for operand in operands {
                    if let RawOperand::Meaning(source_node) = *operand {
                        if inline_src_len < inline_srcs.len() {
                            inline_srcs[inline_src_len] = source_node;
                            inline_src_len += 1;
                        } else {
                            overflow_srcs.push(source_node);
                        }
                    }
                }
            }
            RawValue::Projection(ScalarTerm::IeeeFloatLiteral(raw), _) => {
                proj_lit = Some(*raw);
            }
            RawValue::Projection(..) | RawValue::Literal(_) => {}
        }

        self.terms.push(term);
        self.values.push(value);
        self.insert_raw_index(id);

        if is_app {
            for &source_node in inline_srcs[..inline_src_len]
                .iter()
                .chain(overflow_srcs.iter())
            {
                let root_node = self.root(source_node);
                self.push_user(root_node, id);
            }
            self.queue(id);
        } else if let Some(raw) = proj_lit {
            let canon = canonical_literal(raw);
            let lit_id = self.intern(denotation, RawValue::Literal(canon))?;
            self.join(id, lit_id, MergeReason::LiteralProjection);
        }
        Ok(id)
    }

    fn import_clause(
        &mut self,
        denotation: &mut Denotation,
        clause: &ClauseIdentity,
    ) -> Result<(usize, usize), BoundedDenotationError> {
        let mut nodes = Vec::with_capacity(clause.values.len());
        for row in clause.float_meaning_rows() {
            let value = match row {
                FloatMeaningClauseValue::Projection { source, contract } => {
                    RawValue::Projection(source.clone(), *contract)
                }
                FloatMeaningClauseValue::Application {
                    contract,
                    format,
                    operands,
                } => RawValue::Application {
                    contract: *contract,
                    format: *format,
                    operands: operands
                        .iter()
                        .map(|operand| match operand {
                            FloatMeaningClauseOperand::Format(format) => {
                                RawOperand::Format(*format)
                            }
                            FloatMeaningClauseOperand::Meaning(slot) => {
                                RawOperand::Meaning(nodes[slot.0 as usize])
                            }
                            FloatMeaningClauseOperand::Integer(source) => {
                                RawOperand::Integer(source.clone())
                            }
                        })
                        .collect(),
                },
            };
            nodes.push(self.intern(denotation, value)?);
        }
        Ok((nodes[clause.left as usize], nodes[clause.right as usize]))
    }

    fn finish(&mut self, denotation: &mut Denotation) -> Result<(), BoundedDenotationError> {
        while let Some(id) = self.pending.pop_front() {
            self.queued[id] = false;
            let RawValue::Application {
                contract,
                format,
                operands,
            } = self.values[id].clone()
            else {
                continue;
            };
            let key = self.canonical_app_key(contract, format, &operands);
            if self.active_keys[id].as_ref() != Some(&key) {
                self.remove_key_if_owner(id);
                self.active_keys[id] = Some(key);
                if let Some(other) = self.insert_key_or_existing(id)
                    && other != id
                {
                    self.join(id, other, MergeReason::Congruence);
                }
            }

            if contract == self.multiply_then_add
                && let [
                    RawOperand::Format(target),
                    RawOperand::Meaning(left),
                    RawOperand::Meaning(right),
                    RawOperand::Meaning(addend),
                ] = operands.as_slice()
            {
                let product = self.intern(
                    denotation,
                    RawValue::Application {
                        contract: self.multiply,
                        format: *target,
                        operands: vec![
                            RawOperand::Format(*target),
                            RawOperand::Meaning(*left),
                            RawOperand::Meaning(*right),
                        ],
                    },
                )?;
                let sum = self.intern(
                    denotation,
                    RawValue::Application {
                        contract: self.add,
                        format: *target,
                        operands: vec![
                            RawOperand::Format(*target),
                            RawOperand::Meaning(product),
                            RawOperand::Meaning(*addend),
                        ],
                    },
                )?;
                self.join(id, sum, MergeReason::MultiplyThenAdd);
            }

            if contract == self.convert
                && let [RawOperand::Format(target), RawOperand::Meaning(source)] =
                    operands.as_slice()
            {
                let source_format = self.values[*source].format();
                let source_root = self.root(*source);
                if source_format.can_exactly_widen_to(*target) && self.represented[source_root] {
                    let inverse = self.intern(
                        denotation,
                        RawValue::Application {
                            contract,
                            format: source_format,
                            operands: vec![
                                RawOperand::Format(source_format),
                                RawOperand::Meaning(id),
                            ],
                        },
                    )?;
                    self.join(
                        inverse,
                        *source,
                        MergeReason::WidenNarrowRoundtrip { source: *source },
                    );
                }
            }

            let closed = operands.iter().all(|operand| match operand {
                RawOperand::Format(_) => true,
                RawOperand::Meaning(source_node) => {
                    let root_node = self.root(*source_node);
                    self.literals[root_node].is_some()
                }
                RawOperand::Integer(source) => source.integer_value().is_some(),
            });
            if !closed {
                continue;
            }
            let mut arguments = Vec::with_capacity(operands.len());
            let mut meaning_literals = Vec::with_capacity(operands.len());
            for operand in &operands {
                match operand {
                    RawOperand::Format(format) => {
                        arguments.push(FloatSemanticOperand::Format(format_record(*format)));
                    }
                    RawOperand::Meaning(source_node) => {
                        let root_node = self.root(*source_node);
                        let (lit_val, lit_node) =
                            self.literals[root_node].expect("closed meaning operand has literal");
                        arguments.push(FloatSemanticOperand::Meaning(meaning(lit_val)));
                        meaning_literals.push(lit_node);
                    }
                    RawOperand::Integer(source) => {
                        let (_, value) = source
                            .integer_value()
                            .expect("closed integer operand has value");
                        arguments.push(FloatSemanticOperand::Integer(crate::big_integer_literal(
                            IntegerMathLiteral::from_integer_value(value),
                        )));
                    }
                }
            }
            if let Some(operation) = FloatSemanticOperation::for_contract_identity(&contract)
                && let Ok(discharged) = operation.kernel_discharge(&arguments, 4096)
                && let FloatSemanticResult::Meaning(meaning_result) = discharged.result
            {
                let lit_val = encode(format, &meaning_result);
                let lit_id = self.intern(denotation, RawValue::Literal(lit_val))?;
                self.join(
                    id,
                    lit_id,
                    MergeReason::ClosedEval {
                        meaning_literals,
                        result: lit_val,
                    },
                );
            }
        }
        Ok(())
    }

    fn find_path(
        &self,
        from: usize,
        to: usize,
        max_time: usize,
    ) -> Option<Vec<(usize, usize, usize)>> {
        if from == to {
            return Some(Vec::new());
        }
        let mut parent: Vec<Option<(usize, usize)>> = vec![None; self.values.len()];
        let mut queue = VecDeque::new();
        parent[from] = Some((from, usize::MAX));
        queue.push_back(from);
        while let Some(current_node) = queue.pop_front() {
            let mut adj_cursor = self.adj_head[current_node];
            while adj_cursor != NO_LIST_NODE {
                let (next_node, edge_idx, next_adj) = self.adj_nodes[adj_cursor as usize];
                adj_cursor = next_adj;
                if edge_idx >= max_time || parent[next_node].is_some() {
                    continue;
                }
                parent[next_node] = Some((current_node, edge_idx));
                if next_node == to {
                    let mut steps = Vec::new();
                    let mut cursor = to;
                    while cursor != from {
                        let (previous_cursor, edge_index) = parent[cursor].unwrap();
                        steps.push((previous_cursor, cursor, edge_index));
                        cursor = previous_cursor;
                    }
                    steps.reverse();
                    return Some(steps);
                }
                queue.push_back(next_node);
            }
        }
        None
    }

    fn prove_equality(
        &mut self,
        denotation: &mut Denotation,
        from: usize,
        to: usize,
        max_time: usize,
        premise_evs: &[TermHandle],
    ) -> Result<TermHandle, BoundedDenotationError> {
        let format = self.values[from].format();
        let carrier = denotation.meaning_carrier(format)?;
        if from == to {
            return Ok(denotation.refl(carrier, self.terms[from]));
        }
        let path =
            self.find_path(from, to, max_time)
                .ok_or(BoundedDenotationError::Unsupported(
                    "float meaning normalization proof path",
                ))?;
        let mut equations = Vec::with_capacity(path.len());
        for (left_node, right_node, edge_idx) in path {
            let ev = self.elaborate_edge(denotation, edge_idx, premise_evs)?;
            let edge = &self.proof_edges[edge_idx];
            let directed = if left_node == edge.left && right_node == edge.right {
                ev
            } else {
                denotation.symmetry(carrier, self.terms[edge.left], self.terms[edge.right], ev)
            };
            equations.push(Equation {
                carrier,
                from: self.terms[left_node],
                to: self.terms[right_node],
                evidence: directed,
            });
        }
        Ok(denotation.join_identity_path_balanced(&equations).evidence)
    }

    fn elaborate_edge(
        &mut self,
        denotation: &mut Denotation,
        edge_index: usize,
        premise_evs: &[TermHandle],
    ) -> Result<TermHandle, BoundedDenotationError> {
        if let Some(cached) = self.edge_proofs[edge_index] {
            return Ok(cached);
        }
        let edge = self.proof_edges[edge_index].clone();
        let format = self.values[edge.left].format();
        let carrier = denotation.meaning_carrier(format)?;
        let evidence = match edge.reason {
            MergeReason::Premise { index } => premise_evs[index],
            MergeReason::LiteralProjection => denotation.refl(carrier, self.terms[edge.right]),
            MergeReason::MultiplyThenAdd => denotation.refl(carrier, self.terms[edge.left]),
            MergeReason::WidenNarrowRoundtrip { source } => {
                let (_, _, _, _, law) = denotation.ensure_ieee_narrow_widen_law()?;
                let theorem = denotation.constant(law.ieee_narrow_widen_32);
                denotation.app(theorem, self.terms[source])
            }
            MergeReason::Congruence => {
                let (
                    RawValue::Application {
                        contract,
                        format,
                        operands: left_ops,
                    },
                    RawValue::Application {
                        operands: right_ops,
                        ..
                    },
                ) = (
                    self.values[edge.left].clone(),
                    self.values[edge.right].clone(),
                )
                else {
                    return Err(BoundedDenotationError::Unsupported(
                        "congruence between non-applications",
                    ));
                };
                let mut meaning_arg_formats = Vec::new();
                let mut left_arg_terms = Vec::new();
                let mut right_arg_terms = Vec::new();
                let mut argument_eqs = Vec::new();
                for (l_op, r_op) in left_ops.iter().zip(&right_ops) {
                    match (l_op, r_op) {
                        (RawOperand::Format(_), RawOperand::Format(_)) => {}
                        (RawOperand::Meaning(left_node), RawOperand::Meaning(right_node)) => {
                            let argument_fmt = self.values[*left_node].format();
                            meaning_arg_formats.push(argument_fmt);
                            left_arg_terms.push(self.terms[*left_node]);
                            right_arg_terms.push(self.terms[*right_node]);
                            let eq = if left_node == right_node {
                                None
                            } else {
                                Some((
                                    argument_fmt,
                                    self.prove_equality(
                                        denotation,
                                        *left_node,
                                        *right_node,
                                        edge_index,
                                        premise_evs,
                                    )?,
                                ))
                            };
                            argument_eqs.push(eq);
                        }
                        (RawOperand::Integer(scalar), RawOperand::Integer(_)) => {
                            let term = denotation.fixed_scalar_term(scalar)?;
                            left_arg_terms.push(term);
                            right_arg_terms.push(term);
                            argument_eqs.push(None);
                        }
                        _ => {
                            return Err(BoundedDenotationError::Unsupported(
                                "mismatched float application congruence operands",
                            ));
                        }
                    }
                }
                let (_, proof) = denotation.congruence_float_meaning_app(
                    contract,
                    format,
                    &meaning_arg_formats,
                    &left_arg_terms,
                    &right_arg_terms,
                    &argument_eqs,
                )?;
                proof
            }
            MergeReason::ClosedEval {
                meaning_literals,
                result,
            } => {
                let RawValue::Application {
                    contract,
                    format,
                    operands,
                } = self.values[edge.left].clone()
                else {
                    return Err(BoundedDenotationError::Unsupported(
                        "closed eval on non-application",
                    ));
                };
                let mut meaning_arg_formats = Vec::new();
                let mut left_arg_terms = Vec::new();
                let mut lit_arg_terms = Vec::new();
                let mut argument_eqs = Vec::new();
                let mut lit_values = Vec::with_capacity(meaning_literals.len());
                let mut int_operands = Vec::new();
                let mut lit_cursor = 0usize;
                for operand in &operands {
                    match operand {
                        RawOperand::Format(_) => {}
                        RawOperand::Meaning(left_node) => {
                            let lit_node = meaning_literals[lit_cursor];
                            lit_cursor += 1;
                            let RawValue::Literal(right_node) = self.values[lit_node] else {
                                return Err(BoundedDenotationError::Unsupported(
                                    "closed eval non-literal representative",
                                ));
                            };
                            lit_values.push(right_node);
                            let argument_fmt = self.values[*left_node].format();
                            meaning_arg_formats.push(argument_fmt);
                            left_arg_terms.push(self.terms[*left_node]);
                            lit_arg_terms.push(self.terms[lit_node]);
                            let eq = if *left_node == lit_node {
                                None
                            } else {
                                Some((
                                    argument_fmt,
                                    self.prove_equality(
                                        denotation,
                                        *left_node,
                                        lit_node,
                                        edge_index,
                                        premise_evs,
                                    )?,
                                ))
                            };
                            argument_eqs.push(eq);
                        }
                        RawOperand::Integer(source) => {
                            let term = denotation.fixed_scalar_term(source)?;
                            left_arg_terms.push(term);
                            lit_arg_terms.push(term);
                            argument_eqs.push(None);
                            int_operands.push((source.clone(), term));
                        }
                    }
                }
                let (closed_app_term, cong_proof) = denotation.congruence_float_meaning_app(
                    contract,
                    format,
                    &meaning_arg_formats,
                    &left_arg_terms,
                    &lit_arg_terms,
                    &argument_eqs,
                )?;
                let eval_proof = denotation.prove_closed_float_app(
                    contract,
                    format,
                    &lit_values,
                    &int_operands,
                    result,
                    closed_app_term,
                    self.terms[edge.right],
                )?;
                if denotation
                    .arena
                    .structurally_equal(self.terms[edge.left], closed_app_term)
                {
                    eval_proof
                } else {
                    denotation.transitivity(
                        carrier,
                        self.terms[edge.left],
                        closed_app_term,
                        self.terms[edge.right],
                        cong_proof,
                        eval_proof,
                    )
                }
            }
        };
        self.edge_proofs[edge_index] = Some(evidence);
        Ok(evidence)
    }
}

impl Denotation {
    /// Proves any validated `ProofRule::FloatMeaningNormalization` conclusion
    /// from its checked premises directly inside the mathematical kernel.
    pub(super) fn float_meaning_normalization_evidence(
        &mut self,
        conclusion: &Proposition,
        premises: &[std::sync::Arc<ProofNode>],
        premise_evs: &[TermHandle],
    ) -> Result<TermHandle, BoundedDenotationError> {
        let Proposition::DeclarationIdentity(goal_clause) = conclusion else {
            return Err(BoundedDenotationError::Unsupported(
                "float meaning normalization requires a declaration identity",
            ));
        };
        let goal_term = self.denote(conclusion)?;
        let mut identities = Vec::with_capacity(premises.len());
        for (premise, &ev) in premises.iter().zip(premise_evs) {
            identities.push((self.denote(&premise.conclusion)?, ev));
        }
        if let Some(chain) = self.identity_chain_evidence(goal_term, &identities) {
            return Ok(chain);
        }

        let mut egraph = FloatMeaningEGraph::new()?;
        let (goal_left, goal_right) = egraph.import_clause(self, goal_clause)?;
        for (index, premise) in premises.iter().enumerate() {
            let Proposition::DeclarationIdentity(clause) = &premise.conclusion else {
                return Err(BoundedDenotationError::Unsupported(
                    "float meaning normalization premise requires a declaration identity",
                ));
            };
            let (p_left, p_right) = egraph.import_clause(self, clause)?;
            egraph.join(p_left, p_right, MergeReason::Premise { index });
        }
        egraph.finish(self)?;
        if egraph.root(goal_left) != egraph.root(goal_right) {
            return Err(BoundedDenotationError::Unsupported(
                "float meaning normalization proof graph disconnected",
            ));
        }
        let max_time = egraph.proof_edges.len();
        egraph.prove_equality(self, goal_left, goal_right, max_time, premise_evs)
    }

    /// Balanced binary composition of an identity chain so kernel term depth
    /// stays logarithmic in chain length.
    fn join_identity_path_balanced(&mut self, path: &[Equation]) -> Equation {
        if let [only] = path {
            return *only;
        }
        let (first, second) = path.split_at(path.len() / 2);
        let left = self.join_identity_path_balanced(first);
        let right = self.join_identity_path_balanced(second);
        Equation {
            to: right.to,
            evidence: self.transitivity(
                left.carrier,
                left.from,
                left.to,
                right.to,
                left.evidence,
                right.evidence,
            ),
            ..left
        }
    }

    fn unary_congruence(
        &mut self,
        argument_type: TermHandle,
        result_type: TermHandle,
        function: TermHandle,
        from: TermHandle,
        to: TermHandle,
        eq: TermHandle,
    ) -> TermHandle {
        let left_operand = self.app(function, from);
        let left_shifted = shift(&mut self.arena, left_operand, 0, 2);
        let fn_shifted = shift(&mut self.arena, function, 0, 2);
        let v1 = self.var(1);
        let right_operand = self.app(fn_shifted, v1);
        let body = self.id(result_type, left_shifted, right_operand);
        let base = self.refl(result_type, left_operand);
        self.id_elim(argument_type, from, to, eq, base, body)
    }

    fn congruence_float_meaning_app(
        &mut self,
        contract: FloatSemanticContractIdentity,
        format: IeeeFloatFormat,
        meaning_arg_formats: &[IeeeFloatFormat],
        left_arguments: &[TermHandle],
        right_arguments: &[TermHandle],
        argument_eqs: &[Option<(IeeeFloatFormat, TermHandle)>],
    ) -> Result<(TermHandle, TermHandle), BoundedDenotationError> {
        let res_carrier = self.meaning_carrier(format)?;
        let mut current_arguments = left_arguments.to_vec();
        let orig_term = self
            .denote_float_meaning_application(
                contract,
                format,
                meaning_arg_formats,
                &current_arguments,
            )?
            .ok_or(BoundedDenotationError::Unsupported(
                "float meaning congruence application",
            ))?;
        let mut current_term = orig_term;
        let mut acc_proof: Option<TermHandle> = None;

        for (index, eq_slot) in argument_eqs.iter().enumerate() {
            let Some((arg_fmt, eq_i)) = *eq_slot else {
                continue;
            };
            let from = current_arguments[index];
            let to = right_arguments[index];
            if self.arena.structurally_equal(from, to) {
                continue;
            }
            let argument_carrier = self.meaning_carrier(arg_fmt)?;
            let v1 = self.var(1);
            let mut shifted_arguments: Vec<TermHandle> = current_arguments
                .iter()
                .map(|&term| shift(&mut self.arena, term, 0, 2))
                .collect();
            shifted_arguments[index] = v1;
            let right_with_x = self
                .denote_float_meaning_application(
                    contract,
                    format,
                    meaning_arg_formats,
                    &shifted_arguments,
                )?
                .ok_or(BoundedDenotationError::Unsupported(
                    "float meaning congruence motive",
                ))?;
            let left_shifted = shift(&mut self.arena, current_term, 0, 2);
            let body = self.id(res_carrier, left_shifted, right_with_x);
            let base = self.refl(res_carrier, current_term);
            let step = self.id_elim(argument_carrier, from, to, eq_i, base, body);

            current_arguments[index] = to;
            let next_term = self
                .denote_float_meaning_application(
                    contract,
                    format,
                    meaning_arg_formats,
                    &current_arguments,
                )?
                .ok_or(BoundedDenotationError::Unsupported(
                    "float meaning congruence next term",
                ))?;
            acc_proof = Some(match acc_proof {
                None => step,
                Some(prev) => {
                    self.transitivity(res_carrier, orig_term, current_term, next_term, prev, step)
                }
            });
            current_term = next_term;
        }
        let proof = acc_proof.unwrap_or_else(|| self.refl(res_carrier, orig_term));
        Ok((current_term, proof))
    }

    fn prove_closed_float_app(
        &mut self,
        contract: FloatSemanticContractIdentity,
        format: IeeeFloatFormat,
        lit_values: &[IeeeFloatValue],
        int_operands: &[(ScalarTerm, TermHandle)],
        _result: IeeeFloatValue,
        closed_app_term: TermHandle,
        result_term: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let operation = FloatSemanticOperation::for_contract_identity(&contract).ok_or(
            BoundedDenotationError::Unsupported("closed float catalog operation"),
        )?;
        let res_carrier = self.meaning_carrier(format)?;
        match operation.name {
            FloatSemanticName::FromInteger => {
                let [(int_source, int_term)] = int_operands else {
                    return Err(BoundedDenotationError::Unsupported(
                        "from_integer closed operand arity",
                    ));
                };
                let (_, int_value) =
                    int_source
                        .integer_value()
                        .ok_or(BoundedDenotationError::Unsupported(
                            "from_integer non-literal operand",
                        ))?;
                self.prove_closed_from_integer(format, int_value, *int_term, result_term)
            }
            FloatSemanticName::Fixed(
                name @ ("divide"
                | "divide_toward_zero"
                | "divide_toward_positive"
                | "divide_toward_negative"),
            ) => {
                let &[v1, v2] = lit_values else {
                    return Err(BoundedDenotationError::Unsupported(
                        "divide closed operand arity",
                    ));
                };
                if let (Some(d1), Some(d2)) = (decode_finite_nonzero(v1), decode_finite_nonzero(v2))
                {
                    let dir = rounding_dir_for_name(name).ok_or(
                        BoundedDenotationError::Unsupported("unknown float rounding operation"),
                    )?;
                    self.prove_closed_finite_div(format, dir, d1, d2, closed_app_term, result_term)
                } else {
                    Ok(self.refl(res_carrier, result_term))
                }
            }
            FloatSemanticName::Fixed(
                name @ ("square_root"
                | "square_root_toward_zero"
                | "square_root_toward_positive"
                | "square_root_toward_negative"),
            ) => {
                let &[v1] = lit_values else {
                    return Err(BoundedDenotationError::Unsupported(
                        "square_root closed operand arity",
                    ));
                };
                if let Some(d1) = decode_finite_nonzero(v1)
                    && !d1.neg
                {
                    let dir = rounding_dir_for_name(name).ok_or(
                        BoundedDenotationError::Unsupported("unknown float rounding operation"),
                    )?;
                    self.prove_closed_positive_sqrt(format, dir, d1, closed_app_term, result_term)
                } else {
                    Ok(self.refl(res_carrier, result_term))
                }
            }
            FloatSemanticName::Fixed(_)
            | FloatSemanticName::ToIntegerExact(_)
            | FloatSemanticName::ToIntegerSaturating(_) => Ok(self.refl(res_carrier, result_term)),
        }
    }

    fn prove_closed_from_integer(
        &mut self,
        format: IeeeFloatFormat,
        value: IntegerValue,
        int_term: TermHandle,
        result_term: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, bin, _, bridge) = self.ensure_binary_int_bridge()?;
        let (_, _, _, _, ia) = self.ensure_ieee_arith_ops()?;
        let integer_type = self.integer_constant()?;
        let bi_ty = self.constant(bin.bin_int);
        let res_carrier = self.meaning_carrier(format)?;
        let to_bin = self.constant(bridge.int_to_bin);
        let (neg, mag) = match value {
            IntegerValue::Signed(raw_value) => (raw_value < 0, raw_value.unsigned_abs()),
            IntegerValue::Unsigned(raw_value) => (false, raw_value),
        };
        let (math_lit_term, bin_lit_term, mut bin_eq) = self.int_to_bin_literal_eq(neg, mag)?;
        if !self.arena.structurally_equal(int_term, math_lit_term) {
            let eq_goal = self.id(integer_type, int_term, math_lit_term);
            let int_eq =
                self.closed_inhabitant(eq_goal)?
                    .ok_or(BoundedDenotationError::Unsupported(
                        "closed integer operand equality",
                    ))?;
            let step1 =
                self.unary_congruence(integer_type, bi_ty, to_bin, int_term, math_lit_term, int_eq);
            let left_operand = self.app(to_bin, int_term);
            let mid = self.app(to_bin, math_lit_term);
            bin_eq = self.transitivity(bi_ty, left_operand, mid, bin_lit_term, step1, bin_eq);
        }
        let fmt_c = self.constant(match format {
            IeeeFloatFormat::Binary32 => ia.fmt_32,
            IeeeFloatFormat::Binary64 => ia.fmt_64,
        });
        let rne = self.constant(ia.dir_rne);
        let fi = self.constant(ia.ieee_from_bin_int);
        let fi_fmt_dir = self.arena.apply_binary(fi, fmt_c, rne);
        let source_bin = self.app(to_bin, int_term);
        let step_cong = self.unary_congruence(
            bi_ty,
            res_carrier,
            fi_fmt_dir,
            source_bin,
            bin_lit_term,
            bin_eq,
        );
        let left_operand = self.app(fi_fmt_dir, source_bin);
        let mid = self.app(fi_fmt_dir, bin_lit_term);
        let step_eval = self.refl(res_carrier, result_term);
        Ok(self.transitivity(
            res_carrier,
            left_operand,
            mid,
            result_term,
            step_cong,
            step_eval,
        ))
    }

    /// Proves `Id BinInt (int_to_bin math_lit) bin_lit` in O(log |n|) steps using
    /// `BinaryIntBridge` step lemmas without unfolding unary `Nat`.
    fn int_to_bin_literal_eq(
        &mut self,
        neg: bool,
        mag: u128,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let (_, bin, arith, bridge) = self.ensure_binary_int_bridge()?;
        let bi_ty = self.constant(bin.bin_int);
        let to_bin = self.constant(bridge.int_to_bin);
        let bin_double = self.constant(arith.bin_double);
        let bin_odd = self.constant(arith.bin_odd);
        let bin_neg = self.constant(bin.bin_neg);

        let mut int_declaration = self.numeral_zero()?;
        let mut int_term = self.constant(int_declaration);
        let mut bin_term = self.constant(bin.bin_zero);
        let mut eq = self.constant(bridge.int_to_bin_zero);
        let mut cur_mag: u128 = 0;

        let bits = u128::BITS - mag.leading_zeros();
        for bit_index in (0..bits).rev() {
            let bit = (mag & (1u128 << bit_index)) != 0;
            let (ctor, lemma_decl, bin_op) = if bit {
                (NumeralCtor::Odd, bridge.int_to_bin_odd, bin_odd)
            } else {
                (NumeralCtor::Double, bridge.int_to_bin_double, bin_double)
            };
            let next_int_declaration = self.numeral_prefix(ctor, int_declaration)?;
            let next_int_term = self.constant(next_int_declaration);
            let lemma = self.constant(lemma_decl);
            let step1 = self.app(lemma, int_term);
            let old_to_bin = self.app(to_bin, int_term);
            let mid1 = self.app(bin_op, old_to_bin);
            let mid2 = self.app(bin_op, bin_term);
            let step2 = self.unary_congruence(bi_ty, bi_ty, bin_op, old_to_bin, bin_term, eq);
            cur_mag = (cur_mag << 1) | u128::from(bit);
            let next_bin_term = bin_int_literal(&mut self.arena, bin, false, cur_mag);
            let new_to_bin = self.app(to_bin, next_int_term);
            let step12 = self.transitivity(bi_ty, new_to_bin, mid1, mid2, step1, step2);
            let step3 = self.refl(bi_ty, next_bin_term);
            eq = self.transitivity(bi_ty, new_to_bin, mid2, next_bin_term, step12, step3);
            int_declaration = next_int_declaration;
            int_term = next_int_term;
            bin_term = next_bin_term;
        }

        if neg && mag != 0 {
            let next_int_declaration = self.numeral_prefix(NumeralCtor::Negate, int_declaration)?;
            let next_int_term = self.constant(next_int_declaration);
            let lemma = self.constant(bridge.int_to_bin_neg);
            let step1 = self.app(lemma, int_term);
            let old_to_bin = self.app(to_bin, int_term);
            let mid1 = self.app(bin_neg, old_to_bin);
            let mid2 = self.app(bin_neg, bin_term);
            let step2 = self.unary_congruence(bi_ty, bi_ty, bin_neg, old_to_bin, bin_term, eq);
            let next_bin_term = bin_int_literal(&mut self.arena, bin, true, cur_mag);
            let new_to_bin = self.app(to_bin, next_int_term);
            let step12 = self.transitivity(bi_ty, new_to_bin, mid1, mid2, step1, step2);
            let step3 = self.refl(bi_ty, next_bin_term);
            eq = self.transitivity(bi_ty, new_to_bin, mid2, next_bin_term, step12, step3);
            int_term = next_int_term;
            bin_term = next_bin_term;
        }
        Ok((int_term, bin_term, eq))
    }

    fn prove_closed_finite_div(
        &mut self,
        format: IeeeFloatFormat,
        rounding_direction: RoundingDir,
        dividend: DecodedFinite,
        divisor: DecodedFinite,
        left_term: TermHandle,
        result_term: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (bin, _, bds, _, _, ia, ids) = self.ensure_ieee_div_sqrt_ops()?;
        let result_carrier = self.meaning_carrier(format)?;
        let format_constant = self.constant(match format {
            IeeeFloatFormat::Binary32 => ia.fmt_32,
            IeeeFloatFormat::Binary64 => ia.fmt_64,
        });
        let direction_constant = self.constant(rounding_direction.decl(ia));
        // Precision + 1 guard bit (24 + 1 for binary32, 53 + 1 for binary64) ensures
        // the integer quotient holds enough bits for IEEE rounding with the remainder as sticky.
        let base_shift = match format {
            IeeeFloatFormat::Binary32 => 25u32,
            IeeeFloatFormat::Binary64 => 54u32,
        };
        let dividend_bit_length = bit_len_u128(dividend.sig);
        let divisor_bit_length = bit_len_u128(divisor.sig);
        let dividend_shift = base_shift + divisor_bit_length.saturating_sub(dividend_bit_length);
        let scaled_dividend = dividend.sig << dividend_shift;
        let quotient = scaled_dividend / divisor.sig;
        let remainder = scaled_dividend % divisor.sig;
        let quotient_exponent = dividend.exp - divisor.exp - i64::from(dividend_shift);
        let quotient_is_negative = dividend.neg != divisor.neg;

        let bi_ty = self.constant(bin.bin_int);
        let p_ty = self.constant(bin.bin_pos);
        let two_type = self.two;
        let t0 = self.two_zero;
        let t1 = self.two_one;
        let bpos_ctor = self.constant(bin.bin_pos_ctor);

        let q1_t = bin_int_literal(&mut self.arena, bin, dividend.neg, u128::from(dividend.mag));
        let q2_t = bin_int_literal(&mut self.arena, bin, divisor.neg, u128::from(divisor.mag));
        let mag1_t = bin_pos_literal(&mut self.arena, bin, u128::from(dividend.mag));
        let mag2_t = bin_pos_literal(&mut self.arena, bin, u128::from(divisor.mag));
        let num_t = bin_pos_literal(&mut self.arena, bin, scaled_dividend);
        let sig2_t = bin_pos_literal(&mut self.arena, bin, divisor.sig);
        let q_t = bin_pos_literal(&mut self.arena, bin, quotient);
        let r_t = bin_int_literal(&mut self.arena, bin, false, remainder);
        let exp_q_t = bin_int_literal(
            &mut self.arena,
            bin,
            quotient_exponent < 0,
            u128::from(quotient_exponent.unsigned_abs()),
        );
        let neg_t = if quotient_is_negative { t1 } else { t0 };

        let bpos_m1 = self.app(bpos_ctor, mag1_t);
        let bpos_m2 = self.app(bpos_ctor, mag2_t);
        let bpos_num = self.app(bpos_ctor, num_t);
        let bpos_q = self.app(bpos_ctor, q_t);

        let dr_mk = self.constant(bds.bin_div_rem_mk);
        let qr_pair = self.arena.apply_binary(dr_mk, bpos_q, r_t);
        let from_qr = self.constant(ids.ieee_div_from_qr);
        let mid = self.arena.apply_arguments(
            from_qr,
            &[format_constant, direction_constant, neg_t, exp_q_t, qr_pair],
        );

        let h_m1 = self.refl(bi_ty, bpos_m1);
        let h_m2 = self.refl(bi_ty, bpos_m2);
        let h_neg = self.refl(two_type, neg_t);
        let h_num = self.refl(p_ty, num_t);
        let h_den = self.refl(p_ty, sig2_t);
        let h_exp = self.refl(bi_ty, exp_q_t);
        let h_div = self.refl(bi_ty, bpos_num);
        let h_r_lo = self.refl(two_type, t1);
        let h_r_hi = self.refl(two_type, t1);

        let lemma = self.constant(ids.ieee_div_fin_eq);
        let step1 = self.arena.apply_arguments(
            lemma,
            &[
                format_constant,
                direction_constant,
                q1_t,
                q2_t,
                mag1_t,
                mag2_t,
                num_t,
                sig2_t,
                q_t,
                r_t,
                exp_q_t,
                neg_t,
                h_m1,
                h_m2,
                h_neg,
                h_num,
                h_den,
                h_exp,
                h_div,
                h_r_lo,
                h_r_hi,
            ],
        );
        let step2 = self.refl(result_carrier, result_term);
        Ok(self.transitivity(result_carrier, left_term, mid, result_term, step1, step2))
    }

    fn prove_closed_positive_sqrt(
        &mut self,
        format: IeeeFloatFormat,
        rounding_direction: RoundingDir,
        operand: DecodedFinite,
        left_term: TermHandle,
        result_term: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (bin, _, bds, _, _, ia, ids) = self.ensure_ieee_div_sqrt_ops()?;
        let result_carrier = self.meaning_carrier(format)?;
        let format_constant = self.constant(match format {
            IeeeFloatFormat::Binary32 => ia.fmt_32,
            IeeeFloatFormat::Binary64 => ia.fmt_64,
        });
        let direction_constant = self.constant(rounding_direction.decl(ia));
        // 2 * (precision + 1) bits so `isqrt(radicand)` produces precision + 1 bits,
        // and parity alignment keeps `(operand.exp - significand_shift)` even for exact halving.
        let target_bit_length = match format {
            IeeeFloatFormat::Binary32 => 50u32,
            IeeeFloatFormat::Binary64 => 108u32,
        };
        let operand_bit_length = bit_len_u128(operand.sig);
        let mut significand_shift = target_bit_length - operand_bit_length;
        if (i64::from(significand_shift) & 1) != (operand.exp & 1) {
            significand_shift += 1;
        }
        let radicand = operand.sig << significand_shift;
        let root_exponent = (operand.exp - i64::from(significand_shift)) / 2;
        let (root_significand, remainder) = isqrt_u128(radicand);

        let bi_ty = self.constant(bin.bin_int);
        let p_ty = self.constant(bin.bin_pos);
        let two_type = self.two;
        let t0 = self.two_zero;
        let t1 = self.two_one;
        let bpos_ctor = self.constant(bin.bin_pos_ctor);

        let mag_t = bin_pos_literal(&mut self.arena, bin, u128::from(operand.mag));
        let rad_t = bin_pos_literal(&mut self.arena, bin, radicand);
        let s_t = bin_pos_literal(&mut self.arena, bin, root_significand);
        let r_t = bin_int_literal(&mut self.arena, bin, false, remainder);
        let he_t = bin_int_literal(
            &mut self.arena,
            bin,
            root_exponent < 0,
            u128::from(root_exponent.unsigned_abs()),
        );

        let bpos_rad = self.app(bpos_ctor, rad_t);
        let bpos_s = self.app(bpos_ctor, s_t);

        let dr_mk = self.constant(bds.bin_div_rem_mk);
        let qr_pair = self.arena.apply_binary(dr_mk, bpos_s, r_t);
        let from_qr = self.constant(ids.ieee_div_from_qr);
        let mid = self.arena.apply_arguments(
            from_qr,
            &[format_constant, direction_constant, t0, he_t, qr_pair],
        );

        let h_rad = self.refl(p_ty, rad_t);
        let h_exp = self.refl(bi_ty, he_t);
        let h_sq = self.refl(bi_ty, bpos_rad);
        let h_r_lo = self.refl(two_type, t1);
        let h_r_hi = self.refl(two_type, t1);

        let lemma = self.constant(ids.ieee_sqrt_fin_eq);
        let step1 = self.arena.apply_arguments(
            lemma,
            &[
                format_constant,
                direction_constant,
                mag_t,
                rad_t,
                s_t,
                r_t,
                he_t,
                h_rad,
                h_exp,
                h_sq,
                h_r_lo,
                h_r_hi,
            ],
        );
        let step2 = self.refl(result_carrier, result_term);
        Ok(self.transitivity(result_carrier, left_term, mid, result_term, step1, step2))
    }
}

#[derive(Clone, Copy)]
enum RoundingDir {
    Rne,
    Rtz,
    Rtp,
    Rtn,
}

impl RoundingDir {
    fn decl(self, ia: mathematical_kernel::arithmetic::IeeeArithOps) -> u32 {
        match self {
            Self::Rne => ia.dir_rne,
            Self::Rtz => ia.dir_rtz,
            Self::Rtp => ia.dir_rtp,
            Self::Rtn => ia.dir_rtn,
        }
    }
}

fn rounding_dir_for_name(name: &str) -> Option<RoundingDir> {
    match name {
        "divide" | "square_root" => Some(RoundingDir::Rne),
        "divide_toward_zero" | "square_root_toward_zero" => Some(RoundingDir::Rtz),
        "divide_toward_positive" | "square_root_toward_positive" => Some(RoundingDir::Rtp),
        "divide_toward_negative" | "square_root_toward_negative" => Some(RoundingDir::Rtn),
        _ => None,
    }
}

#[derive(Clone, Copy)]
struct DecodedFinite {
    neg: bool,
    mag: u64,
    sig: u128,
    exp: i64,
}

fn decode_finite_nonzero(value: IeeeFloatValue) -> Option<DecodedFinite> {
    match value {
        IeeeFloatValue::Binary32(bits) => {
            let neg = (bits >> 31) != 0;
            let mag = u64::from(bits & 0x7fff_ffff);
            let eb = (mag >> 23) as i64;
            if eb == 0xff || mag == 0 {
                return None;
            }
            let frac = mag & 0x007f_ffff;
            let (sig, exp) = if eb == 0 {
                (u128::from(frac), -149)
            } else {
                (u128::from((1u64 << 23) | frac), eb - 150)
            };
            Some(DecodedFinite { neg, mag, sig, exp })
        }
        IeeeFloatValue::Binary64(bits) => {
            let neg = (bits >> 63) != 0;
            let mag = bits & 0x7fff_ffff_ffff_ffff;
            let eb = (mag >> 52) as i64;
            if eb == 0x7ff || mag == 0 {
                return None;
            }
            let frac = mag & 0x000f_ffff_ffff_ffff;
            let (sig, exp) = if eb == 0 {
                (u128::from(frac), -1074)
            } else {
                (u128::from((1u64 << 52) | frac), eb - 1075)
            };
            Some(DecodedFinite { neg, mag, sig, exp })
        }
    }
}

fn bit_len_u128(value: u128) -> u32 {
    u128::BITS - value.leading_zeros()
}

fn isqrt_u128(radicand: u128) -> (u128, u128) {
    if radicand == 0 {
        return (0, 0);
    }
    let mut guess = 1u128 << bit_len_u128(radicand).div_ceil(2);
    loop {
        let next = (guess + radicand / guess) >> 1;
        if next >= guess {
            break;
        }
        guess = next;
    }
    while !guess.checked_mul(guess).is_some_and(|sq| sq <= radicand) {
        guess -= 1;
    }
    while (guess + 1)
        .checked_mul(guess + 1)
        .is_some_and(|sq| sq <= radicand)
    {
        guess += 1;
    }
    (guess, radicand - guess * guess)
}

fn format_record(format: IeeeFloatFormat) -> FloatFormat {
    match format {
        IeeeFloatFormat::Binary32 => FloatFormat::BINARY32,
        IeeeFloatFormat::Binary64 => FloatFormat::BINARY64,
    }
}

fn meaning(value: IeeeFloatValue) -> FloatMeaning {
    match value {
        IeeeFloatValue::Binary32(bits) => FloatMeaning::from_f32(f32::from_bits(bits)),
        IeeeFloatValue::Binary64(bits) => FloatMeaning::from_f64(f64::from_bits(bits)),
    }
}

fn encode(format: IeeeFloatFormat, value: &FloatMeaning) -> IeeeFloatValue {
    match format {
        IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32(value.to_f32().to_bits()),
        IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(value.to_f64().to_bits()),
    }
}

fn canonical_literal(value: IeeeFloatValue) -> IeeeFloatValue {
    encode(value.format(), &meaning(value))
}
