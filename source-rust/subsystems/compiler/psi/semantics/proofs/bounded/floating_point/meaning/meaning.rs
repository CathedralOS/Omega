// Bounded congruence-closure normalizer for floating-point meaning equations.
//
// We import the goal and cited `ClauseIdentity` premises into flat union-by-size
// e-classes (`Normalization`), indexing canonical application keys in an
// open-addressed table with backward-shift deletion and tracking reverse
// dependencies in intrusive singly-linked user lists so merging two classes
// splices their users in O(1). Draining the worklist enforces congruence,
// expands `multiply_then_add` into nested `add(multiply(..), ..)`, cancels
// `convert(narrow, convert(wide, x))` when `x` is represented in a format that
// widens exactly, and discharges closed catalog applications via
// `FloatSemanticOperation::kernel_discharge`. Every operation bills against
// `VALUE_LIMIT` (4096) and `WORK_LIMIT` (65,536).

// Scope boundary: only explicitly cited equations equate meanings. We never
// merge across permanent formats, never cancel arbitrary narrowing, never equate
// `fused_multiply_add` with separate multiply-then-add, and keep IEEE comparison
// and raw bit identity separate. Exceeding either budget fails closed with
// `ValueLimit` or `WorkLimit` instead of publishing a partial result.

// Provenance: independent miniature-format roundtrip oracle and proof-evidence
// tests live in `model.rs` and `tests.rs`.

use std::collections::VecDeque;
use std::hash::BuildHasher;

use arena::BuildIndexHasher;
use numerics::float_projection::FloatProjectionContractIdentity;
use numerics::float_semantics::{
    FloatFormat, FloatMeaning, FloatSemanticContractIdentity, FloatSemanticEvaluationError,
    FloatSemanticOperand, FloatSemanticOperation, FloatSemanticResult, FloatSemanticValueKind,
};
use semantic_vocabulary::{
    ClauseIdentity, FloatMeaningClauseOperand, FloatMeaningClauseValue, IeeeFloatFormat,
    IeeeFloatValue, IntegerMathLiteral, Proposition, ScalarTerm,
};

#[cfg(test)]
mod tests;

const VALUE_LIMIT: usize = 4096;
const WORK_LIMIT: usize = 65_536;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FloatMeaningNormalizationError {
    Malformed(&'static str),
    WorkLimit,
    ValueLimit,
    Semantic(FloatSemanticEvaluationError),
    NotEstablished,
}

/// All premise proof nodes must have been independently checked first. The
/// surrounding proof evidence checker also validates every proposition against
/// its actual value/type context; this function grants no source ownership.
pub fn check_float_meaning_normalization<'a>(
    conclusion: &Proposition,
    premises: impl IntoIterator<Item = &'a Proposition>,
) -> Result<(), FloatMeaningNormalizationError> {
    let (mut normalization, left, right) = normalize(equation(conclusion)?, premises)?;
    if normalization.root(left) == normalization.root(right) {
        Ok(())
    } else {
        Err(FloatMeaningNormalizationError::NotEstablished)
    }
}

/// Find literal representatives of the two projected meanings for proof search.
/// The two rows of the query are imported independently. Only cited premises equate them.
pub fn float_comparison_representatives<'a>(
    left: &ScalarTerm,
    right: &ScalarTerm,
    premises: impl IntoIterator<Item = &'a Proposition>,
) -> Result<[IeeeFloatValue; 2], FloatMeaningNormalizationError> {
    let query = ClauseIdentity::float_projection_equality(left.clone(), right.clone())
        .map_err(FloatMeaningNormalizationError::Malformed)?;
    let (mut normalization, left, right) = normalize(&query, premises)?;
    let left = normalization.root(left);
    let right = normalization.root(right);
    Ok([
        normalization.literals[left].ok_or(FloatMeaningNormalizationError::NotEstablished)?,
        normalization.literals[right].ok_or(FloatMeaningNormalizationError::NotEstablished)?,
    ])
}

fn normalize<'a>(
    goal: &ClauseIdentity,
    premises: impl IntoIterator<Item = &'a Proposition>,
) -> Result<(Normalization, usize, usize), FloatMeaningNormalizationError> {
    let mut normalization = Normalization::new()?;
    let (left, right) = normalization.import(goal)?;
    for premise in premises {
        let (left, right) = normalization.import(equation(premise)?)?;
        normalization.join(left, right)?;
    }
    normalization.finish()?;
    Ok((normalization, left, right))
}

fn equation(proposition: &Proposition) -> Result<&ClauseIdentity, FloatMeaningNormalizationError> {
    match proposition {
        Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => Ok(clause),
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
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => {
            Err(FloatMeaningNormalizationError::Malformed(
                "float meaning normalization requires an actual meaning equation",
            ))
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Operand {
    Format(IeeeFloatFormat),
    Meaning(usize),
    Integer(ScalarTerm),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Value {
    Projection(ScalarTerm, FloatProjectionContractIdentity),
    Literal(IeeeFloatValue),
    Application {
        contract: FloatSemanticContractIdentity,
        format: IeeeFloatFormat,
        operands: Vec<Operand>,
    },
}

impl Value {
    fn format(&self) -> IeeeFloatFormat {
        match self {
            Self::Projection(source, _) => source
                .scalar_type()
                .as_ieee_float()
                .expect("validated float projection"),
            Self::Literal(value) => value.format(),
            Self::Application { format, .. } => *format,
        }
    }
}

const NO_USER_NODE: u32 = u32::MAX;

// Dense indexes belong only to this invocation's scratch vectors. A queue
// revisits applications whose operands changed, not the whole equation set.
// Union by size bounds movement of each reverse dependency logarithmically.
struct Normalization {
    values: Vec<Value>,
    parents: Vec<usize>,
    sizes: Vec<usize>,
    user_head: Vec<u32>, // Intrusive singly-linked user list per e-class root (`NO_USER_NODE` = empty).
    user_tail: Vec<u32>,
    user_len: Vec<usize>, // Cached per-root length so `join` bills exact work before walking users.
    user_nodes: Vec<(usize, u32)>,
    literals: Vec<Option<IeeeFloatValue>>, // Canonical literal representative per e-class root, if closed.
    represented: Vec<bool>, // True once the class holds a literal or source projection in its format.
    key_buckets: Vec<u32>, // Power-of-two open-addressed table storing `id + 1` (0 = empty) with backward-shift deletion.
    key_count: usize,
    active_keys: Vec<Value>, // Current canonical key per node; indexed by `key_buckets` without duplicating keys.
    pending: VecDeque<usize>,
    queued: Vec<bool>,
    work: usize, // Monotonic step counter capped at `WORK_LIMIT`.
    catalog: &'static FloatSemanticsCatalog,
}

struct FloatSemanticsCatalog {
    convert: FloatSemanticContractIdentity,
    multiply_then_add: FloatSemanticContractIdentity,
    multiply: FloatSemanticContractIdentity,
    add: FloatSemanticContractIdentity,
}

fn float_semantics_catalog()
-> Result<&'static FloatSemanticsCatalog, FloatMeaningNormalizationError> {
    static CATALOG: std::sync::OnceLock<
        Result<FloatSemanticsCatalog, FloatMeaningNormalizationError>,
    > = std::sync::OnceLock::new();
    let result = CATALOG.get_or_init(|| {
        use FloatSemanticValueKind::{Format, Meaning};
        let lookup = |name: &str, params: &[FloatSemanticValueKind]| {
            FloatSemanticOperation::from_source_identity("FloatSemantics", name, params, Meaning)
                .ok_or(FloatMeaningNormalizationError::Malformed(
                    "float semantic operation has no exact catalog row",
                ))
                .map(|operation| operation.contract_identity())
        };
        Ok(FloatSemanticsCatalog {
            convert: lookup("convert", &[Format, Meaning])?,
            multiply_then_add: lookup("multiply_then_add", &[Format, Meaning, Meaning, Meaning])?,
            multiply: lookup("multiply", &[Format, Meaning, Meaning])?,
            add: lookup("add", &[Format, Meaning, Meaning])?,
        })
    });
    result.as_ref().map_err(Clone::clone)
}

fn root_in(parents: &mut [usize], value: usize) -> usize {
    let mut root = value;
    while parents[root] != root {
        root = parents[root];
    }
    let mut next = value;
    while parents[next] != root {
        let previous = parents[next];
        parents[next] = root;
        next = previous;
    }
    root
}

fn canonical_key_in(parents: &mut [usize], value: &Value) -> Value {
    match value {
        Value::Application {
            contract,
            format,
            operands,
        } => Value::Application {
            contract: *contract,
            format: *format,
            operands: operands
                .iter()
                .map(|operand| match operand {
                    Operand::Format(format) => Operand::Format(*format),
                    Operand::Meaning(value) => Operand::Meaning(root_in(parents, *value)),
                    Operand::Integer(source) => Operand::Integer(source.clone()),
                })
                .collect(),
        },
        other @ Value::Projection(..) | other @ Value::Literal(_) => other.clone(),
    }
}

impl Normalization {
    fn new() -> Result<Self, FloatMeaningNormalizationError> {
        let catalog = float_semantics_catalog()?;
        Ok(Self {
            values: Vec::new(),
            parents: Vec::new(),
            sizes: Vec::new(),
            user_head: Vec::new(),
            user_tail: Vec::new(),
            user_len: Vec::new(),
            user_nodes: Vec::new(),
            literals: Vec::new(),
            represented: Vec::new(),
            key_buckets: Vec::new(),
            key_count: 0,
            active_keys: Vec::new(),
            pending: VecDeque::new(),
            queued: Vec::new(),
            work: 0,
            catalog,
        })
    }

    #[inline]
    fn hash_value(value: &Value) -> usize {
        BuildIndexHasher.hash_one(value) as usize
    }

    fn find_key(&self, key: &Value) -> Option<usize> {
        if self.key_buckets.is_empty() {
            return None;
        }
        let mask = self.key_buckets.len() - 1;
        let mut slot = Self::hash_value(key) & mask;
        loop {
            let stored = self.key_buckets[slot];
            if stored == 0 {
                return None;
            }
            let id = (stored - 1) as usize;
            if self.active_keys[id] == *key {
                return Some(id);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn rehash_keys(&mut self, next_cap: usize) {
        let mut buckets = vec![0u32; next_cap];
        let mask = next_cap - 1;
        for &stored in &self.key_buckets {
            if stored == 0 {
                continue;
            }
            let id = (stored - 1) as usize;
            let mut slot = Self::hash_value(&self.active_keys[id]) & mask;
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
        let mask = self.key_buckets.len() - 1;
        let mut slot = Self::hash_value(&self.active_keys[id]) & mask;
        loop {
            let stored = self.key_buckets[slot];
            if stored == 0 {
                self.key_buckets[slot] = (id + 1) as u32;
                self.key_count += 1;
                return None;
            }
            let other = (stored - 1) as usize;
            if self.active_keys[other] == self.active_keys[id] {
                return Some(other);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn remove_key_if_owner(&mut self, id: usize) {
        if self.key_buckets.is_empty() {
            return;
        }
        let mask = self.key_buckets.len() - 1;
        let mut slot = Self::hash_value(&self.active_keys[id]) & mask;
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
                    let home = Self::hash_value(&self.active_keys[cur_id]) & mask;
                    if empty.wrapping_sub(home) & mask < cursor.wrapping_sub(home) & mask {
                        self.key_buckets[empty] = cur_stored;
                        empty = cursor;
                    }
                    cursor = (cursor + 1) & mask;
                }
            }
            if self.active_keys[other] == self.active_keys[id] {
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn spend(&mut self, count: usize) -> Result<(), FloatMeaningNormalizationError> {
        self.work = self
            .work
            .checked_add(count)
            .filter(|&work| work <= WORK_LIMIT)
            .ok_or(FloatMeaningNormalizationError::WorkLimit)?;
        Ok(())
    }

    fn root(&mut self, value: usize) -> usize {
        root_in(&mut self.parents, value)
    }

    fn queue(&mut self, value: usize) {
        if !self.queued[value] {
            self.pending.push_back(value);
            self.queued[value] = true;
        }
    }

    fn join(&mut self, left: usize, right: usize) -> Result<(), FloatMeaningNormalizationError> {
        self.spend(1)?;
        let mut left = self.root(left);
        let mut right = self.root(right);
        if left == right {
            return Ok(());
        }
        if self.values[left].format() != self.values[right].format() {
            return Err(FloatMeaningNormalizationError::Malformed(
                "meaning equality changes its permanent format",
            ));
        }
        if self.sizes[left] < self.sizes[right] {
            std::mem::swap(&mut left, &mut right);
        }
        self.parents[right] = left;
        self.sizes[left] += self.sizes[right];
        // Existing users only need to run again when this class first gains
        // a closed meaning. Smaller-class users also need their keys updated.
        let gains_literal = self.literals[left].is_none() && self.literals[right].is_some();
        let gains_representation = !self.represented[left] && self.represented[right];
        if gains_literal {
            self.literals[left] = self.literals[right];
        }
        self.represented[left] |= self.represented[right];
        if gains_literal || gains_representation {
            self.spend(self.user_len[left])?;
            let mut cursor = self.user_head[left];
            while cursor != NO_USER_NODE {
                let (user, next) = self.user_nodes[cursor as usize];
                self.queue(user);
                cursor = next;
            }
        }
        let right_count = self.user_len[right];
        self.spend(right_count)?;
        let right_head = self.user_head[right];
        if right_head != NO_USER_NODE {
            let right_tail = self.user_tail[right];
            self.user_head[right] = NO_USER_NODE;
            self.user_tail[right] = NO_USER_NODE;
            self.user_len[right] = 0;
            let mut cursor = right_head;
            while cursor != NO_USER_NODE {
                let (user, next) = self.user_nodes[cursor as usize];
                self.queue(user);
                cursor = next;
            }
            let left_tail = self.user_tail[left];
            if left_tail == NO_USER_NODE {
                self.user_head[left] = right_head;
            } else {
                self.user_nodes[left_tail as usize].1 = right_head;
            }
            self.user_tail[left] = right_tail;
            self.user_len[left] += right_count;
        }
        Ok(())
    }

    #[inline]
    fn push_user(&mut self, class_root: usize, user_id: usize) {
        let node_index = self.user_nodes.len() as u32;
        self.user_nodes.push((user_id, NO_USER_NODE));
        let prev_tail = self.user_tail[class_root];
        if prev_tail == NO_USER_NODE {
            self.user_head[class_root] = node_index;
        } else {
            self.user_nodes[prev_tail as usize].1 = node_index;
        }
        self.user_tail[class_root] = node_index;
        self.user_len[class_root] += 1;
    }

    fn intern(&mut self, value: Value) -> Result<usize, FloatMeaningNormalizationError> {
        self.spend(1)?;
        let key = match &value {
            Value::Application { .. } => {
                let canonical = canonical_key_in(&mut self.parents, &value);
                if let Some(found) = self.find_key(&canonical) {
                    return Ok(found);
                }
                canonical
            }
            Value::Projection(..) | Value::Literal(_) => {
                if let Some(found) = self.find_key(&value) {
                    return Ok(found);
                }
                value.clone()
            }
        };
        if self.values.len() == VALUE_LIMIT {
            return Err(FloatMeaningNormalizationError::ValueLimit);
        }
        let id = self.values.len();
        self.parents.push(id);
        self.sizes.push(1);
        self.user_head.push(NO_USER_NODE);
        self.user_tail.push(NO_USER_NODE);
        self.user_len.push(0);
        self.queued.push(false);
        self.literals.push(match &key {
            Value::Literal(value) => Some(*value),
            Value::Projection(..) | Value::Application { .. } => None,
        });
        self.represented
            .push(matches!(&key, Value::Projection(..) | Value::Literal(_)));
        if let Value::Application { operands, .. } = &key {
            for operand in operands {
                if let Operand::Meaning(source) = operand {
                    self.push_user(*source, id);
                }
            }
        }
        self.active_keys.push(key);
        let existing = self.insert_key_or_existing(id);
        debug_assert!(existing.is_none());
        let application = matches!(value, Value::Application { .. });
        self.values.push(value);
        if application {
            self.queue(id);
        }
        Ok(id)
    }

    fn import(
        &mut self,
        clause: &ClauseIdentity,
    ) -> Result<(usize, usize), FloatMeaningNormalizationError> {
        self.spend(clause.values.len())?;
        let mut pending = Vec::new();
        for row in clause.float_meaning_rows() {
            match row {
                FloatMeaningClauseValue::Application { operands, .. } => {
                    self.spend(operands.len())?;
                    for operand in operands {
                        if let FloatMeaningClauseOperand::Integer(source) = operand {
                            pending.clear();
                            pending.push(source);
                            while let Some(source) = pending.pop() {
                                self.spend(match source {
                                    ScalarTerm::IntegerField { path, .. } => path.len() + 1,
                                    ScalarTerm::StructuralRead { path, .. } => path.len() + 1,
                                    ScalarTerm::DeclarationApplication { .. }
                                    | ScalarTerm::Application { .. }
                                    | ScalarTerm::IeeeFloatLiteral(_)
                                    | ScalarTerm::Value { .. }
                                    | ScalarTerm::BooleanField { .. }
                                    | ScalarTerm::IeeeFloatField { .. }
                                    | ScalarTerm::ViewExtent { .. }
                                    | ScalarTerm::Boolean(_)
                                    | ScalarTerm::BooleanNot { .. }
                                    | ScalarTerm::BooleanEqual { .. }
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
                                    | ScalarTerm::Integer { .. }
                                    | ScalarTerm::WrappingIntegerAdd { .. }
                                    | ScalarTerm::SaturatingIntegerAdd { .. }
                                    | ScalarTerm::WrappingIntegerSubtract { .. }
                                    | ScalarTerm::SaturatingIntegerSubtract { .. }
                                    | ScalarTerm::WrappingIntegerMultiply { .. }
                                    | ScalarTerm::SaturatingIntegerMultiply { .. }
                                    | ScalarTerm::ByteSequencePredicate { .. }
                                    | ScalarTerm::WideInteger { .. }
                                    | ScalarTerm::IeeeFloatBits { .. } => 1,
                                })?;
                                pending.extend(source.operands());
                            }
                        }
                    }
                }
                FloatMeaningClauseValue::Projection { source, .. } => self.spend(match source {
                    ScalarTerm::IeeeFloatField { path, .. } => path.len(),
                    ScalarTerm::StructuralRead { path, .. } => path.len(),
                    ScalarTerm::DeclarationApplication { .. }
                    | ScalarTerm::Application { .. }
                    | ScalarTerm::IeeeFloatLiteral(_)
                    | ScalarTerm::Value { .. }
                    | ScalarTerm::BooleanField { .. }
                    | ScalarTerm::IntegerField { .. }
                    | ScalarTerm::ViewExtent { .. }
                    | ScalarTerm::Boolean(_)
                    | ScalarTerm::BooleanNot { .. }
                    | ScalarTerm::BooleanEqual { .. }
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
                    | ScalarTerm::Integer { .. }
                    | ScalarTerm::WrappingIntegerAdd { .. }
                    | ScalarTerm::SaturatingIntegerAdd { .. }
                    | ScalarTerm::WrappingIntegerSubtract { .. }
                    | ScalarTerm::SaturatingIntegerSubtract { .. }
                    | ScalarTerm::WrappingIntegerMultiply { .. }
                    | ScalarTerm::SaturatingIntegerMultiply { .. }
                    | ScalarTerm::ByteSequencePredicate { .. }
                    | ScalarTerm::WideInteger { .. }
                    | ScalarTerm::IeeeFloatBits { .. } => 1,
                })?,
            }
        }
        clause
            .validate_float_meaning()
            .map_err(FloatMeaningNormalizationError::Malformed)?;
        let mut values = Vec::with_capacity(clause.values.len());
        for row in clause.float_meaning_rows() {
            let value = match row {
                FloatMeaningClauseValue::Projection {
                    source: ScalarTerm::IeeeFloatLiteral(value),
                    ..
                } => Value::Literal(canonical_literal(*value)),
                FloatMeaningClauseValue::Projection { source, contract } => {
                    Value::Projection(source.clone(), *contract)
                }
                FloatMeaningClauseValue::Application {
                    contract,
                    format,
                    operands,
                } => Value::Application {
                    contract: *contract,
                    format: *format,
                    operands: operands
                        .iter()
                        .map(|operand| match operand {
                            FloatMeaningClauseOperand::Format(format) => Operand::Format(*format),
                            FloatMeaningClauseOperand::Meaning(slot) => {
                                Operand::Meaning(values[slot.0 as usize])
                            }
                            FloatMeaningClauseOperand::Integer(source) => {
                                Operand::Integer(source.clone())
                            }
                        })
                        .collect(),
                },
            };
            values.push(self.intern(value)?);
        }
        Ok((values[clause.left as usize], values[clause.right as usize]))
    }

    fn finish(&mut self) -> Result<(), FloatMeaningNormalizationError> {
        let mut arguments = Vec::new();
        while let Some(id) = self.pending.pop_front() {
            self.queued[id] = false;
            self.spend(1)?;
            let key_changed = match &self.active_keys[id] {
                Value::Application { operands, .. } => {
                    operands.iter().any(|operand| match operand {
                        Operand::Meaning(source) => root_in(&mut self.parents, *source) != *source,
                        Operand::Format(_) | Operand::Integer(_) => false,
                    })
                }
                Value::Projection(..) | Value::Literal(_) => continue,
            };
            if key_changed {
                let key = canonical_key_in(&mut self.parents, &self.values[id]);
                self.remove_key_if_owner(id);
                self.active_keys[id] = key;
                if let Some(other) = self.insert_key_or_existing(id) {
                    self.join(id, other)?;
                }
            }
            let (contract, format) = match &self.active_keys[id] {
                Value::Application {
                    contract, format, ..
                } => (*contract, *format),
                Value::Projection(..) | Value::Literal(_) => continue,
            };
            if contract == self.catalog.multiply_then_add {
                let Value::Application { operands, .. } = &self.active_keys[id] else {
                    unreachable!();
                };
                let [
                    Operand::Format(target),
                    Operand::Meaning(left),
                    Operand::Meaning(right),
                    Operand::Meaning(addend),
                ] = operands.as_slice()
                else {
                    return Err(FloatMeaningNormalizationError::Malformed(
                        "multiply_then_add has a different semantic signature",
                    ));
                };
                let (target, left, right, addend) = (*target, *left, *right, *addend);
                // Definitional identity from numeric_values.md:
                // multiply_then_add(a, b, c) = round(round(a * b) + c).
                let product = self.intern(Value::Application {
                    contract: self.catalog.multiply,
                    format: target,
                    operands: vec![
                        Operand::Format(target),
                        Operand::Meaning(left),
                        Operand::Meaning(right),
                    ],
                })?;
                let sum = self.intern(Value::Application {
                    contract: self.catalog.add,
                    format: target,
                    operands: vec![
                        Operand::Format(target),
                        Operand::Meaning(product),
                        Operand::Meaning(addend),
                    ],
                })?;
                self.join(id, sum)?;
            }
            if contract == self.catalog.convert {
                let Value::Application { operands, .. } = &self.active_keys[id] else {
                    unreachable!();
                };
                let [Operand::Format(target), Operand::Meaning(source)] = operands.as_slice()
                else {
                    return Err(FloatMeaningNormalizationError::Malformed(
                        "conversion has a different semantic signature",
                    ));
                };
                let (target, source) = (*target, *source);
                let source_format = self.values[source].format();
                if source_format.can_exactly_widen_to(target) && self.represented[source] {
                    // Generate the inverse semantic application, not a future
                    // runtime result. Cancellation holds for every meaning of
                    // the authenticated narrower format, including specials.
                    let inverse = self.intern(Value::Application {
                        contract,
                        format: source_format,
                        operands: vec![Operand::Format(source_format), Operand::Meaning(id)],
                    })?;
                    self.join(inverse, source)?;
                }
            }
            let closed = match &self.active_keys[id] {
                Value::Application { operands, .. } => {
                    operands.iter().all(|operand| match operand {
                        Operand::Format(_) => true,
                        Operand::Meaning(source) => {
                            let root = root_in(&mut self.parents, *source);
                            self.literals[root].is_some()
                        }
                        Operand::Integer(source) => source.integer_value().is_some(),
                    })
                }
                Value::Projection(..) | Value::Literal(_) => false,
            };
            if closed {
                arguments.clear();
                let Value::Application { operands, .. } = &self.active_keys[id] else {
                    unreachable!();
                };
                for operand in operands {
                    arguments.push(match operand {
                        Operand::Format(format) => {
                            FloatSemanticOperand::Format(format_record(*format))
                        }
                        Operand::Meaning(source) => {
                            let root = root_in(&mut self.parents, *source);
                            let value =
                                self.literals[root].expect("closed meaning operand has literal");
                            FloatSemanticOperand::Meaning(meaning(value))
                        }
                        Operand::Integer(source) => {
                            let (_, value) = source
                                .integer_value()
                                .expect("closed integer operand has value");
                            FloatSemanticOperand::Integer(crate::big_integer_literal(
                                IntegerMathLiteral::from_integer_value(value),
                            ))
                        }
                    });
                }
                let operation = FloatSemanticOperation::for_contract_identity(&contract).ok_or(
                    FloatMeaningNormalizationError::Malformed(
                        "application lost its exact semantic catalog contract",
                    ),
                )?;
                let result = operation
                    .kernel_discharge(&arguments, 4096)
                    .map_err(FloatMeaningNormalizationError::Semantic)?
                    .result;
                let FloatSemanticResult::Meaning(result) = result else {
                    return Err(FloatMeaningNormalizationError::Malformed(
                        "semantic application has a non-meaning result",
                    ));
                };
                let literal = self.intern(Value::Literal(encode(format, &result)))?;
                self.join(id, literal)?;
            }
        }
        Ok(())
    }
}

fn format_record(format: IeeeFloatFormat) -> FloatFormat {
    match format {
        IeeeFloatFormat::Binary32 => FloatFormat::BINARY32,
        IeeeFloatFormat::Binary64 => FloatFormat::BINARY64,
    }
}

pub(super) fn meaning(value: IeeeFloatValue) -> FloatMeaning {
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
