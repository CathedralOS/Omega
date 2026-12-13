//! Fixed-point callable value solver and public resolution entrypoints.

use std::collections::VecDeque;
use std::hash::{Hash, Hasher};

use super::*;

const EMPTY_ORDINAL: usize = usize::MAX;
const INITIAL_ORDINAL_BUCKETS: usize = 8;

/// Deterministic 64-bit FNV-1a + SplitMix64 hasher for flat query lookup.
struct QueryHasher(u64);

impl QueryHasher {
    const OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x0000_0100_0000_01b3;

    fn new() -> Self {
        Self(Self::OFFSET_BASIS)
    }
}

impl Hasher for QueryHasher {
    fn finish(&self) -> u64 {
        let mut z = self.0;
        z ^= z >> 30;
        z = z.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z ^= z >> 27;
        z = z.wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.0;
        for &byte in bytes {
            h ^= u64::from(byte);
            h = h.wrapping_mul(Self::PRIME);
        }
        self.0 = h;
    }
}

fn hash_query(query: &CallableValueQuery) -> u64 {
    let mut hasher = QueryHasher::new();
    query.hash(&mut hasher);
    hasher.finish()
}

/// Flat open-addressed linear-probing index mapping each discovered query
/// (owned once by `Solver::queries`) to its discovery ordinal.
#[derive(Default)]
struct QueryOrdinalIndex {
    buckets: Vec<usize>,
    len: usize,
}

impl QueryOrdinalIndex {
    fn get_with_hash(
        &self,
        queries: &[CallableQueryState],
        query: &CallableValueQuery,
        hash: u64,
    ) -> Option<usize> {
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut bucket = (hash as usize) & mask;
        loop {
            let ordinal = self.buckets[bucket];
            if ordinal == EMPTY_ORDINAL {
                return None;
            }
            let entry = &queries[ordinal];
            if entry.hash == hash && entry.query == *query {
                return Some(ordinal);
            }
            bucket = (bucket + 1) & mask;
        }
    }

    fn insert(&mut self, queries: &[CallableQueryState], ordinal: usize, hash: u64) {
        if (self.len + 1) * 2 > self.buckets.len() {
            self.grow(queries);
        }
        let mask = self.buckets.len() - 1;
        let mut bucket = (hash as usize) & mask;
        while self.buckets[bucket] != EMPTY_ORDINAL {
            bucket = (bucket + 1) & mask;
        }
        self.buckets[bucket] = ordinal;
        self.len += 1;
    }

    fn grow(&mut self, queries: &[CallableQueryState]) {
        let new_capacity = if self.buckets.is_empty() {
            INITIAL_ORDINAL_BUCKETS
        } else {
            self.buckets.len() * 2
        };
        let mut new_buckets = vec![EMPTY_ORDINAL; new_capacity];
        let mask = new_capacity - 1;
        for &ordinal in &self.buckets {
            if ordinal == EMPTY_ORDINAL {
                continue;
            }
            let mut bucket = (queries[ordinal].hash as usize) & mask;
            while new_buckets[bucket] != EMPTY_ORDINAL {
                bucket = (bucket + 1) & mask;
            }
            new_buckets[bucket] = ordinal;
        }
        self.buckets = new_buckets;
    }
}

struct CallableQueryState {
    hash: u64,
    query: CallableValueQuery,
    value: CallableValuePossibilities,
    sources: Option<std::rc::Rc<[Source]>>,
    dependents: Vec<usize>,
    in_worklist: bool,
}

struct Solver<'a, 'program> {
    program: CallableValueView<'program>,
    // Discovery order is the solver's evaluation order. The open-addressed
    // ordinal index gives O(1) lookup and insertion without cloning queries or
    // shifting a sorted roster.
    queries: Vec<CallableQueryState>,
    query_ordinals: QueryOrdinalIndex,
    worklist: VecDeque<usize>,
    reached_inputs: Option<&'a [(CallableFormalInput, CallableValuePossibilities)]>,
    requested_inputs: Vec<CallableFormalInput>,
}

pub(super) fn input_position(
    inputs: &[(CallableFormalInput, CallableValuePossibilities)],
    input: &CallableFormalInput,
) -> Result<usize, usize> {
    inputs.binary_search_by(|(candidate, _)| candidate.cmp(input))
}

impl Solver<'_, '_> {
    fn record_dependent(&mut self, target_index: usize, caller_index: Option<usize>) {
        if let Some(caller_index) = caller_index {
            insert_ordered(&mut self.queries[target_index].dependents, caller_index);
        }
    }

    fn enqueue_dependents(&mut self, target_index: usize) {
        let dep_count = self.queries[target_index].dependents.len();
        for dep_pos in 0..dep_count {
            let dependent_index = self.queries[target_index].dependents[dep_pos];
            if !self.queries[dependent_index].in_worklist {
                self.queries[dependent_index].in_worklist = true;
                self.worklist.push_back(dependent_index);
            }
        }
    }

    fn drain_worklist(&mut self) -> CallableValueResult<()> {
        while let Some(query_index) = self.worklist.pop_front() {
            self.queries[query_index].in_worklist = false;
            let result = self.evaluate(query_index)?;
            if self.queries[query_index].value.join(result) {
                self.enqueue_dependents(query_index);
            }
        }
        Ok(())
    }

    fn read_ref(
        &mut self,
        caller_index: Option<usize>,
        query: &CallableValueQuery,
    ) -> CallableValueResult<CallableValuePossibilities> {
        let hash = hash_query(query);
        if let Some(query_index) = self
            .query_ordinals
            .get_with_hash(&self.queries, query, hash)
        {
            self.record_dependent(query_index, caller_index);
            return Ok(self.queries[query_index].value.clone());
        }
        self.insert_missing(caller_index, query.clone(), hash)
    }

    fn read(
        &mut self,
        caller_index: Option<usize>,
        query: CallableValueQuery,
    ) -> CallableValueResult<CallableValuePossibilities> {
        let hash = hash_query(&query);
        if let Some(query_index) = self
            .query_ordinals
            .get_with_hash(&self.queries, &query, hash)
        {
            self.record_dependent(query_index, caller_index);
            return Ok(self.queries[query_index].value.clone());
        }
        self.insert_missing(caller_index, query, hash)
    }

    fn insert_missing(
        &mut self,
        caller_index: Option<usize>,
        query: CallableValueQuery,
        hash: u64,
    ) -> CallableValueResult<CallableValuePossibilities> {
        self.program.validate_query(&query)?;
        if let CallableValueQuery::Storage {
            machine,
            position,
            location,
            contract,
        } = &query
            && self.queries.iter().any(|previous| {
                matches!(&previous.query,
                CallableValueQuery::Storage { machine: m, position: p, location: l, contract: c }
                if m == machine && p == position && c == contract && l.root == location.root
                    && l.path.len() < location.path.len() && location.path.starts_with(&l.path))
            })
        {
            return Ok(CallableValuePossibilities::ceiling(*contract));
        }
        let query_index = self.queries.len();
        let mut dependents = Vec::new();
        if let Some(caller_index) = caller_index {
            dependents.push(caller_index);
        }
        self.queries.push(CallableQueryState {
            hash,
            query,
            value: CallableValuePossibilities::default(),
            sources: None,
            dependents,
            in_worklist: true,
        });
        self.query_ordinals.insert(&self.queries, query_index, hash);
        self.worklist.push_back(query_index);
        Ok(CallableValuePossibilities::default())
    }

    fn invocation(
        &mut self,
        caller_index: usize,
        caller: MachineId,
        invocation: &CallableInvocation,
        output: &CallOutput,
        result_contract: CallableContractId,
    ) -> CallableValueResult<CallableValuePossibilities> {
        self.program.validate_occurrence(caller, invocation)?;
        let mut result = CallableValuePossibilities::default();
        let mut machines = Vec::new();
        match invocation.target {
            CallableInvocationTarget::Machine(machine) => {
                insert_ordered(&mut machines, machine);
            }
            CallableInvocationTarget::Value(value, contract) => {
                let query = self.program.scalar_query(caller, value, contract)?;
                let selected = self.read(Some(caller_index), query)?;
                if !selected.inputs.is_empty() || !selected.unresolved_ceilings.is_empty() {
                    result.join(CallableValuePossibilities::ceiling(result_contract));
                }
                for descriptor in selected.descriptors {
                    let descriptor = self
                        .program
                        .catalog
                        .descriptor(descriptor)
                        .ok_or("callable selection descriptor is absent or stale")?;
                    if descriptor.contract != contract
                        && !self
                            .program
                            .body(caller)?
                            .package_sites
                            .admits_descriptor(invocation, descriptor.contract)
                        && !self
                            .program
                            .catalog
                            .structural_widens_from(contract, descriptor.contract)
                    {
                        return Err("callable selection descriptor changes its contract");
                    }
                    insert_ordered(&mut machines, descriptor.machine);
                }
            }
            CallableInvocationTarget::Opaque => {
                return Ok(CallableValuePossibilities::ceiling(result_contract));
            }
        }
        for machine in machines {
            self.program.validate_actuals(caller, machine, invocation)?;
            let outputs = match output {
                CallOutput::Result(projection) => {
                    self.program
                        .result_queries(machine, projection, result_contract)?
                }
                CallOutput::WrittenArgument(location) => self
                    .program
                    .flow(machine)?
                    .normal_exits
                    .iter()
                    .map(|position| CallableValueQuery::Storage {
                        machine,
                        position: *position,
                        location: location.clone(),
                        contract: result_contract,
                    })
                    .collect(),
            };
            for returned in outputs {
                let values = self.read(Some(caller_index), returned)?;
                if self.reached_inputs.is_some() {
                    result.join(values);
                    continue;
                }
                result.join(CallableValuePossibilities {
                    descriptors: values.descriptors,
                    unresolved_ceilings: values.unresolved_ceilings,
                    inputs: Vec::new(),
                });
                for input in values.inputs {
                    if input.machine != machine {
                        return Err("callable result summary retained another machine's formal");
                    }
                    let actual = self.program.input_actual(&input, caller, invocation)?;
                    result.join(match actual {
                        CallableActualValue::Value(query) => {
                            self.read(Some(caller_index), query)?
                        }
                        CallableActualValue::Ceiling(contract) => {
                            CallableValuePossibilities::ceiling(contract)
                        }
                    });
                }
            }
        }
        Ok(result)
    }

    fn evaluate(&mut self, index: usize) -> CallableValueResult<CallableValuePossibilities> {
        let mut result = CallableValuePossibilities::default();
        let query_machine = self.queries[index].query.machine();
        let query_contract = self.queries[index].query.contract();
        let sources = match &self.queries[index].sources {
            Some(sources) => std::rc::Rc::clone(sources),
            None => {
                let sources: std::rc::Rc<[Source]> =
                    self.program.sources(&self.queries[index].query)?.into();
                self.queries[index].sources = Some(std::rc::Rc::clone(&sources));
                sources
            }
        };
        for source in sources.iter() {
            match source {
                Source::Value(target) => {
                    result.join(self.read_ref(Some(index), target)?);
                }
                Source::Constructed(id) => {
                    let descriptor = self
                        .program
                        .catalog
                        .descriptor(*id)
                        .ok_or("constructed callable descriptor is absent or stale")?;
                    if descriptor.contract != query_contract {
                        return Err("constructed callable descriptor has the wrong exact contract");
                    }
                    self.program.body(descriptor.machine)?;
                    insert_ordered(&mut result.descriptors, *id);
                }
                Source::Input(input) => match self.reached_inputs {
                    Some(inputs) => {
                        insert_ordered(&mut self.requested_inputs, input.clone());
                        if let Ok(position) = input_position(inputs, input) {
                            result.join(inputs[position].1.clone());
                        }
                    }
                    None => {
                        insert_ordered(&mut result.inputs, input.clone());
                    }
                },
                Source::Invocation(invocation, projection) => {
                    result.join(self.invocation(
                        index,
                        query_machine,
                        invocation,
                        projection,
                        query_contract,
                    )?);
                }
                Source::Ceiling => {
                    result.join(CallableValuePossibilities::ceiling(query_contract));
                }
            }
        }
        Ok(result)
    }
}

pub fn resolve_callable_value<'p>(
    program: impl Into<CallableValueView<'p>>,
    query: CallableValueQuery,
) -> CallableValueResult<CallableValuePossibilities> {
    let mut solver = Solver {
        program: program.into(),
        queries: Vec::new(),
        query_ordinals: QueryOrdinalIndex::default(),
        worklist: VecDeque::new(),
        reached_inputs: None,
        requested_inputs: Vec::new(),
    };
    solver.read(None, query)?;
    loop {
        solver.drain_worklist()?;
        let mut bottoms = false;
        for index in 0..solver.queries.len() {
            if solver.queries[index].value.is_bottom() {
                let contract = solver.queries[index].query.contract();
                solver.queries[index]
                    .value
                    .join(CallableValuePossibilities::ceiling(contract));
                solver.enqueue_dependents(index);
                bottoms = true;
            }
        }
        if !bottoms {
            break;
        }
    }
    Ok(std::mem::take(&mut solver.queries[0].value))
}

// The outer reachability fixed point supplies only actual reached inputs.
pub(super) fn resolve_reached_value(
    program: CallableValueView<'_>,
    query: CallableValueQuery,
    inputs: &[(CallableFormalInput, CallableValuePossibilities)],
) -> CallableValueResult<(CallableValuePossibilities, Vec<CallableFormalInput>)> {
    let mut solver = Solver {
        program,
        queries: Vec::new(),
        query_ordinals: QueryOrdinalIndex::default(),
        worklist: VecDeque::new(),
        reached_inputs: Some(inputs),
        requested_inputs: Vec::new(),
    };
    solver.read(None, query)?;
    solver.drain_worklist()?;
    Ok((
        std::mem::take(&mut solver.queries[0].value),
        solver.requested_inputs,
    ))
}

#[cfg(test)]
mod ordinal_index_tests {
    use super::*;

    fn scalar_query(machine: u64, value: u64, contract: u64) -> CallableValueQuery {
        CallableValueQuery::Scalar {
            machine: MachineId::new(machine).expect("nonzero machine id"),
            value: ValueId::new(value).expect("nonzero value id"),
            contract: CallableContractId::new(contract).expect("nonzero contract id"),
        }
    }

    #[test]
    fn query_ordinal_index_handles_growth_and_collisions() {
        let mut queries = Vec::new();
        let mut index = QueryOrdinalIndex::default();

        // Force repeated bucket collisions (same synthetic hash) and multiple
        // table growths past INITIAL_ORDINAL_BUCKETS.
        for ordinal in 0..24u64 {
            let query = scalar_query(1, ordinal + 1, 7);
            let synthetic_hash = if ordinal < 6 {
                0xdead_beef_0000_0007
            } else {
                hash_query(&query)
            };
            assert_eq!(
                index.get_with_hash(&queries, &query, synthetic_hash),
                None,
                "uninserted query must miss"
            );
            let slot = queries.len();
            queries.push(CallableQueryState {
                hash: synthetic_hash,
                query,
                value: CallableValuePossibilities::default(),
                sources: None,
                dependents: Vec::new(),
                in_worklist: false,
            });
            index.insert(&queries, slot, synthetic_hash);
        }

        assert!(index.buckets.len() >= 64);
        assert_eq!(index.len, 24);
        for ordinal in 0..24u64 {
            let query = scalar_query(1, ordinal + 1, 7);
            let synthetic_hash = if ordinal < 6 {
                0xdead_beef_0000_0007
            } else {
                hash_query(&query)
            };
            assert_eq!(
                index.get_with_hash(&queries, &query, synthetic_hash),
                Some(ordinal as usize)
            );
        }

        // Absent query sharing the colliding hash still misses cleanly.
        let missing = scalar_query(1, 99, 7);
        assert_eq!(
            index.get_with_hash(&queries, &missing, 0xdead_beef_0000_0007),
            None
        );
    }
}
