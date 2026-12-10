//! Fixed-point callable value solver and public resolution entrypoints.

use super::*;

struct CallableQueryState {
    query: CallableValueQuery,
    value: CallableValuePossibilities,
    sources: Option<std::rc::Rc<[Source]>>,
}

struct Solver<'a, 'program> {
    program: CallableValueView<'program>,
    // Discovery order is the solver's evaluation order. Only this compact
    // ordinal roster is sorted for repeated lookup of actual query rows.
    queries: Vec<CallableQueryState>,
    lookup: Vec<usize>,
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
    fn query_index(&self, query: &CallableValueQuery) -> Result<usize, usize> {
        self.lookup
            .binary_search_by(|index| self.queries[*index].query.cmp(query))
            .map(|position| self.lookup[position])
    }

    fn read_ref(
        &mut self,
        query: &CallableValueQuery,
    ) -> CallableValueResult<CallableValuePossibilities> {
        let position = match self.query_index(query) {
            Ok(index) => return Ok(self.queries[index].value.clone()),
            Err(position) => position,
        };
        self.insert_missing(position, query.clone())
    }

    fn read(
        &mut self,
        query: CallableValueQuery,
    ) -> CallableValueResult<CallableValuePossibilities> {
        let position = match self.query_index(&query) {
            Ok(index) => return Ok(self.queries[index].value.clone()),
            Err(position) => position,
        };
        self.insert_missing(position, query)
    }

    fn insert_missing(
        &mut self,
        position: usize,
        query: CallableValueQuery,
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
        let index = self.queries.len();
        self.queries.push(CallableQueryState {
            query,
            value: CallableValuePossibilities::default(),
            sources: None,
        });
        self.lookup.insert(position, index);
        Ok(CallableValuePossibilities::default())
    }

    fn invocation(
        &mut self,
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
                let selected = self.read(query)?;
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
                let values = self.read(returned)?;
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
                        CallableActualValue::Value(query) => self.read(query)?,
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
                    result.join(self.read_ref(target)?);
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
        lookup: Vec::new(),
        reached_inputs: None,
        requested_inputs: Vec::new(),
    };
    solver.read(query)?;
    loop {
        let count = solver.queries.len();
        let mut changed = false;
        for index in 0..count {
            let result = solver.evaluate(index)?;
            changed |= solver.queries[index].value.join(result);
        }
        if changed || solver.queries.len() != count {
            continue;
        }
        let mut bottoms = false;
        for row in &mut solver.queries {
            if row.value.is_bottom() {
                row.value
                    .join(CallableValuePossibilities::ceiling(row.query.contract()));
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
        lookup: Vec::new(),
        reached_inputs: Some(inputs),
        requested_inputs: Vec::new(),
    };
    solver.read(query)?;
    loop {
        let count = solver.queries.len();
        let mut changed = false;
        for index in 0..count {
            let result = solver.evaluate(index)?;
            changed |= solver.queries[index].value.join(result);
        }
        if !changed && count == solver.queries.len() {
            break;
        }
    }
    Ok((
        std::mem::take(&mut solver.queries[0].value),
        solver.requested_inputs,
    ))
}
