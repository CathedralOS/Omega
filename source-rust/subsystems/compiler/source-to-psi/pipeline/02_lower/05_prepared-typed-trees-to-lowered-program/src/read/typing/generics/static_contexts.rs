//! When lowering copies a helper body into a loop, its calls still refer to
//! the original callback parameter. Source call records preserve that connection.
use crate::source_state::SourceCallCorrespondence;
use crate::source_state::data::TypeParameter;
use semantic_vocabulary::{InvocationSite, MachineId};
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct, RefusalReason, RefusalSite};
use terminal_psi::static_reach::StaticReachParameter;

use crate::read::Program;

#[derive(Clone, Copy, PartialEq, Eq)]
enum StaticParameter<'a> {
    Declared(&'a TypeParameter),
    Evidence(&'a crate::source_state::machine::GenericConformanceBound),
}

impl StaticParameter<'_> {
    fn symbol(self) -> SymbolHandle {
        match self {
            Self::Declared(parameter) => parameter.symbol,
            Self::Evidence(bound) => bound.binder,
        }
    }
}

struct Origin<'a> {
    owner: MachineId,
    declaration: StaticParameter<'a>,
    requirements: Vec<MachineId>,
}

fn symbol_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

fn identity(owner: MachineId, reason: &'static str) -> crate::Refusal {
    crate::Refusal {
        reason: RefusalReason::ForeignIdentity,
        site: RefusalSite::Machine(owner, Construct::Machine),
        source_span: None,
        detail: reason.into(),
        obligation: None,
    }
}

impl<'t> Program<'t> {
    fn static_parameter_roster(
        &self,
        owner: SymbolHandle,
    ) -> impl Iterator<Item = StaticParameter<'t>> {
        let ordinary = self.typed.declaration_type_parameters(owner);
        ordinary.iter().map(StaticParameter::Declared).chain(
            self.typed
                .callable_conformance_bounds(owner)
                .unwrap_or_default()
                .iter()
                .filter(move |bound| {
                    !ordinary
                        .iter()
                        .any(|parameter| parameter.symbol == bound.binder)
                })
                .map(StaticParameter::Evidence),
        )
    }

    pub(in crate::read) fn static_parameter_position(
        &self,
        owner: SymbolHandle,
        parameter: SymbolHandle,
    ) -> Option<usize> {
        self.static_parameter_roster(owner)
            .position(|declared| declared.symbol() == parameter)
    }

    fn static_parameter(&self, owner: MachineId, position: u32) -> Checked<StaticParameter<'t>> {
        let symbol = self
            .symbols
            .get(owner)
            .ok_or_else(|| identity(owner, "static callback context lost its source machine"))?;
        self.static_parameter_roster(*symbol)
            .nth(position as usize)
            .ok_or_else(|| identity(owner, "static callback context lost its original parameter"))
    }

    fn same_static_parameter(
        &self,
        origin: &Origin<'_>,
        owner: MachineId,
        declaration: StaticParameter<'_>,
    ) -> Checked<bool> {
        let first = origin.declaration;
        if first == declaration {
            return Ok(true);
        }
        let (StaticParameter::Declared(first), StaticParameter::Declared(declaration)) =
            (first, declaration)
        else {
            return Ok(false);
        };
        if first.symbol != declaration.symbol
            || first.name != declaration.name
            || first.bounds != declaration.bounds
        {
            return Ok(false);
        }
        let source = |machine| self.machine_symbol(machine);
        self.typed
            .copied_parameter_kinds_match(
                &first.kind,
                source(origin.owner)?,
                &declaration.kind,
                source(owner)?,
            )
            .map_err(|reason| identity(owner, reason))
    }

    pub(crate) fn static_reach_contexts(
        &self,
        module: &mut terminal_psi::TerminalModule,
        calls: &[SourceCallCorrespondence],
    ) -> Checked<Vec<StaticReachParameter>> {
        if self.static_reach_parameters.is_empty() {
            return Ok(Vec::new());
        }
        let mut declared = Vec::with_capacity(self.static_reach_parameters.len());
        for row in &self.static_reach_parameters {
            let declaration = self.static_parameter(row.owner, row.parameter)?;
            declared.push((declaration, row.requirement, row.owner));
        }
        if declared.len() > 1
            && !declared.is_sorted_by_key(|(declaration, requirement, _)| {
                (symbol_key(declaration.symbol()), *requirement)
            })
        {
            declared.sort_unstable_by_key(|(declaration, requirement, _)| {
                (symbol_key(declaration.symbol()), *requirement)
            });
        }
        let mut origins: Vec<Origin> = Vec::new();
        for (declaration, requirement, owner) in declared {
            if origins
                .last()
                .is_none_or(|origin| origin.declaration.symbol() != declaration.symbol())
            {
                origins.push(Origin {
                    owner,
                    declaration,
                    requirements: Vec::new(),
                });
            }
            let origin = origins.last_mut().expect("the new origin exists");
            if !self.same_static_parameter(origin, owner, declaration)? {
                return Err(identity(
                    owner,
                    "static callback context changed its original declaration",
                ));
            }
            if origin.requirements.last() != Some(&requirement) {
                origin.requirements.push(requirement);
            }
        }

        // A wrapper retains its declared parameter even if only a helper calls
        // through it. This records where the callback came from; selecting its
        // body still requires the ordinary contract checks.
        let mut positions = Vec::new();
        let mut parameters = Vec::new();
        for (owner, symbol) in self.symbols.iter() {
            for (position, declaration) in self.static_parameter_roster(*symbol).enumerate() {
                let Ok(origin) = origins
                    .binary_search_by_key(&symbol_key(declaration.symbol()), |origin| {
                        symbol_key(origin.declaration.symbol())
                    })
                else {
                    continue;
                };
                let origin = &origins[origin];
                if !self.same_static_parameter(origin, owner, declaration)? {
                    return Err(identity(
                        owner,
                        "static callback context changed an inherited declaration",
                    ));
                }
                let position = u32::try_from(position).map_err(|_| {
                    identity(owner, "static callback context has too many parameters")
                })?;
                positions.push(((owner, symbol_key(declaration.symbol())), position));
                parameters.extend(origin.requirements.iter().map(|&requirement| {
                    StaticReachParameter {
                        owner,
                        parameter: position,
                        requirement,
                    }
                }));
            }
        }
        if parameters.len() > 1 {
            if !parameters.is_sorted() {
                parameters.sort_unstable();
            }
            parameters.dedup();
        }
        if positions.len() > 1 && !positions.is_sorted_by_key(|(key, _)| *key) {
            positions.sort_unstable_by_key(|(key, _)| *key);
        }

        let mut source_calls = calls.iter().collect::<Vec<_>>();
        if source_calls.len() > 1 {
            if !source_calls.is_sorted_by_key(|call| (call.machine, call.site)) {
                source_calls.sort_unstable_by_key(|call| (call.machine, call.site));
            }
            for pair in source_calls.windows(2) {
                if (pair[0].machine, pair[0].site) == (pair[1].machine, pair[1].site) {
                    return Err(identity(
                        pair[1].machine,
                        "static callback context repeats a source call",
                    ));
                }
            }
        }
        let normalize = |owner, site, callee, binding| -> Checked<u32> {
            let source = source_calls
                .binary_search_by_key(&(owner, site), |call| (call.machine, call.site))
                .map(|index| source_calls[index])
                .map_err(|_| {
                    identity(owner, "static callback context lost its actual source call")
                })?;
            let declaration = self.static_parameter(source.source_member, binding)?;
            let original = StaticReachParameter {
                owner: source.source_member,
                parameter: binding,
                requirement: callee,
            };
            if self
                .static_reach_parameters
                .binary_search(&original)
                .is_err()
            {
                return Err(identity(
                    owner,
                    "static callback call differs from its original requirement",
                ));
            }
            positions
                .binary_search_by_key(&(owner, symbol_key(declaration.symbol())), |(key, _)| *key)
                .map(|index| positions[index].1)
                .map_err(|_| {
                    identity(
                        owner,
                        "copied callback call is outside its declared context",
                    )
                })
        };
        let mut requirements = self
            .static_reach_parameters
            .iter()
            .map(|row| row.requirement)
            .collect::<Vec<_>>();
        if requirements.len() > 1 {
            if !requirements.is_sorted() {
                requirements.sort_unstable();
            }
            requirements.dedup();
        }
        let is_tracked_requirement = |callee: MachineId| match requirements.as_slice() {
            [only] => *only == callee,
            slice => slice.binary_search(&callee).is_ok(),
        };
        for machine in &mut module.machines {
            for block in &mut machine.blocks {
                for operation in &mut block.operations {
                    let Some(binding) = operation.static_reach_binding else {
                        continue;
                    };
                    let Some(inputs) = operation.module_invocation() else {
                        return Err(identity(
                            machine.id,
                            "static callback binding is attached to a non-call operation",
                        ));
                    };
                    if is_tracked_requirement(inputs.callee) {
                        operation.static_reach_binding = Some(normalize(
                            machine.id,
                            InvocationSite::Operation(operation.id),
                            inputs.callee,
                            binding,
                        )?);
                    }
                }
                if let terminal_psi::Terminator::InvokeNoNormal {
                    edge,
                    callee,
                    static_reach_binding: Some(binding),
                    ..
                } = &mut block.terminator
                    && is_tracked_requirement(*callee)
                {
                    *binding = normalize(
                        machine.id,
                        InvocationSite::InvokeNoNormal(*edge),
                        *callee,
                        *binding,
                    )?;
                }
            }
        }
        Ok(parameters)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::data::{MachineParameterContract, TypeParameterKind};
    use crate::source_state::expression::ExpressionNode;
    use crate::source_state::machine::Machine;
    use crate::source_state::{SourceNode, TypedTrees};
    use crate::source_symbols::SymbolTableBuilder;
    use arena::NumericId;
    use semantic_vocabulary::{BlockId, EdgeId, OperationId};
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_psi::{
        Block, MachineContract, Operation, OperationKind, OperationResult, TerminalMachine,
        TerminalModule, Terminator,
    };

    fn id<T: NumericId>(raw: u64) -> T {
        T::new(raw).expect("nonzero id")
    }

    fn machine_with_op(machine_id: u64, op: Operation) -> TerminalMachine {
        let mut block = Block::plain(
            id::<BlockId>(1),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: id::<EdgeId>(1),
                cleanup_actions: Vec::new(),
            },
        );
        block.operations.push(op);
        TerminalMachine {
            call_formations: Vec::new(),
            assembly_target_requirement: Default::default(),
            id: id::<MachineId>(machine_id),
            attachment: None,
            ranked_scc: None,
            structural_places: Vec::new(),
            block_entry_claims: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: id::<BlockId>(1),
            blocks: vec![block],
            contract: MachineContract::empty(id(machine_id)),
        }
    }

    #[test]
    fn static_reach_contexts_normalizes_valid_binding_and_reports_corrupt_handoffs() {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let decls = builder.insert_children(
            root,
            [(SymbolKind::Machine, SymbolNameRef::Static("wrapper"))],
        );
        let wrapper = decls.handle_at(0);
        let callback = builder
            .insert_children(
                wrapper,
                [(SymbolKind::MachineParameter, SymbolNameRef::Static("F"))],
            )
            .handle_at(0);

        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let tparams = typed.data_type_parameters.insert_many([TypeParameter {
            name: "F".into(),
            symbol: callback,
            kind: TypeParameterKind::Machine {
                contract: MachineParameterContract::Structural(Box::default()),
            },
            bounds: Default::default(),
        }]);
        typed.push_machine(Machine {
            symbol: wrapper,
            type_parameters: tparams,
            ..Default::default()
        });
        let call_expr = typed.expression_table.insert(ExpressionNode::Boolean(true));

        let mut program = Program::new(&typed, false);
        let owner_id = program.reserve_row(wrapper).expect("owner id");
        let requirement = id::<MachineId>(2);
        program.static_reach_parameters.push(StaticReachParameter {
            owner: owner_id,
            parameter: 0,
            requirement,
        });

        let mut call_op = Operation::unsuspended(
            id::<OperationId>(1),
            OperationResult::Unit,
            OperationKind::Call {
                callee: requirement,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        );
        call_op.static_reach_binding = Some(0);
        let correspondence = SourceCallCorrespondence {
            machine: owner_id,
            source_member: owner_id,
            owner: wrapper,
            site: InvocationSite::Operation(id::<OperationId>(1)),
            source: SourceNode::Expression(call_expr),
        };

        // Positive: normalizes the callback binding and emits the static reach parameter.
        {
            let mut module = TerminalModule::declarations();
            module
                .machines
                .push(machine_with_op(owner_id.get(), call_op.clone()));
            let published = program
                .static_reach_contexts(&mut module, std::slice::from_ref(&correspondence))
                .unwrap();
            assert_eq!(published.len(), 1);
            assert_eq!(published[0].owner, owner_id);
            assert_eq!(published[0].parameter, 0);
            assert_eq!(published[0].requirement, requirement);
            assert_eq!(
                module.machines[0].blocks[0].operations[0].static_reach_binding,
                Some(0)
            );
        }

        // Negative: repeated source call correspondence reports ForeignIdentity.
        {
            let mut module = TerminalModule::declarations();
            module
                .machines
                .push(machine_with_op(owner_id.get(), call_op.clone()));
            let refusal = program
                .static_reach_contexts(&mut module, &[correspondence, correspondence])
                .unwrap_err();
            assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
            assert_eq!(
                refusal.detail,
                "static callback context repeats a source call"
            );
        }

        // Negative: missing source call correspondence reports ForeignIdentity.
        {
            let mut module = TerminalModule::declarations();
            module
                .machines
                .push(machine_with_op(owner_id.get(), call_op));
            let refusal = program.static_reach_contexts(&mut module, &[]).unwrap_err();
            assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
            assert_eq!(
                refusal.detail,
                "static callback context lost its actual source call"
            );
        }

        // Negative: static callback binding on a non-call operation reports ForeignIdentity.
        {
            let mut non_call = Operation::unsuspended(
                id::<OperationId>(1),
                OperationResult::Unit,
                OperationKind::BooleanConstant { value: true },
            );
            non_call.static_reach_binding = Some(0);
            let mut module = TerminalModule::declarations();
            module
                .machines
                .push(machine_with_op(owner_id.get(), non_call));
            let refusal = program
                .static_reach_contexts(&mut module, std::slice::from_ref(&correspondence))
                .unwrap_err();
            assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
            assert_eq!(
                refusal.detail,
                "static callback binding is attached to a non-call operation"
            );
        }

        // Negative: out-of-range parameter position reports ForeignIdentity.
        program.static_reach_parameters[0].parameter = 4;
        let mut module = TerminalModule::declarations();
        let refusal = program.static_reach_contexts(&mut module, &[]).unwrap_err();
        assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            refusal.detail,
            "static callback context lost its original parameter"
        );
    }
}
