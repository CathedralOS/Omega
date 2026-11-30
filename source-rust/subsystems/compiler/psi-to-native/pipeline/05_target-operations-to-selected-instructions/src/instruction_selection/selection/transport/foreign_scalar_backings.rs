use super::super::reference_input::{borrowed_scalar_source, root_type};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::structural_inputs::structural_reference_input::projected_scalar_codec;
use legalized_operations::{
    LegalizedOperationPlan, LegalizedScalarArgument, LegalizedScalarCall,
    LegalizedScalarInstructionKind as I, LegalizedScalarTerminator as T,
};
use semantic_vocabulary::{MachineId, StructuralPlaceKind};
use std::collections::{BTreeMap, BTreeSet};
use terminal_psi::{StructuralArgument, StructuralTypeShape};

pub(crate) struct ForeignScalarBackingsIndex<'program> {
    program: &'program LegalizedOperationPlan,
    incoming: BTreeMap<MachineId, Vec<(usize, &'program LegalizedScalarCall)>>,
    opaque_ingress: BTreeSet<MachineId>,
    unresolved_callable_ingress: bool,
    callable_invocations:
        &'program terminal_semantics::callable_values::ReachableCallableInvocations,
}

pub(crate) struct ForeignScalarBackings<'program> {
    index: std::sync::Arc<ForeignScalarBackingsIndex<'program>>,
    geometries: &'program crate::instruction_selection::native_geometry::NativeGeometries<'program>,
}

impl<'program> std::ops::Deref for ForeignScalarBackings<'program> {
    type Target = ForeignScalarBackingsIndex<'program>;

    fn deref(&self) -> &Self::Target {
        &self.index
    }
}
struct Coordinate {
    function: usize,
    source: StructuralArgument,
    dependencies: Vec<usize>,
    backing: bool,
}
impl<'program> ForeignScalarBackingsIndex<'program> {
    pub(crate) fn new(
        program: &'program LegalizedOperationPlan,
        callable_invocations: &'program terminal_semantics::callable_values::ReachableCallableInvocations,
    ) -> Result<std::sync::Arc<Self>, SelectedInstructionError> {
        let mut context = Self {
            program,
            incoming: BTreeMap::new(),
            opaque_ingress: BTreeSet::from([program.entry]),
            unresolved_callable_ingress: false,
            callable_invocations,
        };
        for (position, function) in program.scalar_functions.iter().enumerate() {
            for instruction in function.instructions() {
                if let I::Call(call) = &instruction.kind {
                    context.retain_call(
                        position,
                        target_vocabulary::CallSiteOwner::Operation(instruction.operation),
                        call,
                    )?;
                }
            }
            for block in &function.blocks {
                if let T::InvokeNoNormal { psi_edge, call, .. } = &block.terminator {
                    context.retain_call(
                        position,
                        target_vocabulary::CallSiteOwner::InvokeNoNormal(*psi_edge),
                        call,
                    )?;
                }
                for (owner, call) in block.terminator.cleanup_calls() {
                    context.retain_call(position, *owner, call)?;
                }
            }
        }
        Ok(std::sync::Arc::new(context))
    }

    fn retain_call(
        &mut self,
        caller: usize,
        owner: target_vocabulary::CallSiteOwner,
        call: &'program LegalizedScalarCall,
    ) -> Result<(), SelectedInstructionError> {
        match call.target {
            target_vocabulary::NativeCallTarget::Machine(callee) => {
                self.incoming
                    .entry(callee)
                    .or_default()
                    .push((caller, call));
            }
            target_vocabulary::NativeCallTarget::Callable { callee, contract } => {
                use terminal_semantics::callable_values::{
                    CallableInvocationSite, CallableInvocationTarget,
                };
                let machine = self.program.scalar_functions[caller].machine;
                let site = match owner {
                    target_vocabulary::CallSiteOwner::Operation(operation) => {
                        CallableInvocationSite::Invocation(
                            semantic_vocabulary::InvocationSite::Operation(operation),
                        )
                    }
                    target_vocabulary::CallSiteOwner::InvokeNoNormal(edge) => {
                        CallableInvocationSite::Invocation(
                            semantic_vocabulary::InvocationSite::InvokeNoNormal(edge),
                        )
                    }
                    target_vocabulary::CallSiteOwner::ExternalCompletion(edge) => {
                        CallableInvocationSite::Invocation(
                            semantic_vocabulary::InvocationSite::ExternalCompletion(edge),
                        )
                    }
                    target_vocabulary::CallSiteOwner::CleanupAction {
                        edge,
                        action_ordinal,
                    } => CallableInvocationSite::CleanupAction {
                        edge,
                        action_ordinal,
                    },
                    target_vocabulary::CallSiteOwner::Installation { .. } => {
                        return Err(SelectedInstructionError::custody_because(
                            "installed operation cannot impersonate a callable source invocation",
                        ));
                    }
                };
                let Some(invocation) = self.callable_invocations.site(machine, site) else {
                    if self
                        .callable_invocations
                        .reached_machines
                        .binary_search(&machine)
                        .is_ok()
                    {
                        return Err(SelectedInstructionError::custody_because(
                            "callable backing query lost its reached source occurrence",
                        ));
                    }
                    return Ok(());
                };
                if invocation.invocation.target != CallableInvocationTarget::Value(callee, contract)
                {
                    return Err(SelectedInstructionError::custody_because(
                        "callable backing query changed its evaluated code operand or contract",
                    ));
                }
                if !invocation.targets_are_resolved() {
                    self.unresolved_callable_ingress = true;
                }
                for machine in &invocation.selected_machines {
                    self.incoming
                        .entry(*machine)
                        .or_default()
                        .push((caller, call));
                }
            }
            target_vocabulary::NativeCallTarget::Dynamic { .. } => {
                self.opaque_ingress.extend(
                    self.program
                        .scalar_functions
                        .iter()
                        .filter(|function| function.call_plan == call.call_plan)
                        .map(|function| function.machine),
                );
            }
        }
        Ok(())
    }
}

impl<'program> ForeignScalarBackings<'program> {
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn new(
        program: &'program LegalizedOperationPlan,
        geometries: &'program crate::instruction_selection::native_geometry::NativeGeometries<
            'program,
        >,
        callable_invocations: &'program terminal_semantics::callable_values::ReachableCallableInvocations,
    ) -> Result<Self, SelectedInstructionError> {
        let index = ForeignScalarBackingsIndex::new(program, callable_invocations)?;
        Ok(Self { index, geometries })
    }

    pub(crate) fn with_index(
        index: std::sync::Arc<ForeignScalarBackingsIndex<'program>>,
        geometries: &'program crate::instruction_selection::native_geometry::NativeGeometries<
            'program,
        >,
    ) -> Self {
        Self { index, geometries }
    }

    pub(crate) fn matches(
        &self,
        function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
        source: &StructuralArgument,
        width: u32,
    ) -> Result<bool, SelectedInstructionError> {
        let function = self
            .program
            .scalar_functions
            .iter()
            .position(|candidate| std::ptr::eq(candidate, &**function))
            .ok_or_else(|| {
                SelectedInstructionError::custody_because(
                    "foreign backing query lost its exact closed function",
                )
            })?;
        let mut coordinates = vec![Coordinate {
            function,
            source: source.clone(),
            dependencies: Vec::new(),
            backing: false,
        }];
        let mut cursor = 0;
        while cursor < coordinates.len() {
            let function_index = coordinates[cursor].function;
            let function = &self.program.scalar_functions[function_index];
            let (declarations, inputs) = function.native_layout_inputs();
            let geometry = self.geometries.get(declarations, inputs).ok_or_else(|| {
                SelectedInstructionError::custody_because(
                    "foreign backing query lost its prepared native geometry",
                )
            })?;
            let function = &crate::instruction_selection::native_geometry::NativeInput::new(
                function, geometry,
            );
            let Some(origins) = super::super::storage_origin_input::scalar_storage_origins(
                function,
                &coordinates[cursor].source,
            )?
            else {
                return Ok(false);
            };
            let signature = function
                .structural
                .as_ref()
                .ok_or_else(SelectedInstructionError::custody)?;
            for origin in origins {
                let origin = match origin {
                    super::super::storage_origin_input::ScalarStorageOrigin::Width(actual) => {
                        if actual != width {
                            return Ok(false);
                        }
                        coordinates[cursor].backing = true;
                        continue;
                    }
                    super::super::storage_origin_input::ScalarStorageOrigin::Source(origin) => {
                        origin
                    }
                };
                let declaration = signature
                    .structural_place(origin.place)
                    .ok_or_else(SelectedInstructionError::custody)?;
                let pointer_ingress = borrowed_scalar_source(function, origin.place).is_some()
                    || origin
                        .path
                        .contains(&terminal_psi::StructuralPathSegment::Referent);
                if !pointer_ingress {
                    let root = root_type(function, origin.place)
                        .ok_or_else(SelectedInstructionError::custody)?;
                    let footprint = inline_footprint(function, root, &origin.path);
                    if let Some(actual) = footprint {
                        if actual != width {
                            return Ok(false);
                        }
                        coordinates[cursor].backing = true;
                        continue;
                    }
                }
                if let StructuralPlaceKind::Parameter { position } = declaration.kind {
                    if self.unresolved_callable_ingress
                        || self.opaque_ingress.contains(&function.machine)
                    {
                        return Ok(false);
                    }
                    let Some(calls) = self
                        .incoming
                        .get(&function.machine)
                        .filter(|calls| !calls.is_empty())
                    else {
                        return Ok(false);
                    };
                    for (caller, call) in calls {
                        let actual = call
                            .arguments
                            .iter()
                            .filter_map(|argument| match argument {
                                LegalizedScalarArgument::Structural { semantic, .. } => {
                                    Some(semantic)
                                }
                                _ => None,
                            })
                            .nth(position as usize)
                            .ok_or_else(|| {
                                SelectedInstructionError::custody_because(
                                    "foreign backing ingress lost its actual structural argument",
                                )
                            })?;
                        let mut source = actual.clone();
                        source.path.extend_from_slice(&origin.path);
                        let existing = coordinates.iter().position(|previous| {
                            previous.function == *caller
                                && terminal_semantics::same_descriptor_coordinate(
                                    &previous.source,
                                    &source,
                                )
                        });
                        let dependency = if let Some(existing) = existing {
                            existing
                        } else {
                            if coordinates.iter().any(|previous| {
                                previous.function == *caller
                                    && previous.source.place == source.place
                                    && source.path.len() > previous.source.path.len()
                                    && source.path.starts_with(&previous.source.path)
                            }) {
                                return Ok(false);
                            }
                            let dependency = coordinates.len();
                            coordinates.push(Coordinate {
                                function: *caller,
                                source,
                                dependencies: Vec::new(),
                                backing: false,
                            });
                            dependency
                        };
                        coordinates[cursor].dependencies.push(dependency);
                    }
                } else {
                    return Ok(false);
                }
            }
            cursor += 1;
        }
        let mut grounded = coordinates
            .iter()
            .map(|coordinate| coordinate.backing)
            .collect::<Vec<_>>();
        loop {
            let mut changed = false;
            for (position, coordinate) in coordinates.iter().enumerate() {
                if !grounded[position]
                    && coordinate
                        .dependencies
                        .iter()
                        .any(|dependency| grounded[*dependency])
                {
                    grounded[position] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        Ok(grounded.into_iter().all(|grounded| grounded))
    }
}

fn inline_footprint(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    root: semantic_vocabulary::StructuralTypeId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Option<u32> {
    let signature = function.structural.as_ref()?;
    let codec = projected_scalar_codec(root, path, function.geometry());
    if let Some(codec) = codec {
        return Some(u32::from(codec.byte_size()));
    }
    if !path.is_empty() {
        return None;
    }
    let StructuralTypeShape::FixedArray { element, .. } = signature.structural_type(root)?.shape
    else {
        return None;
    };
    projected_scalar_codec(element, &[], function.geometry())
        .map(|codec| u32::from(codec.byte_size()))
}
