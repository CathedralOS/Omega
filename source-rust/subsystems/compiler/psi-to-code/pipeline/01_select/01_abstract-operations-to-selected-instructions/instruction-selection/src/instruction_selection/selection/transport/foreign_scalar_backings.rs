// Interprocedurally verifies that every caller-supplied backing for a borrowed scalar argument has an exact matching byte width.

use super::super::reference_input::{borrowed_scalar_source, root_type};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::structural_inputs::structural_reference_input::projected_scalar_codec;
use legalized_operations::{
    LegalizedOperationPlan, LegalizedScalarArgument, LegalizedScalarCall,
    LegalizedScalarInstructionKind as I, LegalizedScalarTerminator as T,
};
use semantic_vocabulary::{MachineId, StructuralPlaceKind};
use terminal_psi::{StructuralArgument, StructuralTypeShape};

pub(crate) struct ForeignScalarBackingsIndex<'program> {
    functions: Vec<&'program legalized_operations::LegalizedScalarFunction>,
    slabs: Vec<&'program legalized_operations::LegalizedSlab>,
    incoming: Vec<(MachineId, usize, &'program LegalizedScalarCall)>, // Sorted by callee `MachineId` for binary search; only callers reachable from `external_entries`.
    external_entries: Vec<MachineId>, // Sorted machines callable from outside the closed direct-call graph.
    reachable: Vec<bool>, // Indexed by `program.scalar_functions` position; true when reachable from `external_entries`.
    has_query_site: Vec<bool>, // True when a function contains any call with an IndirectLoan or WholeBorrow structural argument.
    unresolved_callable_ingress: bool, // True if any reachable indirect call has unresolved targets (forces fail-closed).
    callable_invocations:
        &'program terminal_semantics::callable_values::ReachableCallableInvocations,
}

pub(crate) struct BackingAnalysis<'program> {
    index: std::sync::Arc<ForeignScalarBackingsIndex<'program>>,
    geometries: &'program crate::instruction_selection::native_geometry::FrozenNativeGeometries,
}

impl<'program> std::ops::Deref for BackingAnalysis<'program> {
    type Target = ForeignScalarBackingsIndex<'program>;

    fn deref(&self) -> &Self::Target {
        &self.index
    }
}
pub(crate) struct BackingProof {
    machine: MachineId,
    coordinate: StructuralArgument,
    width: u32,
    result: Result<bool, SelectedInstructionError>,
}

pub(crate) struct ForeignScalarBackings<'a>(pub &'a [BackingProof]);

impl ForeignScalarBackings<'_> {
    pub(crate) fn matches(
        &self,
        function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
        source: &StructuralArgument,
        width: u32,
    ) -> Result<bool, SelectedInstructionError> {
        self.0
            .iter()
            .find(|proof| {
                proof.machine == function.machine
                    && proof.coordinate == *source
                    && proof.width == width
            })
            .ok_or_else(|| {
                SelectedInstructionError::custody_because(
                    "foreign backing query lost its exact closed function and argument",
                )
            })?
            .result
            .clone()
    }
}

struct Coordinate {
    function: usize,            // Index into `program.scalar_functions`.
    source: StructuralArgument, // Projected structural argument being traced in `function`.
    backing: bool, // True once this coordinate reaches a concrete width-matched backing.
    next_in_bucket: u32, // Intrusive singly-linked list link within `(function, place)` bucket (`EMPTY_SLOT` terminates).
}
enum ExtractedCallEdge<'program> {
    Direct {
        callee_machine: MachineId,
        callee_position: Option<usize>,
        call: &'program LegalizedScalarCall,
    },
    Callable {
        owner: target_vocabulary::CallSiteOwner,
        call: &'program LegalizedScalarCall,
    },
    ExternalChecked {
        callee_position: usize,
    },
}

#[inline]
fn structural_arg_is_backing_candidate(
    argument: &target_vocabulary::TargetStructuralArgument,
) -> bool {
    use target_vocabulary::StructuralArgumentDerivation;
    match &argument.derivation {
        StructuralArgumentDerivation::IndirectLoan(slots) => {
            slots.last().is_some_and(|slot| slot.scalar_descriptor)
        }
        StructuralArgumentDerivation::WholeBorrow => {
            argument.shape.class == calling_conventions::ValueClass::BorrowedReference
        }
        StructuralArgumentDerivation::Owned
        | StructuralArgumentDerivation::InlineLoan
        | StructuralArgumentDerivation::PrimitiveLocal
        | StructuralArgumentDerivation::FixedByteView
        | StructuralArgumentDerivation::FixedElementView
        | StructuralArgumentDerivation::ByteOwnerView => false,
    }
}

#[inline]
fn call_has_backing_candidate(call: &LegalizedScalarCall) -> bool {
    call.arguments.iter().any(|argument| {
        matches!(
            argument,
            LegalizedScalarArgument::Structural { target, .. }
                if structural_arg_is_backing_candidate(target)
        )
    })
}

impl<'program> ForeignScalarBackingsIndex<'program> {
    pub(crate) fn has_query_site(&self, index: usize) -> bool {
        self.has_query_site[index]
    }

    pub(crate) fn new_in<Workers: legalized_operations::function_ranges::FunctionRanges>(
        program: &'program LegalizedOperationPlan,
        functions: Vec<&'program legalized_operations::LegalizedScalarFunction>,
        slabs: &[&'program legalized_operations::LegalizedSlab],
        callable_invocations: &'program terminal_semantics::callable_values::ReachableCallableInvocations,
        external_entries: &[MachineId],
    ) -> Result<std::sync::Arc<Self>, SelectedInstructionError> {
        let mut roots = Vec::with_capacity(external_entries.len() + 1);
        roots.push(program.entry);
        roots.extend_from_slice(external_entries);
        roots.extend(callable_invocations.roots.iter().copied());
        if let Some(execution) = program.execution.as_ref() {
            roots.push(execution.roots().entry);
            roots.extend(execution.callable_invocations().roots.iter().copied());
            for (entry, summary) in execution.entry_callable_invocations() {
                roots.push(*entry);
                roots.extend(summary.roots.iter().copied());
            }
        }
        roots.sort_unstable();
        roots.dedup();

        let mut machine_positions: Vec<(MachineId, usize)> = functions
            .iter()
            .enumerate()
            .map(|(position, function)| (function.machine, position))
            .collect();
        if !machine_positions.is_sorted_by_key(|&(machine, _)| machine) {
            machine_positions.sort_unstable_by_key(|&(machine, _)| machine);
        }

        let lookup_position = |machine: MachineId| -> Option<usize> {
            machine_positions
                .binary_search_by_key(&machine, |&(id, _)| id)
                .ok()
                .map(|slot| machine_positions[slot].1)
        };

        // Scan every function's instructions and terminators in parallel once to extract
        // compact outgoing call edges and detect whether each function has any foreign
        // scalar backing candidate site.
        let extracted_parts = legalized_operations::function_ranges::map_ranges::<Workers, _>(
            functions.len(),
            |range| {
                let mut rows = Vec::with_capacity(range.len());
                for index in range {
                    let function = functions[index];
                    let mut edges = Vec::new();
                    let mut has_candidate = false;
                    let record_call =
                        |edges: &mut Vec<ExtractedCallEdge<'program>>,
                         has_candidate: &mut bool,
                         owner: target_vocabulary::CallSiteOwner,
                         call: &'program LegalizedScalarCall| {
                            if !*has_candidate && call_has_backing_candidate(call) {
                                *has_candidate = true;
                            }
                            match call.target {
                                target_vocabulary::NativeCallTarget::Machine(callee) => {
                                    edges.push(ExtractedCallEdge::Direct {
                                        callee_machine: callee,
                                        callee_position: lookup_position(callee),
                                        call,
                                    });
                                }
                                target_vocabulary::NativeCallTarget::Callable { .. } => {
                                    edges.push(ExtractedCallEdge::Callable { owner, call });
                                }
                            }
                        };
                    if let Some(&body) = slabs.get(index) {
                        has_candidate = body.cold_foreign_calls.iter().any(|call| {
                            call.structural_arguments
                                .iter()
                                .any(structural_arg_is_backing_candidate)
                        });
                        for row in &body.ops {
                            let owner = target_vocabulary::CallSiteOwner::Operation(
                                body.op_meta[row.cold_meta_idx as usize].operation,
                            );
                            if let Some(call) = body.call(row) {
                                record_call(&mut edges, &mut has_candidate, owner, call);
                            } else if let Some(I::InstallStaticInterrupt { calls, .. }) =
                                body.structural(row)
                            {
                                for call in calls.iter() {
                                    record_call(&mut edges, &mut has_candidate, owner, call);
                                }
                            }
                        }
                    }
                    for block in &function.blocks {
                        for instruction in &block.instructions {
                            if let I::Call(call) = &instruction.kind {
                                record_call(
                                    &mut edges,
                                    &mut has_candidate,
                                    target_vocabulary::CallSiteOwner::Operation(
                                        instruction.operation,
                                    ),
                                    call,
                                );
                            } else if let I::InstallStaticInterrupt { calls, .. } =
                                &instruction.kind
                            {
                                for call in calls.iter() {
                                    record_call(
                                        &mut edges,
                                        &mut has_candidate,
                                        target_vocabulary::CallSiteOwner::Operation(
                                            instruction.operation,
                                        ),
                                        call,
                                    );
                                }
                            } else if let I::NormalizedForeignCall(call) = &instruction.kind
                                && !has_candidate
                                && call
                                    .structural_arguments
                                    .iter()
                                    .any(structural_arg_is_backing_candidate)
                            {
                                has_candidate = true;
                            }
                        }
                    }
                    for block in &function.blocks {
                        if let T::InvokeNoNormal { psi_edge, call, .. } = &block.terminator {
                            record_call(
                                &mut edges,
                                &mut has_candidate,
                                target_vocabulary::CallSiteOwner::InvokeNoNormal(*psi_edge),
                                call,
                            );
                        } else if let T::ExternalCompletion {
                            binding:
                                target_vocabulary::ExternalCompletionBinding::Checked { callee, .. },
                            ..
                        } = &block.terminator
                            && let Some(callee_position) = lookup_position(*callee)
                        {
                            edges.push(ExtractedCallEdge::ExternalChecked { callee_position });
                        }
                        for (owner, call) in block.terminator.cleanup_calls() {
                            record_call(&mut edges, &mut has_candidate, *owner, call);
                        }
                    }
                    rows.push((has_candidate, edges));
                }
                rows
            },
        );
        let mut has_query_site = Vec::with_capacity(functions.len());
        let mut extracted_edges = Vec::with_capacity(functions.len());
        for part in extracted_parts {
            for (has_candidate, edges) in part {
                has_query_site.push(has_candidate);
                extracted_edges.push(edges);
            }
        }

        let mut context = Self {
            slabs: slabs.to_vec(),
            incoming: Vec::new(),
            external_entries: roots,
            reachable: vec![false; functions.len()],
            has_query_site,
            functions,
            unresolved_callable_ingress: false,
            callable_invocations,
        };
        let mut worklist = Vec::new();
        for &root in &context.external_entries {
            if let Some(position) = lookup_position(root)
                && !context.reachable[position]
            {
                context.reachable[position] = true;
                worklist.push(position);
            }
        }
        while let Some(position) = worklist.pop() {
            for edge in &extracted_edges[position] {
                match *edge {
                    ExtractedCallEdge::Direct {
                        callee_machine,
                        callee_position,
                        call,
                    } => {
                        context.incoming.push((callee_machine, position, call));
                        if let Some(target_position) = callee_position
                            && !context.reachable[target_position]
                        {
                            context.reachable[target_position] = true;
                            worklist.push(target_position);
                        }
                    }
                    ExtractedCallEdge::Callable { owner, call } => {
                        context.retain_call(
                            position,
                            owner,
                            call,
                            &machine_positions,
                            &mut worklist,
                        )?;
                    }
                    ExtractedCallEdge::ExternalChecked { callee_position } => {
                        if !context.reachable[callee_position] {
                            context.reachable[callee_position] = true;
                            worklist.push(callee_position);
                        }
                    }
                }
            }
        }
        context.incoming.sort_by_key(|(callee, _, _)| *callee);
        Ok(std::sync::Arc::new(context))
    }

    fn mark_reachable(
        &mut self,
        machine: MachineId,
        machine_positions: &[(MachineId, usize)],
        worklist: &mut Vec<usize>,
    ) {
        if let Ok(slot) = machine_positions.binary_search_by_key(&machine, |&(id, _)| id) {
            let position = machine_positions[slot].1;
            if !self.reachable[position] {
                self.reachable[position] = true;
                worklist.push(position);
            }
        }
    }

    fn retain_call(
        &mut self,
        caller: usize,
        owner: target_vocabulary::CallSiteOwner,
        call: &'program LegalizedScalarCall,
        machine_positions: &[(MachineId, usize)],
        worklist: &mut Vec<usize>,
    ) -> Result<(), SelectedInstructionError> {
        match call.target {
            target_vocabulary::NativeCallTarget::Machine(callee) => {
                self.incoming.push((callee, caller, call));
                self.mark_reachable(callee, machine_positions, worklist);
            }
            target_vocabulary::NativeCallTarget::Callable { callee, contract } => {
                use terminal_semantics::callable_values::{
                    CallableInvocationSite, CallableInvocationTarget,
                };
                let machine = self.functions[caller].machine;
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
                    self.incoming.push((*machine, caller, call));
                    self.mark_reachable(*machine, machine_positions, worklist);
                }
            }
        }
        Ok(())
    }
}

impl<'program> BackingAnalysis<'program> {
    pub(crate) fn with_index(
        index: std::sync::Arc<ForeignScalarBackingsIndex<'program>>,
        geometries: &'program crate::instruction_selection::native_geometry::FrozenNativeGeometries,
    ) -> Self {
        Self { index, geometries }
    }

    // An export may follow an arbitrary chain of caller-provided backings.
    // Resolve these queries while the caller graphs are still available.
    // Keep the result at its exact argument and width, including failures,
    // so selection still reports the first error in instruction order.
    pub(crate) fn proofs(
        &self,
        index: usize,
    ) -> Result<Vec<BackingProof>, SelectedInstructionError> {
        use target_vocabulary::StructuralArgumentDerivation;
        let source = self.functions[index];
        let (declarations, inputs) = source.native_layout_inputs();
        let geometry = self
            .geometries
            .get(declarations, inputs)
            .ok_or_else(SelectedInstructionError::custody)?;
        let function =
            crate::instruction_selection::native_geometry::NativeInput::new(source, &geometry);
        let mut proofs = Vec::new();
        let mut inspect = |argument: &target_vocabulary::TargetStructuralArgument,
                           semantic: Option<&StructuralArgument>| {
            let scalar = match &argument.derivation {
                StructuralArgumentDerivation::IndirectLoan(slots) if slots.last().is_some_and(|slot| slot.scalar_descriptor) =>
                    crate::instruction_selection::structural_inputs::structural_reference_input::scalar_storage_type(
                        argument.structural_type, &geometry,
                    ),
                StructuralArgumentDerivation::WholeBorrow if argument.shape.class == calling_conventions::ValueClass::BorrowedReference =>
                    borrowed_scalar_source(&function, semantic.map_or(argument.place, |source| source.place)),
                StructuralArgumentDerivation::WholeBorrow | StructuralArgumentDerivation::IndirectLoan(_)
                | StructuralArgumentDerivation::Owned | StructuralArgumentDerivation::InlineLoan
                | StructuralArgumentDerivation::PrimitiveLocal | StructuralArgumentDerivation::FixedByteView
                | StructuralArgumentDerivation::FixedElementView | StructuralArgumentDerivation::ByteOwnerView => None,
            };
            let Some(scalar) = scalar else { return };
            let width = argument.shape.byte_size;
            if terminal_semantics::reference_storage_export_byte_width(
                scalar,
                semantic.map_or(argument.access, |source| source.access),
            )
            .map(u32::from)
                == Some(width)
            {
                return;
            }
            let coordinate = semantic.cloned().unwrap_or_else(|| StructuralArgument {
                place: argument.place,
                path: argument.path.as_ref().into(),
                access: argument.access,
            });
            let result = self.matches(index, &coordinate, width);
            proofs.push(BackingProof {
                machine: source.machine,
                coordinate,
                width,
                result,
            });
        };
        let inspect_call = |call: &LegalizedScalarCall,
                            inspect: &mut dyn FnMut(
            &target_vocabulary::TargetStructuralArgument,
            Option<&StructuralArgument>,
        )| {
            for argument in call.arguments.iter() {
                if let LegalizedScalarArgument::Structural {
                    target, semantic, ..
                } = argument
                {
                    inspect(target, Some(semantic));
                }
            }
        };
        if let Some(body) = self.slabs.get(index) {
            for call in &body.cold_calls {
                inspect_call(call, &mut inspect);
            }
            for kind in &body.cold_structural {
                if let I::InstallStaticInterrupt { calls, .. } = kind {
                    for call in calls.iter() {
                        inspect_call(call, &mut inspect);
                    }
                }
            }
            for call in &body.cold_foreign_calls {
                for argument in call.structural_arguments.iter() {
                    inspect(argument, None);
                }
            }
        }
        for block in &source.blocks {
            for row in &block.instructions {
                if let I::Call(call) = &row.kind {
                    inspect_call(call, &mut inspect);
                } else if let I::InstallStaticInterrupt { calls, .. } = &row.kind {
                    for call in calls.iter() {
                        inspect_call(call, &mut inspect);
                    }
                } else if let I::NormalizedForeignCall(call) = &row.kind {
                    for argument in call.structural_arguments.iter() {
                        inspect(argument, None);
                    }
                }
            }
            if let T::InvokeNoNormal { call, .. } = &block.terminator {
                inspect_call(call, &mut inspect);
            }
            for (_, call) in block.terminator.cleanup_calls() {
                inspect_call(call, &mut inspect);
            }
        }
        Ok(proofs)
    }

    fn matches(
        &self,
        function: usize,
        source: &StructuralArgument,
        width: u32,
    ) -> Result<bool, SelectedInstructionError> {
        // An unreachable machine (e.g. a wrapper whose sole caller was inlined
        // away before selection) cannot execute at runtime unless an unresolved
        // indirect call could still enter it.
        if !self.reachable[function] {
            return Ok(!self.unresolved_callable_ingress);
        }
        let mut coordinates = vec![Coordinate {
            function,
            source: source.clone(),
            backing: false,
            next_in_bucket: EMPTY_SLOT,
        }];
        let mut coordinate_buckets = CoordinateBucketIndex::new(function, source.place);
        let mut reverse_edges: Vec<(usize, usize)> = Vec::new();
        let mut cursor = 0;
        while cursor < coordinates.len() {
            let function_index = coordinates[cursor].function;
            let function = self.functions[function_index];
            let (declarations, inputs) = function.native_layout_inputs();
            let geometry = self.geometries.get(declarations, inputs).ok_or_else(|| {
                SelectedInstructionError::custody_because(
                    "foreign backing query lost its prepared native geometry",
                )
            })?;
            use legalized_operations::native_geometry::{NativeBody, NativeFunction};
            let body = match self.slabs.get(function_index) {
                Some(slab) => NativeBody::from_slab(slab),
                None => NativeBody::new(function),
            };
            let function = &NativeFunction::with_body(body, &geometry);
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
                        || self
                            .external_entries
                            .binary_search(&function.machine)
                            .is_ok()
                    {
                        return Ok(false);
                    }
                    let start = self
                        .incoming
                        .partition_point(|(callee, _, _)| *callee < function.machine);
                    let end = start
                        + self.incoming[start..]
                            .partition_point(|(callee, _, _)| *callee == function.machine);
                    let calls = &self.incoming[start..end];
                    if calls.is_empty() {
                        return Ok(false);
                    }
                    for (_, caller, call) in calls {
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
                        let existing =
                            coordinate_buckets.find_exact(&coordinates, *caller, &source);
                        let dependency = if let Some(existing) = existing {
                            existing
                        } else {
                            // Reject growing projection paths on the same `(caller, place)` so
                            // recursive field-nesting cannot expand the BFS indefinitely.
                            if coordinate_buckets.has_strict_prefix(&coordinates, *caller, &source)
                            {
                                return Ok(false);
                            }
                            let dependency = coordinates.len();
                            let source_place = source.place;
                            coordinates.push(Coordinate {
                                function: *caller,
                                source,
                                backing: false,
                                next_in_bucket: EMPTY_SLOT,
                            });
                            coordinate_buckets.record(
                                &mut coordinates,
                                dependency,
                                *caller,
                                source_place,
                            );
                            dependency
                        };
                        reverse_edges.push((dependency, cursor));
                    }
                } else {
                    return Ok(false);
                }
            }
            cursor += 1;
        }
        // Propagate grounding backwards from concrete width-matched leaves; every
        // explored coordinate must be grounded so ungrounded cycles fail closed.
        let mut grounded = vec![false; coordinates.len()];
        let mut worklist = Vec::with_capacity(coordinates.len());
        for (position, coordinate) in coordinates.iter().enumerate() {
            if coordinate.backing {
                grounded[position] = true;
                worklist.push(position);
            }
        }
        if !reverse_edges.is_empty() && !worklist.is_empty() {
            reverse_edges.sort_unstable_by_key(|&(dependency, _)| dependency);
            while let Some(dependency) = worklist.pop() {
                let start = reverse_edges.partition_point(|&(dep, _)| dep < dependency);
                for &(_, dependent) in reverse_edges[start..]
                    .iter()
                    .take_while(|&&(dep, _)| dep == dependency)
                {
                    if !grounded[dependent] {
                        grounded[dependent] = true;
                        worklist.push(dependent);
                    }
                }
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

const COORDINATE_BUCKET_INLINE_THRESHOLD: usize = 16;

fn coordinate_bucket_hash(function_index: usize, place: semantic_vocabulary::PlaceId) -> usize {
    let combined = (function_index as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)
        ^ place.get().wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let mixed = combined.rotate_left(29).wrapping_mul(0x94D0_49BB_1331_11EB);
    (mixed ^ (mixed >> 32)) as usize
}

const EMPTY_SLOT: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct CoordinateBucket {
    function_index: usize,
    place_raw: u64,
    head: u32,
}

impl CoordinateBucket {
    const EMPTY: Self = Self {
        function_index: 0,
        place_raw: 0,
        head: EMPTY_SLOT,
    };
}

/// Groups explored BFS coordinates by `(function_index, place)` so exact and
/// prefix-cycle lookups scan only coordinates sharing the same caller and root
/// rather than the entire interprocedural queue.
struct CoordinateBucketIndex {
    slots: Vec<CoordinateBucket>, // Open-addressed power-of-two hash table (`head == EMPTY_SLOT` when empty); empty while inline.
    bucket_count: usize,
}

impl CoordinateBucketIndex {
    fn new(function_index: usize, place: semantic_vocabulary::PlaceId) -> Self {
        let _ = (function_index, place);
        Self {
            slots: Vec::new(),
            bucket_count: 0,
        }
    }

    fn record(
        &mut self,
        coordinates: &mut [Coordinate],
        coordinate_index: usize,
        function_index: usize,
        place: semantic_vocabulary::PlaceId,
    ) {
        if self.slots.is_empty() {
            if coordinates.len() <= COORDINATE_BUCKET_INLINE_THRESHOLD {
                return;
            }
            self.promote(coordinates);
            return;
        }
        self.link_entry(coordinates, coordinate_index, function_index, place);
    }

    fn promote(&mut self, coordinates: &mut [Coordinate]) {
        let capacity = coordinates
            .len()
            .saturating_mul(2)
            .max(COORDINATE_BUCKET_INLINE_THRESHOLD * 2)
            .next_power_of_two();
        self.slots = vec![CoordinateBucket::EMPTY; capacity];
        self.bucket_count = 0;
        for coordinate_index in 0..coordinates.len() {
            let function = coordinates[coordinate_index].function;
            let place = coordinates[coordinate_index].source.place;
            self.link_entry(coordinates, coordinate_index, function, place);
        }
    }

    fn rehash_buckets(&mut self, new_capacity: usize) {
        let mask = new_capacity - 1;
        let mut slots = vec![CoordinateBucket::EMPTY; new_capacity];
        for &bucket in &self.slots {
            if bucket.head == EMPTY_SLOT {
                continue;
            }
            let place = semantic_vocabulary::PlaceId::new(bucket.place_raw)
                .expect("occupied coordinate bucket holds non-zero PlaceId");
            let mut slot_position = coordinate_bucket_hash(bucket.function_index, place) & mask;
            while slots[slot_position].head != EMPTY_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = bucket;
        }
        self.slots = slots;
    }

    fn link_entry(
        &mut self,
        coordinates: &mut [Coordinate],
        coordinate_index: usize,
        function_index: usize,
        place: semantic_vocabulary::PlaceId,
    ) {
        let coord_slot =
            u32::try_from(coordinate_index).expect("coordinate index exceeded u32 limit");
        assert!(
            coord_slot != EMPTY_SLOT,
            "coordinate index exceeded u32 limit"
        );
        let place_raw = place.get();
        let mask = self.slots.len() - 1;
        let mut slot_position = coordinate_bucket_hash(function_index, place) & mask;
        loop {
            let entry = &mut self.slots[slot_position];
            if entry.head == EMPTY_SLOT {
                *entry = CoordinateBucket {
                    function_index,
                    place_raw,
                    head: coord_slot,
                };
                coordinates[coordinate_index].next_in_bucket = EMPTY_SLOT;
                self.bucket_count += 1;
                if self.bucket_count.saturating_mul(4) >= self.slots.len().saturating_mul(3) {
                    self.rehash_buckets(self.slots.len().saturating_mul(2));
                }
                return;
            }
            if entry.function_index == function_index && entry.place_raw == place_raw {
                let previous_head = entry.head;
                coordinates[coordinate_index].next_in_bucket = previous_head;
                entry.head = coord_slot;
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn bucket_head(&self, function_index: usize, place: semantic_vocabulary::PlaceId) -> u32 {
        let place_raw = place.get();
        let mask = self.slots.len() - 1;
        let mut slot_position = coordinate_bucket_hash(function_index, place) & mask;
        loop {
            let entry = self.slots[slot_position];
            if entry.head == EMPTY_SLOT {
                return EMPTY_SLOT;
            }
            if entry.function_index == function_index && entry.place_raw == place_raw {
                return entry.head;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn find_exact(
        &self,
        coordinates: &[Coordinate],
        function_index: usize,
        source: &terminal_psi::StructuralArgument,
    ) -> Option<usize> {
        if self.slots.is_empty() {
            return coordinates.iter().position(|previous| {
                previous.function == function_index
                    && terminal_semantics::same_descriptor_coordinate(&previous.source, source)
            });
        }
        let mut best: Option<usize> = None;
        let mut current = self.bucket_head(function_index, source.place);
        while current != EMPTY_SLOT {
            let coordinate_index = current as usize;
            let previous = &coordinates[coordinate_index];
            if terminal_semantics::same_descriptor_coordinate(&previous.source, source) {
                best = Some(best.map_or(coordinate_index, |prev| prev.min(coordinate_index)));
            }
            current = previous.next_in_bucket;
        }
        best
    }

    fn has_strict_prefix(
        &self,
        coordinates: &[Coordinate],
        function_index: usize,
        source: &terminal_psi::StructuralArgument,
    ) -> bool {
        if self.slots.is_empty() {
            return coordinates.iter().any(|previous| {
                previous.function == function_index
                    && previous.source.place == source.place
                    && source.path.len() > previous.source.path.len()
                    && source.path.starts_with(&previous.source.path)
            });
        }
        let mut current = self.bucket_head(function_index, source.place);
        while current != EMPTY_SLOT {
            let coordinate_index = current as usize;
            let previous = &coordinates[coordinate_index];
            if source.path.len() > previous.source.path.len()
                && source.path.starts_with(&previous.source.path)
            {
                return true;
            }
            current = previous.next_in_bucket;
        }
        false
    }
}

#[cfg(test)]
mod coordinate_bucket_tests {
    use super::{Coordinate, CoordinateBucketIndex, EMPTY_SLOT};

    fn arg(place_raw: u64, fields: &[u32]) -> terminal_psi::StructuralArgument {
        terminal_psi::StructuralArgument {
            place: semantic_vocabulary::PlaceId::new(place_raw).unwrap(),
            access: terminal_psi::StructuralAccess::Owned,
            path: fields
                .iter()
                .map(|&field| {
                    terminal_psi::StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(
                        field,
                    ))
                })
                .collect(),
        }
    }

    #[test]
    fn coordinate_bucket_index_finds_exact_and_prefix_entries_after_promotion() {
        let mut coordinates = vec![Coordinate {
            function: 0,
            source: arg(1, &[0]),
            backing: false,
            next_in_bucket: EMPTY_SLOT,
        }];
        let mut index = CoordinateBucketIndex::new(0, coordinates[0].source.place);
        for step in 1usize..=24 {
            let source = arg(step as u64 + 1, &[1]);
            let place = source.place;
            let bucket_index = coordinates.len();
            coordinates.push(Coordinate {
                function: step % 4,
                source,
                backing: false,
                next_in_bucket: EMPTY_SLOT,
            });
            index.record(&mut coordinates, bucket_index, step % 4, place);
        }
        assert!(!index.slots.is_empty());
        assert_eq!(index.find_exact(&coordinates, 0, &arg(1, &[0])), Some(0));
        assert_eq!(index.find_exact(&coordinates, 1, &arg(2, &[1])), Some(1));
        assert_eq!(index.find_exact(&coordinates, 2, &arg(2, &[1])), None);
        assert!(index.has_strict_prefix(&coordinates, 0, &arg(1, &[0, 2])));
        assert!(!index.has_strict_prefix(&coordinates, 0, &arg(1, &[0])));
        assert!(!index.has_strict_prefix(&coordinates, 1, &arg(1, &[0, 2])));
    }

    fn u64_and_u32_declarations() -> Vec<terminal_psi::StructuralTypeDeclaration> {
        use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralTypeId};
        use terminal_psi::{
            StructuralMultiplicity, StructuralTypeDeclaration, StructuralTypeShape,
            TerminalIdentityIndex,
        };
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let u32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        [
            StructuralTypeShape::PrimitiveScalar(u64_ty),
            StructuralTypeShape::PrimitiveScalar(u32_ty),
        ]
        .into_iter()
        .enumerate()
        .map(|(index, shape)| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(index as u64 + 1).unwrap(),
            identity: TerminalIdentityIndex(index as u32 + 1),
            shape,
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
        })
        .collect()
    }

    fn call_helper_instruction(
        callee: semantic_vocabulary::MachineId,
        argument_place: semantic_vocabulary::PlaceId,
        argument_type: semantic_vocabulary::StructuralTypeId,
        argument_byte_size: u32,
    ) -> legalized_operations::LegalizedScalarInstruction {
        use calling_conventions::{CallSignature, CallingPolicy, ValueShape};
        use legalized_operations::{
            LegalizedScalarArgument, LegalizedScalarCall, LegalizedScalarInstruction,
            LegalizedScalarInstructionKind,
        };
        use semantic_vocabulary::OperationId;
        use target_vocabulary::{
            NativeCallTarget, TargetStructuralArgument, TargetStructuralArgumentSource,
        };
        use terminal_psi::{StructuralAccess, StructuralArgument};
        let call_plan = calling_conventions::evaluate_call_plan(
            CallingPolicy::SystemVAMD64,
            &CallSignature {
                parameters: vec![ValueShape::integer(8, 8)],
                result: None,
            },
        )
        .unwrap();
        let destination = call_plan.parameters[0].clone();
        LegalizedScalarInstruction {
            operation: OperationId::new(1).unwrap(),
            kind: LegalizedScalarInstructionKind::Call(std::sync::Arc::new(LegalizedScalarCall {
                suspension_crossing: None,
                descriptor_origins: std::sync::Arc::from([]),
                access_bindings: std::sync::Arc::from([]),
                source: target_vocabulary::NativeCallOrigin::Authored,
                target: NativeCallTarget::Machine(callee),
                call_plan,
                arguments: vec![LegalizedScalarArgument::Structural {
                    semantic: StructuralArgument::whole(
                        argument_place,
                        StructuralAccess::SharedBorrow,
                    ),
                    target: TargetStructuralArgument {
                        derivation: target_vocabulary::StructuralArgumentDerivation::WholeBorrow,
                        opened_referent: None,
                        place: argument_place,
                        access: StructuralAccess::SharedBorrow,
                        path: Vec::new().into(),
                        root_structural_type: argument_type,
                        structural_type: argument_type,
                        shape: ValueShape::borrowed_reference(
                            argument_byte_size,
                            argument_byte_size as u16,
                        ),
                        source_byte_offset: 0,
                        fixed_array_length: None,
                        element_stride: None,
                        indices: Vec::new().into(),
                        source: TargetStructuralArgumentSource::StructuralHome {
                            psi_operation: OperationId::new(2).unwrap(),
                        },
                        destination,
                    },
                    indices: std::sync::Arc::from([]),
                }]
                .into(),
                result_placement: None,
                structural_result: None,
                claim_transfers: std::sync::Arc::from([]),
                requirement_obligations: std::sync::Arc::from([]),
                crash_continuations: std::sync::Arc::from([]),
            })),
            result: None,
            work: Vec::new().into(),
            effect: operation_evidence::provenance::EffectLink {
                input: 1,
                output: 2,
            },
            ownership: Vec::new().into(),
        }
    }

    fn simple_function(
        machine: semantic_vocabulary::MachineId,
        declarations: &[terminal_psi::StructuralTypeDeclaration],
        parameter_type: Option<semantic_vocabulary::StructuralTypeId>,
        local_type: Option<semantic_vocabulary::StructuralTypeId>,
        instructions: Vec<legalized_operations::LegalizedScalarInstruction>,
    ) -> legalized_operations::LegalizedScalarFunction {
        use calling_conventions::{CallSignature, CallingPolicy, ValueShape};
        use legalized_operations::{
            LegalizedScalarBlock, LegalizedScalarFunction, LegalizedScalarReturn,
            LegalizedScalarReturnValue, LegalizedScalarTerminator, LegalizedStructuralContract,
        };
        use semantic_vocabulary::{BlockId, EdgeId, OperationId, PlaceId, StructuralPlaceKind};
        use target_vocabulary::{LegalizedCallUnitParameter, TargetStructuralParameter};
        use terminal_psi::{
            StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration,
            StructuralPlaceDeclaration,
        };
        let call_plan = calling_conventions::evaluate_call_plan(
            CallingPolicy::SystemVAMD64,
            &CallSignature {
                parameters: if parameter_type.is_some() {
                    vec![ValueShape::integer(8, 8)]
                } else {
                    Vec::new()
                },
                result: None,
            },
        )
        .unwrap();
        let mut parameters = Vec::new();
        let mut structural_places = Vec::new();
        if let Some(ty) = parameter_type {
            let place = PlaceId::new(1).unwrap();
            parameters.push(LegalizedCallUnitParameter {
                semantic: StructuralParameterDeclaration {
                    position: 0,
                    place,
                    structural_type: ty,
                    access: StructuralAccess::SharedBorrow,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                },
                target: TargetStructuralParameter {
                    place,
                    structural_type: ty,
                    access: StructuralAccess::SharedBorrow,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    projected_qualifications: Vec::new().into(),
                    shape: ValueShape::borrowed_reference(8, 8),
                    placement: call_plan.parameters[0].clone(),
                },
            });
            structural_places.push(StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            });
        }
        if let Some(ty) = local_type {
            let place = PlaceId::new(2).unwrap();
            structural_places.push(StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: OperationId::new(2).unwrap(),
                    structural_type: ty,
                },
            });
        }
        let mut block_instructions = Vec::new();
        if let Some(ty) = local_type {
            block_instructions.push(legalized_operations::LegalizedScalarInstruction {
                operation: OperationId::new(2).unwrap(),
                kind: legalized_operations::LegalizedScalarInstructionKind::EstablishZeroedStructural {
                    result: terminal_psi::StructuralOperationResult {
                        place: PlaceId::new(2).unwrap(),
                        structural_type: ty,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    },
                    shape: ValueShape::integer(8, 8),
                },
                result: None,
work: Vec::new().into(),
                effect: operation_evidence::provenance::EffectLink {
                    input: 0,
                    output: 1,
                },
ownership: Vec::new().into(),
            });
        }
        block_instructions.extend(instructions);
        LegalizedScalarFunction {
            machine,
            attachment: None,
            provenance: Default::default(),
            call_plan,
            parameters: Vec::new(),
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: declarations.to_vec().into(),
                parameters: parameters.into(),
                structural_places: structural_places.into(),
                entry_claims: std::sync::Arc::from([]),
                block_entry_claims: std::sync::Arc::from([]),
                published_service_ceiling: std::sync::Arc::from([]),
            }),
            entry_block: BlockId::new(1).unwrap(),
            blocks: vec![LegalizedScalarBlock {
                id: BlockId::new(1).unwrap(),
                parameters: Vec::new(),
                structural_parameters: std::sync::Arc::from([]),
                instructions: block_instructions,
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    value: LegalizedScalarReturnValue::Unit,
                    work: Vec::new().into(),
                    effect: operation_evidence::provenance::EffectLink {
                        input: 2,
                        output: 3,
                    },
                    ownership: Vec::new().into(),
                }),
            }],
        }
    }

    #[test]
    fn unreachable_dead_caller_after_inlining_does_not_poison_backing_width() {
        use super::{BackingAnalysis, ForeignScalarBackingsIndex};
        use legalized_operations::LegalizedOperationPlan;
        use optimization_core::OptimizationUnitIdentity;
        use semantic_vocabulary::{MachineId, PlaceId, StructuralTypeId, WorkScheduleIdentity};
        use terminal_psi::{
            SemanticFingerprint, StructuralAccess, StructuralArgument, TerminalPsiIdentity,
            VocabularyMarker,
        };

        let target = target::TargetProfile::LinuxX64.native_target();
        let declarations = u64_and_u32_declarations();
        let u64_id = StructuralTypeId::new(1).unwrap();
        let u32_id = StructuralTypeId::new(2).unwrap();
        let entry_id = MachineId::new(1).unwrap();
        let dead_wrapper_id = MachineId::new(2).unwrap();
        let helper_id = MachineId::new(3).unwrap();
        let callback_id = MachineId::new(4).unwrap();

        let make_plan = |entry_arg_type: StructuralTypeId, entry_arg_size: u32| {
            LegalizedOperationPlan {
                execution: None,
                publication: Default::default(),
                borrowed_storage_layouts: Default::default(),
                proved_value_ranges: Default::default(),
                psi: TerminalPsiIdentity {
                    vocabulary_marker: VocabularyMarker::CURRENT,
                    program_fingerprint: SemanticFingerprint::from_bytes([0; 32]),
                },
                optimization_unit: OptimizationUnitIdentity::from_canonical_bytes(
                    b"foreign-scalar-backings reachability test",
                ),
                work_schedule: WorkScheduleIdentity::new(1).unwrap(),
                target,
                profile: None,
                entry: entry_id,
                scalar_functions: vec![
                    simple_function(
                        entry_id,
                        &declarations,
                        None,
                        Some(entry_arg_type),
                        vec![call_helper_instruction(
                            helper_id,
                            PlaceId::new(2).unwrap(),
                            entry_arg_type,
                            entry_arg_size,
                        )],
                    ),
                    // Dead post-inlining wrapper with no callers, forwarding its own parameter.
                    simple_function(
                        dead_wrapper_id,
                        &declarations,
                        Some(u64_id),
                        None,
                        vec![call_helper_instruction(
                            helper_id,
                            PlaceId::new(1).unwrap(),
                            u64_id,
                            8,
                        )],
                    ),
                    // Reachable helper receiving `@u64` from `entry` (and dead `dead_wrapper`).
                    simple_function(helper_id, &declarations, Some(u64_id), None, Vec::new()),
                    // External callback entry taking its own `@u64` parameter directly.
                    simple_function(callback_id, &declarations, Some(u64_id), None, Vec::new()),
                ],
                invariant_scalar_parameters: Default::default(),
                installation_operations: Vec::new(),
                function_abis: std::sync::Arc::from([]),
                place_facts: Default::default(),
                inlined_origins: Default::default(),
            }
        };

        let callable_invocations =
            terminal_semantics::callable_values::ReachableCallableInvocations {
                roots: Vec::new(),
                reached_machines: Vec::new(),
                invocations: Vec::new(),
                inputs: Vec::new(),
            };
        let parameter_argument =
            StructuralArgument::whole(PlaceId::new(1).unwrap(), StructuralAccess::SharedBorrow);

        // 1. Entry passes `u64` (8 bytes); dead wrapper is ignored so helper matches 8 bytes,
        //    while external callback entry fails closed.
        let plan_ok = make_plan(u64_id, 8);
        let geometries_ok =
            crate::instruction_selection::native_geometry::FrozenNativeGeometries::new(
                plan_ok
                    .scalar_functions
                    .iter()
                    .map(|f| f.native_layout_inputs()),
                target,
            )
            .unwrap();
        let index_ok = ForeignScalarBackingsIndex::new_in::<
            legalized_operations::function_ranges::SingleRange,
        >(
            &plan_ok,
            plan_ok.scalar_functions.iter().collect(),
            &[],
            &callable_invocations,
            &[entry_id, callback_id],
        )
        .unwrap();
        let backings_ok = BackingAnalysis::with_index(index_ok, &geometries_ok);
        assert!(backings_ok.matches(2, &parameter_argument, 8).unwrap());
        assert!(!backings_ok.matches(3, &parameter_argument, 8).unwrap());
        let check_slab = |plan: &LegalizedOperationPlan, expected: bool| {
            let bodies: Vec<_> = plan
                .scalar_functions
                .iter()
                .map(legalized_operations::LegalizedSlab::from_function)
                .collect();
            let index = ForeignScalarBackingsIndex::new_in::<crate::SingleRange>(
                plan,
                bodies.iter().map(|body| body.header()).collect(),
                &bodies.iter().collect::<Vec<_>>(),
                &callable_invocations,
                &[entry_id, callback_id],
            )
            .unwrap();
            let layouts = legalized_operations::native_geometry::FrozenNativeGeometries::new(
                bodies
                    .iter()
                    .map(|body| body.header().native_layout_inputs()),
                target,
            )
            .unwrap();
            let analysis = BackingAnalysis::with_index(index, &layouts);
            assert_eq!(
                analysis.matches(2, &parameter_argument, 8).unwrap(),
                expected
            );
            assert!(!analysis.matches(3, &parameter_argument, 8).unwrap());
        };
        check_slab(&plan_ok, true);
        let proof = [super::BackingProof {
            machine: helper_id,
            coordinate: parameter_argument.clone(),
            width: 8,
            result: backings_ok.matches(2, &parameter_argument, 8),
        }];
        let closed = super::ForeignScalarBackings(&proof);
        let native = |index: usize, argument: &StructuralArgument, width| {
            let source = &plan_ok.scalar_functions[index];
            let (types, inputs) = source.native_layout_inputs();
            closed.matches(
                &crate::instruction_selection::native_geometry::NativeInput::new(
                    source,
                    &geometries_ok.get(types, inputs).unwrap(),
                ),
                argument,
                width,
            )
        };
        assert!(native(2, &parameter_argument, 8).unwrap());
        assert!(native(2, &parameter_argument, 4).is_err());
        assert!(native(3, &parameter_argument, 8).is_err());
        assert!(native(2, &arg(1, &[1]), 8).is_err());

        // 2. Entry passes `u32` (4 bytes) to helper expecting 8 bytes -> must still fail closed.
        let plan_bad = make_plan(u32_id, 4);
        check_slab(&plan_bad, false);
        let geometries_bad =
            crate::instruction_selection::native_geometry::FrozenNativeGeometries::new(
                plan_bad
                    .scalar_functions
                    .iter()
                    .map(|f| f.native_layout_inputs()),
                target,
            )
            .unwrap();
        let index_bad = ForeignScalarBackingsIndex::new_in::<
            legalized_operations::function_ranges::SingleRange,
        >(
            &plan_bad,
            plan_bad.scalar_functions.iter().collect(),
            &[],
            &callable_invocations,
            &[entry_id, callback_id],
        )
        .unwrap();
        let backings_bad = BackingAnalysis::with_index(index_bad, &geometries_bad);
        assert!(!backings_bad.matches(2, &parameter_argument, 8).unwrap());
    }
}
