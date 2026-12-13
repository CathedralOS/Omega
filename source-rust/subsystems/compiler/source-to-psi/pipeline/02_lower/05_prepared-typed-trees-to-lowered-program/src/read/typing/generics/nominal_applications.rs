//! Calls compare complete source applications under their own const tuple.
//! The generic body keeps its original symbolic inputs and storage geometry.
use crate::read::refuse_at;

use crate::body::ValueType;
use crate::read::Program;
use crate::source_state::type_identity::NormalizedTypeIdentity;
use crate::source_state::types::TypeReferenceHandle;
use crate::source_state::{SourceTypeApplication, SourceTypeScope};
use std::sync::Arc;
use symbols::SymbolHandle;
use terminal_psi::generic_calls::CallTypePosition;

impl Program<'_> {
    pub(in crate::read) fn nominal_argument_identity(
        &self,
        actual: Option<ValueType>,
        expected: ValueType,
        const_sources: &[(SymbolHandle, TypeReferenceHandle)],
    ) -> Option<(NormalizedTypeIdentity, NormalizedTypeIdentity)> {
        let (Some(ValueType::Record(actual, aq, ar)), ValueType::Record(expected, eq, er)) =
            (actual, expected)
        else {
            return None;
        };
        if aq != eq || ar != er {
            return None;
        }
        let actual_row = self.records.get(actual)?;
        let expected_row = self.records.get(expected)?;
        let actual_app = self.record_sources.get(actual)?.application.as_ref()?;
        let expected_app = self.record_sources.get(expected)?.application.as_ref()?;
        let unwrap_slice_reference = |app: &SourceTypeApplication| {
            if let TypeReferenceNode::Reference { referee, .. } = self
                .typed
                .type_reference_table
                .type_reference(app.reference)
            {
                SourceTypeApplication {
                    reference: *referee,
                    ..app.clone()
                }
            } else {
                app.clone()
            }
        };
        let (actual_app, expected_base) = match (&actual_row.shape, &expected_row.shape) {
            (
                crate::StorageShape::ElementView {
                    access: Some(_), ..
                },
                crate::StorageShape::ElementView { access: None, .. },
            ) => (unwrap_slice_reference(actual_app), expected_app.clone()),
            (
                crate::StorageShape::ElementView { access: None, .. },
                crate::StorageShape::ElementView {
                    access: Some(_), ..
                },
            ) => (actual_app.clone(), unwrap_slice_reference(expected_app)),
            _ => (actual_app.clone(), expected_app.clone()),
        };
        let expected = SourceTypeApplication {
            scope: Arc::new(SourceTypeScope {
                parent: Some(expected_base.scope.clone()),
                substitutions: const_sources.to_vec(),
                rigid_parameters: Vec::new(),
            }),
            ..expected_base
        };
        let a = actual_app.type_identity(self.typed);
        let e = expected.type_identity(self.typed);
        if !a.is_valid() || !e.is_valid() {
            return None;
        }
        Some((a, e))
    }
}

use crate::body::{CallTarget, Expression, ExpressionKind};
use crate::source_state::types::{FixedArrayLength, TypeConstraintNode, TypeReferenceNode};
use crate::{SourceOrigin, Unserved, refuse};
use semantic_vocabulary::{MachineId, ScalarTerm, StructuralTypeId, ValueId};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason, RefusalSite};

fn identity(machine: MachineId, detail: impl Into<String>) -> Refusal {
    identity_at(machine, Construct::Machine, detail)
}

fn identity_at(machine: MachineId, concerns: Construct, detail: impl Into<String>) -> Refusal {
    Refusal {
        reason: RefusalReason::ForeignIdentity,
        site: RefusalSite::Machine(machine, concerns),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

const VISITED_TYPE_IDENTITIES_INLINE_LIMIT: usize = 16;

enum VisitedTypeIdentities {
    Inline(Vec<NormalizedTypeIdentity>),
    Table {
        slots: Box<[Option<NormalizedTypeIdentity>]>,
        occupied: usize,
    },
}

impl VisitedTypeIdentities {
    fn new() -> Self {
        Self::Inline(Vec::new())
    }

    fn identity_hash(identity: NormalizedTypeIdentity) -> usize {
        let raw = identity
            .storage_index()
            .map_or(0u64, |slot| slot as u64 + 1);
        let mixed = raw.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9) as usize
    }

    fn insert(&mut self, identity: NormalizedTypeIdentity) -> bool {
        match self {
            Self::Inline(entries) => {
                if entries.contains(&identity) {
                    return false;
                }
                if entries.len() < VISITED_TYPE_IDENTITIES_INLINE_LIMIT {
                    entries.push(identity);
                    return true;
                }
                let mut slots =
                    vec![None; VISITED_TYPE_IDENTITIES_INLINE_LIMIT * 4].into_boxed_slice();
                let mut occupied = 0usize;
                for existing in entries.drain(..) {
                    if Self::insert_into_slots(&mut slots, existing) {
                        occupied += 1;
                    }
                }
                let inserted = Self::insert_into_slots(&mut slots, identity);
                if inserted {
                    occupied += 1;
                }
                *self = Self::Table { slots, occupied };
                inserted
            }
            Self::Table { slots, occupied } => {
                if (*occupied + 1) * 10 >= slots.len() * 7 {
                    let mut grown = vec![None; slots.len() * 2].into_boxed_slice();
                    for existing in slots.iter().flatten().copied() {
                        Self::insert_into_slots(&mut grown, existing);
                    }
                    *slots = grown;
                }
                let inserted = Self::insert_into_slots(slots, identity);
                if inserted {
                    *occupied += 1;
                }
                inserted
            }
        }
    }

    fn insert_into_slots(
        slots: &mut [Option<NormalizedTypeIdentity>],
        identity: NormalizedTypeIdentity,
    ) -> bool {
        let mask = slots.len() - 1;
        let mut slot_index = Self::identity_hash(identity) & mask;
        loop {
            match slots[slot_index] {
                None => {
                    slots[slot_index] = Some(identity);
                    return true;
                }
                Some(existing) if existing == identity => return false,
                Some(_) => slot_index = (slot_index + 1) & mask,
            }
        }
    }
}

pub(in crate::read) struct NominalTypeSource {
    callee: MachineId,
    position: CallTypePosition,
    actual: StructuralTypeId,
    expected: StructuralTypeId,
    actual_constructor: StructuralTypeId,
    expected_constructor: StructuralTypeId,
    actual_application: NormalizedTypeIdentity,
    expected_application: NormalizedTypeIdentity,
    const_arguments: Vec<(ValueId, ScalarTerm)>,
    pub(in crate::read) same_family_transport: bool,
}

pub(in crate::read) struct NominalCallSource {
    pub caller: MachineId,
    pub source: SourceOrigin,
    pub types: Vec<NominalTypeSource>,
}

impl Program<'_> {
    fn nominal_constructor(&self, mut ty: StructuralTypeId) -> Option<StructuralTypeId> {
        let mut remaining = self.records.len();
        while remaining != 0 {
            remaining -= 1;
            if self
                .data_declaration(self.record_sources.get(ty)?.declaration)
                .is_some()
            {
                return Some(ty);
            }
            ty = match self.records.get(ty)?.shape {
                crate::StorageShape::Reference {
                    referent: child, ..
                }
                | crate::StorageShape::ElementView { element: child, .. }
                | crate::StorageShape::FixedArray { element: child, .. } => child,
                _ => return None,
            };
        }
        None
    }

    /// Collect the const inputs read by this type occurrence. Identity still
    /// comes from the canonical normalizer, including domains and unused indices.
    fn nominal_const_inputs(
        &self,
        source: &SourceTypeApplication,
        callee: MachineId,
    ) -> Option<Vec<ConstInput>> {
        let inputs = self.machine_context(callee).map(|row| &row.const_scope)?;
        let mut pending = vec![(source.reference, source.scope.clone())];
        let mut used = Vec::new();
        let mut visited = VisitedTypeIdentities::new();
        while let Some((reference, scope)) = pending.pop() {
            let supplied = scope.supplied_type_reference(self.typed, reference).ok()?;
            let identity = supplied.type_identity(self.typed);
            if !identity.is_valid() {
                continue;
            }
            if !visited.insert(identity) {
                continue;
            }
            let scope = supplied.scope;
            let mut child = |reference| pending.push((reference, scope.clone()));
            match self
                .typed
                .type_reference_table
                .type_reference(supplied.reference)
            {
                TypeReferenceNode::Named { symbol, .. } => {
                    if let Some(input) = inputs.iter().find(|input| input.symbol == *symbol) {
                        used.push(ConstInput {
                            symbol: input.symbol,
                            value: input.value,
                        });
                    }
                }
                TypeReferenceNode::Reference { referee, .. } => child(*referee),
                TypeReferenceNode::Slice { element_type } => child(*element_type),
                TypeReferenceNode::FixedArray {
                    element_type,
                    length,
                } => {
                    child(*element_type);
                    match length {
                        FixedArrayLength::Expression(reference) => child(*reference),
                        FixedArrayLength::ConstParameter { symbol, .. } => {
                            if let Some(input) = inputs.iter().find(|input| input.symbol == *symbol)
                            {
                                used.push(ConstInput {
                                    symbol: input.symbol,
                                    value: input.value,
                                });
                            }
                        }
                        FixedArrayLength::Literal(_) => {}
                        FixedArrayLength::ConstCall { .. } => return None,
                    }
                }
                TypeReferenceNode::Generic { arguments, .. } => {
                    for argument in self
                        .typed
                        .type_reference_table
                        .type_reference_handles(*arguments)
                    {
                        child(*argument);
                    }
                }
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => {
                    child(*base_type);
                    for constraint in self
                        .typed
                        .type_reference_table
                        .constraint_span(*constraints)?
                    {
                        if let TypeConstraintNode::Domain(domain) = constraint {
                            for argument in &domain.arguments {
                                child(*argument);
                            }
                        }
                    }
                }
                TypeReferenceNode::ConstExpression(expression) => {
                    let mut expr_stack = vec![*expression];
                    while let Some(expr) = expr_stack.pop() {
                        match self.typed.expression_table.expression(expr) {
                            crate::source_state::expression::ExpressionNode::Integer(_)
                            | crate::source_state::expression::ExpressionNode::Boolean(_) => {}
                            crate::source_state::expression::ExpressionNode::Name(path) => {
                                let symbol = path.resolved_symbol()?;
                                if let Some(input) =
                                    inputs.iter().find(|input| input.symbol == symbol)
                                {
                                    used.push(ConstInput {
                                        symbol: input.symbol,
                                        value: input.value,
                                    });
                                } else if self.typed.const_declaration_by_symbol(symbol).is_none() {
                                    return None;
                                }
                            }
                            crate::source_state::expression::ExpressionNode::Binary(binary)
                                if matches!(
                                    binary.operator,
                                    crate::source_state::expression::BinaryOperator::Add
                                        | crate::source_state::expression::BinaryOperator::Subtract
                                        | crate::source_state::expression::BinaryOperator::Multiply
                                ) =>
                            {
                                expr_stack.push(binary.left);
                                expr_stack.push(binary.right);
                            }
                            _ => return None,
                        }
                    }
                }
                TypeReferenceNode::Unit => {}
                TypeReferenceNode::Callable { .. } => return None,
            }
        }
        if used.len() > 1 {
            if !used.is_sorted_by_key(|input| input.value) {
                used.sort_unstable_by_key(|input| input.value);
            }
            used.dedup_by_key(|input| input.value);
        }
        Some(used)
    }

    /// Read the declared storage at this invocation’s actual consts. Argument
    /// formation and result construction both need the caller’s element and
    /// invariant identities, while the call receipt retains the callee’s declaration.
    pub(in crate::read) fn instantiated_call_type(
        &mut self,
        caller: MachineId,
        callee: &CallTarget,
        declared: ValueType,
        const_sources: &[(SymbolHandle, TypeReferenceHandle)],
    ) -> Checked<Option<ValueType>> {
        let (CallTarget::Machine(callee), ValueType::Record(storage, qualification, regions)) =
            (callee, declared)
        else {
            return Ok(None);
        };
        // Array extent equations and rigid type parameters already have their
        // own call correspondence. Only an applied data constructor introduces
        // a nominal element whose representation must be read in the caller.
        let Some(constructor) = self.nominal_constructor(storage) else {
            return Ok(None);
        };
        let Some(constructor_source) = self
            .record_sources
            .get(constructor)
            .and_then(|row| row.application.as_ref())
        else {
            return Ok(None);
        };
        if !self
            .nominal_const_inputs(constructor_source, *callee)
            .is_some_and(|inputs| !inputs.is_empty())
        {
            return Ok(None);
        }
        let Some(source) = self
            .record_sources
            .get(storage)
            .filter(|row| {
                row.constant_input_owner
                    .is_none_or(|owner| owner == *callee)
            })
            .and_then(|row| row.application.as_ref())
            .cloned()
        else {
            return Ok(None);
        };
        let mut rigid_parameters = Vec::new();
        let mut frame = Some(self.source_scope.as_ref());
        while let Some(current) = frame {
            rigid_parameters.extend_from_slice(&current.rigid_parameters);
            frame = current.parent.as_deref();
        }
        let scope = Arc::new(SourceTypeScope {
            parent: Some(source.scope),
            substitutions: const_sources.to_vec(),
            rigid_parameters,
        });
        let saved = std::mem::replace(&mut self.source_scope, scope);
        let result = self.value_type(caller, source.reference);
        self.source_scope = saved;
        let ValueType::Record(storage, ..) = result? else {
            return Err(identity(
                caller,
                "instantiated call type has no structural storage",
            ));
        };
        Ok(Some(ValueType::Record(storage, qualification, regions)))
    }

    pub(in crate::read) fn nominal_call_type(
        &self,
        caller: MachineId,
        callee: &CallTarget,
        position: CallTypePosition,
        actual: Option<ValueType>,
        expected: ValueType,
        values: &[Expression],
        const_sources: &[(SymbolHandle, TypeReferenceHandle)],
        slots: &[crate::read::Slot],
    ) -> Checked<Option<NominalTypeSource>> {
        let CallTarget::Machine(callee) = callee else {
            return Ok(None);
        };
        let (Some(ValueType::Record(actual_type, ..)), ValueType::Record(expected_type, ..)) =
            (actual, expected)
        else {
            return Ok(None);
        };
        let (Some(actual_constructor), Some(expected_constructor)) = (
            self.nominal_constructor(actual_type),
            self.nominal_constructor(expected_type),
        ) else {
            return Ok(None);
        };
        // Array lengths are checked as geometry at the call. Only inputs of the
        // data constructor need a nominal correspondence, including phantom indices.
        let Some(expected_source) = self
            .record_sources
            .get(expected_constructor)
            .and_then(|source| source.application.as_ref())
        else {
            return Ok(None);
        };
        let Some(used) = self.nominal_const_inputs(expected_source, *callee) else {
            if !values.is_empty() {
                return Err(refuse_at(
                    caller,
                    Unserved::Call("nominal type has no complete const-input account"),
                ));
            }
            return Ok(None);
        };
        if used.is_empty() {
            return Ok(None);
        }
        let Some((actual_application, expected_application)) =
            self.nominal_argument_identity(actual, expected, const_sources)
        else {
            return Ok(None);
        };
        let symbol = self
            .symbols
            .get(*callee)
            .and_then(|symbol| self.typed.machine_by_symbol(*symbol));
        let Some(symbol) = symbol else {
            return Ok(None);
        };
        let parameters = self.generic_parameters(*callee, symbol)?;
        let parameters = parameters
            .iter()
            .filter(|parameter| {
                matches!(
                    parameter.kind,
                    crate::source_state::data::TypeParameterKind::Const { .. }
                        | crate::source_state::data::TypeParameterKind::Value { .. }
                ) && self.record_parameter(parameter.symbol).is_none()
            })
            .collect::<Vec<_>>();
        let mut const_arguments = Vec::with_capacity(used.len());
        for input in used {
            let position = parameters
                .iter()
                .position(|parameter| parameter.symbol == input.symbol);
            let Some(value) = position.and_then(|position| values.get(position)) else {
                return Ok(None);
            };
            let scalar_type = value
                .result
                .and_then(ValueType::scalar)
                .ok_or_else(|| identity(caller, "nominal index lost its scalar type"))?;
            let term = match value.kind {
                ExpressionKind::Slot(slot) => {
                    let Some(slot) = slots.get(slot) else {
                        return Ok(None);
                    };
                    let Some(input) = self
                        .machine_context(caller)
                        .map(|row| &row.const_scope)
                        .and_then(|inputs| {
                            inputs
                                .iter()
                                .find(|input| input.owner == caller && input.symbol == slot.symbol)
                        })
                    else {
                        return Ok(None);
                    };
                    ScalarTerm::value(input.value, input.scalar_type)
                }
                ExpressionKind::Integer(value) => {
                    let semantic_vocabulary::ScalarType::Integer(scalar_type) = scalar_type else {
                        return Err(identity(
                            caller,
                            "nominal integer index changed its carrier",
                        ));
                    };
                    ScalarTerm::Integer { value, scalar_type }
                }
                ExpressionKind::Boolean(value) => ScalarTerm::Boolean(value),
                _ => return Ok(None),
            };
            const_arguments.push((input.value, term));
        }
        Ok(Some(NominalTypeSource {
            callee: *callee,
            position,
            actual: actual_type,
            expected: expected_type,
            actual_constructor,
            expected_constructor,
            actual_application,
            expected_application,
            const_arguments,
            same_family_transport: false,
        }))
    }
}

struct ConstInput {
    symbol: SymbolHandle,
    value: ValueId,
}

fn source_key(
    machine: MachineId,
    node: crate::source_state::SourceNode,
) -> (MachineId, u8, u32, u32) {
    match node {
        crate::source_state::SourceNode::Expression(handle) => {
            (machine, 0, handle.generation(), handle.arena_index())
        }
        crate::source_state::SourceNode::Statement(handle) => {
            (machine, 1, handle.generation(), handle.arena_index())
        }
    }
}

impl Program<'_> {
    #[allow(clippy::too_many_arguments)]
    fn publish_nominal_call_inputs(
        &self,
        machine: MachineId,
        member: MachineId,
        site: terminal_psi::CallSite,
        callee_id: MachineId,
        types: &[NominalTypeSource],
        forwarded: &crate::components::ForwardedConsts,
        frame_types: &crate::components::FoldedFrameTypes,
        module: &terminal_psi::TerminalModule,
        identities: &mut terminal_psi::TerminalIdentityTableBuilder,
        result: &mut Vec<terminal_psi::generic_calls::NominalCallType>,
    ) -> Checked<()> {
        use terminal_psi::generic_calls::{NominalCallType, NominalConstArgument};
        let fault = |detail| identity_at(machine, site.into(), detail);
        for input in types {
            if input.callee != callee_id {
                continue;
            }
            let callee = module
                .machine(callee_id)
                .ok_or_else(|| fault("nominal call lost its exact callee"))?;
            let actual_type = frame_types.type_in_frame(machine, member, input.actual);
            let actual_constructor_id =
                frame_types.type_in_frame(machine, member, input.actual_constructor);
            let actual_constructor = module
                .structural_type(actual_constructor_id)
                .ok_or_else(|| fault("nominal call lost its actual constructor"))?;
            let expected_constructor = module
                .structural_type(input.expected_constructor)
                .ok_or_else(|| fault("nominal call lost its formal constructor"))?;
            if actual_constructor.declaration_identity.is_absent()
                || actual_constructor.declaration_identity
                    != expected_constructor.declaration_identity
            {
                return Err(fault("nominal call changed its authored constructor"));
            }
            let const_arguments = input
                .const_arguments
                .iter()
                .map(|(formal, actual)| {
                    let position = callee
                        .parameters
                        .iter()
                        .position(|parameter| parameter.id == *formal)
                        .and_then(|position| u32::try_from(position).ok())
                        .ok_or_else(|| fault("nominal call lost its const parameter coordinate"))?;
                    Ok(NominalConstArgument {
                        parameter: position,
                        actual: forwarded
                            .term_in_frame(actual, member, machine, &self.signatures)
                            .ok_or_else(|| {
                                refuse(
                                    machine,
                                    site.into(),
                                    Unserved::Call(
                                        "nominal index changes across the folded call cycle",
                                    ),
                                )
                            })?,
                    })
                })
                .collect::<Checked<Vec<_>>>()?;
            result.push(NominalCallType {
                caller: machine,
                site,
                callee: callee.id,
                position: input.position,
                actual: actual_type,
                expected: input.expected,
                actual_constructor: actual_constructor_id,
                expected_constructor: input.expected_constructor,
                declaration: actual_constructor.declaration_identity,
                actual_application: identities.intern(
                    self.typed
                        .type_identities
                        .text(input.actual_application)
                        .ok_or_else(|| fault("nominal actual lost its canonical key"))?,
                ),
                expected_application: identities.intern(
                    self.typed
                        .type_identities
                        .text(input.expected_application)
                        .ok_or_else(|| fault("nominal formal lost its canonical key"))?,
                ),
                const_arguments,
                same_family_transport: input.same_family_transport,
            });
        }
        Ok(())
    }

    pub(crate) fn publish_nominal_calls(
        &self,
        calls: &[crate::source_state::SourceCallCorrespondence],
        folded_calls: &[crate::source_state::SourceCallCorrespondence<
            semantic_vocabulary::EdgeId,
        >],
        forwarded: &crate::components::ForwardedConsts,
        frame_types: &crate::components::FoldedFrameTypes,
        module: &mut terminal_psi::TerminalModule,
    ) -> Checked<Vec<terminal_psi::generic_calls::NominalCallType>> {
        use terminal_psi::generic_calls::NominalCallType;
        if self.nominal_calls.is_empty() {
            return Ok(Vec::new());
        }
        let mut consumed = vec![false; self.nominal_calls.len()];
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let published = (|| {
            let mut sources = self
                .nominal_calls
                .iter()
                .enumerate()
                .filter_map(|(position, call)| {
                    call.source
                        .node()
                        .map(|(_, node)| (source_key(call.caller, node), (position, call)))
                })
                .collect::<Vec<_>>();
            if sources.len() > 1 && !sources.is_sorted_by_key(|(key, _)| *key) {
                sources.sort_unstable_by_key(|(key, _)| *key);
            }
            use terminal_psi::CallSite;

            let mut targets = module
                .machines
                .iter()
                .flat_map(|machine| {
                    let operations = machine.operations().filter_map(|operation| {
                        let invocation = operation.declared_invocation()?;
                        let semantic_vocabulary::TargetMachineCallable::Machine(callee) =
                            invocation.callee
                        else {
                            return None;
                        };
                        Some(((machine.id, CallSite::Operation(operation.id)), callee))
                    });
                    let tails = machine
                        .call_formations
                        .iter()
                        .filter_map(|call| Some(((machine.id, call.site), call.tail_callee?)));
                    operations.chain(tails)
                })
                .collect::<Vec<_>>();
            if targets.len() > 1 {
                if !targets.is_sorted_by_key(|(key, _)| *key) {
                    targets.sort_by_key(|(key, _)| *key);
                }
                // Keep the last target for any duplicate (machine, site).
                if targets.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                    targets.reverse();
                    targets.dedup_by_key(|(key, _)| *key);
                    targets.reverse();
                }
            }
            let operations = calls.iter().map(|call| {
                let site = match call.site {
                    semantic_vocabulary::InvocationSite::Operation(id) => {
                        Some(CallSite::Operation(id))
                    }
                    _ => None,
                };
                (call.machine, call.source_member, call.source, site)
            });
            let tails = folded_calls.iter().map(|call| {
                (
                    call.machine,
                    call.source_member,
                    call.source,
                    Some(CallSite::Edge(call.site)),
                )
            });
            let mut result = Vec::new();
            for (machine, member, node, site) in operations.chain(tails) {
                let key = source_key(member, node);
                let first = sources.partition_point(|(candidate, _)| *candidate < key);
                let last = sources.partition_point(|(candidate, _)| *candidate <= key);
                if first == last {
                    continue;
                }
                let site = site.ok_or_else(|| {
                    refuse_at(
                        machine,
                        Unserved::Call("nominal const call lost its emitted coordinate"),
                    )
                })?;
                let callee = targets
                    .binary_search_by_key(&(machine, site), |(existing, _)| *existing)
                    .map(|index| targets[index].1)
                    .map_err(|_| {
                        identity_at(
                            machine,
                            site.into(),
                            "nominal call lost its declared invocation",
                        )
                    })?;
                for (_, (position, source)) in &sources[first..last] {
                    if source.types.iter().all(|input| input.callee == callee) {
                        consumed[*position] = true;
                    }
                    self.publish_nominal_call_inputs(
                        machine,
                        member,
                        site,
                        callee,
                        &source.types,
                        forwarded,
                        frame_types,
                        module,
                        &mut identities,
                        &mut result,
                    )?;
                }
            }
            for (position, source) in self.nominal_calls.iter().enumerate() {
                if consumed[position]
                    || !matches!(
                        source.source,
                        SourceOrigin::Unpositioned(crate::Unpositioned::ConformanceWitness)
                    )
                {
                    continue;
                }
                let Some(first_callee) = source.types.first().map(|input| input.callee) else {
                    consumed[position] = true;
                    continue;
                };
                let matching_sites: Vec<CallSite> = targets
                    .iter()
                    .filter_map(|&((caller, site), callee)| {
                        (caller == source.caller && callee == first_callee).then_some(site)
                    })
                    .collect();
                let [site] = matching_sites.as_slice() else {
                    return Err(identity(
                        source.caller,
                        "conformance witness nominal call lost its unique site",
                    ));
                };
                if source
                    .types
                    .iter()
                    .all(|input| input.callee == first_callee)
                {
                    consumed[position] = true;
                }
                self.publish_nominal_call_inputs(
                    source.caller,
                    source.caller,
                    *site,
                    first_callee,
                    &source.types,
                    forwarded,
                    frame_types,
                    module,
                    &mut identities,
                    &mut result,
                )?;
            }
            if let Some(position) = consumed.iter().position(|consumed| !consumed) {
                let source = &self.nominal_calls[position];
                return Err(identity(
                    source.caller,
                    "nominal call has no complete emitted type correspondence",
                )
                .with_source_span(source.source.span()));
            }
            if result.len() > 1 && !result.is_sorted_by_key(NominalCallType::key) {
                result.sort_unstable_by_key(NominalCallType::key);
            }
            if let Some(pair) = result
                .windows(2)
                .find(|pair| pair[0].key() == pair[1].key())
            {
                let row = &pair[0];
                return Err(identity_at(
                    row.caller,
                    row.site.into(),
                    "nominal call repeats its source correspondence",
                ));
            }
            Ok(result)
        })();
        module.identities = identities.build();
        published
    }
}

impl NominalTypeSource {
    pub(in crate::read) fn agrees(&self) -> bool {
        self.actual_application == self.expected_application
    }
}

impl Program<'_> {
    /// Record nominal call-type correspondence for a rigid conformance witness
    /// call that forwards its `const` inputs positionally to `callee`.
    pub(crate) fn record_witness_nominal_call(
        &mut self,
        entry: MachineId,
        callee: MachineId,
        required: &crate::body::Signature,
        supplied: &crate::body::Signature,
    ) -> Checked<()> {
        if !self.rigid {
            return Ok(());
        }
        let inputs = required.formal_values();
        let formals = supplied.formal_values();
        let mut types = Vec::new();
        let positions = required
            .parameters
            .iter()
            .copied()
            .zip(supplied.parameters.iter().copied())
            .enumerate()
            .map(|(index, (actual, expected))| {
                (CallTypePosition::Parameter(index as u32), actual, expected)
            })
            .chain(
                required
                    .result
                    .zip(supplied.result)
                    .map(|(actual, expected)| (CallTypePosition::Result, actual, expected)),
            );
        for (position, actual_vt, expected_vt) in positions {
            let (ValueType::Record(actual_type, _, _), ValueType::Record(expected_type, _, _)) =
                (actual_vt, expected_vt)
            else {
                continue;
            };
            let Some(expected_constructor) = self.nominal_constructor(expected_type) else {
                continue;
            };
            let Some(expected_source) = self
                .record_sources
                .get(expected_constructor)
                .and_then(|source| source.application.as_ref())
            else {
                continue;
            };
            let Some(used) = self.nominal_const_inputs(expected_source, callee) else {
                continue;
            };
            if used.is_empty() {
                continue;
            }
            let Some(actual_constructor) = self.nominal_constructor(actual_type) else {
                continue;
            };
            let Some((actual_application, expected_application)) =
                self.nominal_argument_identity(Some(actual_vt), expected_vt, &[])
            else {
                continue;
            };
            if actual_application != expected_application {
                continue;
            }
            let mut const_arguments = Vec::with_capacity(used.len());
            let mut complete = true;
            for input in used {
                let Some((caller_val, scalar_type)) =
                    inputs.iter().zip(&formals).enumerate().find_map(
                        |(slot, (actual_v, expected_v))| {
                            if expected_v.as_ref() == Some(&input.value) {
                                let caller_val = (*actual_v)?;
                                let scalar_type = required.parameters.get(slot)?.scalar()?;
                                Some((caller_val, scalar_type))
                            } else {
                                None
                            }
                        },
                    )
                else {
                    complete = false;
                    break;
                };
                const_arguments.push((input.value, ScalarTerm::value(caller_val, scalar_type)));
            }
            if !complete {
                continue;
            }
            types.push(NominalTypeSource {
                callee,
                position,
                actual: actual_type,
                expected: expected_type,
                actual_constructor,
                expected_constructor,
                actual_application,
                expected_application,
                const_arguments,
                same_family_transport: false,
            });
        }
        if !types.is_empty() {
            self.nominal_calls.push(NominalCallSource {
                caller: entry,
                source: SourceOrigin::Unpositioned(crate::Unpositioned::ConformanceWitness),
                types,
            });
        }
        Ok(())
    }
}

impl Program<'_> {
    pub(crate) fn nominal_type_inputs(&self) -> Vec<(MachineId, StructuralTypeId)> {
        let mut result = Vec::new();
        for (owner, signature) in self.signatures.iter() {
            for formal in signature.parameters.iter().chain(signature.result.iter()) {
                if let ValueType::Record(storage, ..) = formal
                    && let Some(constructor) = self.nominal_constructor(*storage)
                    && let Some(source) = self
                        .record_sources
                        .get(constructor)
                        .and_then(|source| source.application.as_ref())
                    && self
                        .nominal_const_inputs(source, owner)
                        .is_some_and(|inputs| !inputs.is_empty())
                {
                    result.push((owner, *storage));
                }
            }
        }
        if result.len() > 1 {
            if !result.is_sorted() {
                result.sort_unstable();
            }
            result.dedup();
        }
        result
    }

    /// Map each `member`-owned structural type (whose symbolic inputs are
    /// invariant across the folded component) to an equivalent `frame`-owned
    /// structural type so every folded frame owns all of its own array extents
    /// and record clauses.
    pub(crate) fn prepare_folded_frame_types(
        &mut self,
        components: &crate::components::Components,
    ) -> Checked<crate::components::FoldedFrameTypes> {
        use crate::components::{FoldedFrameTypes, FrameTypeMap};

        let mut result = FoldedFrameTypes::default();
        let machine_ids: Vec<MachineId> = self.signatures.iter().map(|(id, _)| id).collect();
        for frame in machine_ids {
            let members = components.invocation_members(frame)?;
            if members.len() <= 1 || components.forwarded_consts.slots(frame).is_empty() {
                continue;
            }
            let Some(frame_signature) = self.signatures.get(frame) else {
                continue;
            };
            let frame_values = frame_signature.formal_values();
            let frame_slots = components.forwarded_consts.slots(frame);
            for &member in members {
                if member == frame {
                    continue;
                }
                let Some(member_signature) = self.signatures.get(member) else {
                    continue;
                };
                let member_values = member_signature.formal_values();
                let member_slots = components.forwarded_consts.slots(member);
                let mut value_map = Vec::new();
                for (&member_slot, &frame_slot) in member_slots.iter().zip(frame_slots) {
                    if let (Some(Some(from)), Some(Some(to))) =
                        (member_values.get(member_slot), frame_values.get(frame_slot))
                    {
                        value_map.push((*from, *to));
                    }
                }
                if value_map.is_empty() {
                    continue;
                }
                let owned: Vec<StructuralTypeId> = self
                    .record_sources
                    .iter()
                    .filter_map(|(id, source)| {
                        (source.constant_input_owner == Some(member)).then_some(id)
                    })
                    .collect();
                if owned.is_empty() {
                    continue;
                }
                let mut map = FrameTypeMap::default();
                let mut active = Vec::new();
                for ty in owned {
                    let _ = self.rebind_folded_record_type(
                        ty,
                        member,
                        frame,
                        &value_map,
                        &mut map,
                        &mut active,
                    )?;
                }
                result.insert(frame, member, map);
            }
        }
        Ok(result)
    }

    fn rebind_folded_record_type(
        &mut self,
        ty: StructuralTypeId,
        member: MachineId,
        frame: MachineId,
        value_map: &[(ValueId, ValueId)],
        map: &mut crate::components::FrameTypeMap,
        active: &mut Vec<StructuralTypeId>,
    ) -> Checked<Option<StructuralTypeId>> {
        use crate::StorageShape;
        use semantic_vocabulary::{ScalarTerm, StructuralCaseId, StructuralFieldId};

        if let Some(mapped) = map.mapped_type(ty) {
            return Ok(Some(mapped));
        }
        let Some(source) = self.record_sources.get(ty) else {
            return Ok(None);
        };
        if source.constant_input_owner != Some(member) {
            return Ok(Some(ty));
        }
        if active.contains(&ty) {
            return Ok(None);
        }
        active.push(ty);
        let Some(record) = self.records.get(ty).cloned() else {
            active.pop();
            return Ok(None);
        };
        let source_declaration = source.declaration;
        let source_cleanup = source.cleanup;
        let source_application = source.application.clone();
        let source_region_owner = source.region_owner;
        let source_fields = source.fields.clone();
        let source_cases = source.cases.clone();
        let source_erased = source.erased.clone();

        let rebind_child = |this: &mut Self,
                            child: StructuralTypeId,
                            map: &mut crate::components::FrameTypeMap,
                            active: &mut Vec<StructuralTypeId>|
         -> Checked<Option<StructuralTypeId>> {
            this.rebind_folded_record_type(child, member, frame, value_map, map, active)
        };
        let rebind_value_type = |this: &mut Self,
                                 value_type: ValueType,
                                 map: &mut crate::components::FrameTypeMap,
                                 active: &mut Vec<StructuralTypeId>|
         -> Checked<Option<ValueType>> {
            match value_type {
                ValueType::Record(child, qualification, regions) => {
                    let Some(mapped) = rebind_child(this, child, map, active)? else {
                        return Ok(None);
                    };
                    Ok(Some(ValueType::Record(mapped, qualification, regions)))
                }
                other => Ok(Some(other)),
            }
        };

        let rebound_shape = match &record.shape {
            StorageShape::Reference { referent, access } => {
                let Some(referent) = rebind_child(self, *referent, map, active)? else {
                    active.pop();
                    return Ok(None);
                };
                StorageShape::Reference {
                    referent,
                    access: *access,
                }
            }
            StorageShape::ElementView {
                element,
                qualification,
                access,
            } => {
                let Some(element) = rebind_child(self, *element, map, active)? else {
                    active.pop();
                    return Ok(None);
                };
                StorageShape::ElementView {
                    element,
                    qualification: *qualification,
                    access: *access,
                }
            }
            StorageShape::FixedArray {
                element,
                qualification,
                length,
            } => {
                let Some(element) = rebind_child(self, *element, map, active)? else {
                    active.pop();
                    return Ok(None);
                };
                let length = match *length {
                    terminal_psi::ArrayExtent::Parameter { owner, value } if owner == member => {
                        let Some(mapped) = value_map
                            .iter()
                            .find_map(|(from, to)| (*from == value).then_some(*to))
                        else {
                            active.pop();
                            return Ok(None);
                        };
                        terminal_psi::ArrayExtent::Parameter {
                            owner: frame,
                            value: mapped,
                        }
                    }
                    terminal_psi::ArrayExtent::Parameter { owner, .. } if owner != frame => {
                        active.pop();
                        return Ok(None);
                    }
                    other => other,
                };
                StorageShape::FixedArray {
                    element,
                    qualification: *qualification,
                    length,
                }
            }
            StorageShape::Record(fields) => {
                let mut rebound = Vec::with_capacity(fields.len());
                for field in fields {
                    let Some(value_type) = rebind_value_type(self, field.value_type, map, active)?
                    else {
                        active.pop();
                        return Ok(None);
                    };
                    let mut cloned = field.clone();
                    cloned.value_type = value_type;
                    rebound.push(cloned);
                }
                StorageShape::Record(rebound)
            }
            StorageShape::Sum(cases) => {
                let mut rebound = Vec::with_capacity(cases.len());
                for case in cases {
                    let mut cloned = case.clone();
                    for field in &mut cloned.fields {
                        let Some(value_type) =
                            rebind_value_type(self, field.value_type, map, active)?
                        else {
                            active.pop();
                            return Ok(None);
                        };
                        field.value_type = value_type;
                    }
                    rebound.push(cloned);
                }
                StorageShape::Sum(rebound)
            }
            other => other.clone(),
        };

        let mut rebound_erased = Vec::with_capacity(record.erased.len());
        for field in &record.erased {
            let Some(value_type) = rebind_value_type(self, field.value_type, map, active)? else {
                active.pop();
                return Ok(None);
            };
            let mut cloned = field.clone();
            cloned.value_type = value_type;
            rebound_erased.push(cloned);
        }

        // Substitute forwarded scalar value IDs in record `requires` clauses.
        let mut value_terms = Vec::new();
        if let Some(frame_signature) = self.signatures.get(frame) {
            for &(from, to) in value_map {
                if let Some(scalar_type) = frame_signature
                    .formal_values()
                    .into_iter()
                    .zip(&frame_signature.parameters)
                    .find_map(|(value, param)| (value == Some(to)).then(|| param.scalar())?)
                {
                    value_terms.push((from, ScalarTerm::value(to, scalar_type)));
                }
            }
        }
        let lookup_term = |value: ValueId| {
            value_terms
                .iter()
                .find_map(|(from, term)| (*from == value).then_some(term))
        };
        let mut rebound_requires = Vec::with_capacity(record.requires.len());
        for clause in &record.requires {
            let mut all_bound = true;
            clause.visit_value_ids(|value| {
                all_bound &= lookup_term(value).is_some();
            });
            if !all_bound {
                active.pop();
                return Ok(None);
            }
            rebound_requires.push(
                terminal_semantics::substitution::substitute_proposition_values_with(
                    clause,
                    &lookup_term,
                ),
            );
        }

        // Reuse an existing frame-owned twin when one already exists.
        let candidates: Vec<StructuralTypeId> = if source_declaration.is_valid() {
            self.records_by_declaration
                .get(&(source_declaration.arena_index() as usize))
                .cloned()
                .unwrap_or_default()
        } else {
            self.records.iter().map(|(id, _)| id).collect()
        };
        let existing = candidates.into_iter().find_map(|candidate_id| {
            let candidate = self.records.get(candidate_id)?;
            let candidate_source = self.record_sources.get(candidate_id)?;
            if candidate_source.constant_input_owner != Some(frame)
                || candidate_source.declaration != source_declaration
                || candidate.multiplicity != record.multiplicity
                || candidate.authored_layout != record.authored_layout
                || candidate.cleanup != record.cleanup
                || candidate.erased.len() != rebound_erased.len()
                || candidate.requires.len() != rebound_requires.len()
            {
                return None;
            }
            let shapes_match = match (&rebound_shape, &candidate.shape) {
                (StorageShape::Record(left), StorageShape::Record(right)) => {
                    left.len() == right.len()
                        && left.iter().zip(right).all(|(a, b)| {
                            a.identity == b.identity
                                && a.value_type == b.value_type
                                && a.byte_predicates == b.byte_predicates
                        })
                }
                (StorageShape::Sum(left), StorageShape::Sum(right)) => {
                    left.len() == right.len()
                        && left.iter().zip(right).all(|(a, b)| {
                            a.identity == b.identity
                                && a.fields.len() == b.fields.len()
                                && a.fields.iter().zip(&b.fields).all(|(af, bf)| {
                                    af.identity == bf.identity
                                        && af.value_type == bf.value_type
                                        && af.byte_predicates == bf.byte_predicates
                                })
                        })
                }
                (left, right) => left == right,
            };
            if !shapes_match {
                return None;
            }
            if !rebound_erased.iter().zip(&candidate.erased).all(|(a, b)| {
                a.identity == b.identity
                    && a.type_identity == b.type_identity
                    && a.value_type == b.value_type
                    && a.evidence == b.evidence
                    && a.value_index == b.value_index
                    && a.case == b.case
                    && a.position == b.position
            }) {
                return None;
            }
            let mut local_map = crate::components::FrameTypeMap {
                fields: map.fields.clone(),
                cases: map.cases.clone(),
                ..Default::default()
            };
            match (&record.shape, &candidate.shape) {
                (StorageShape::Record(left), StorageShape::Record(right)) => {
                    for (a, b) in left.iter().zip(right) {
                        local_map.insert_field(a.id, b.id);
                    }
                }
                (StorageShape::Sum(left), StorageShape::Sum(right)) => {
                    for (a, b) in left.iter().zip(right) {
                        local_map.insert_case(a.id, b.id);
                        for (af, bf) in a.fields.iter().zip(&b.fields) {
                            local_map.insert_field(af.id, bf.id);
                        }
                    }
                }
                _ => {}
            }
            for (a, b) in record.erased.iter().zip(&candidate.erased) {
                local_map.insert_field(a.id, b.id);
            }
            let requires_match = rebound_requires.iter().zip(&candidate.requires).all(
                |(rebound, existing_clause)| {
                    let mut rebound = rebound.clone();
                    local_map.rebind_proposition(&mut rebound);
                    rebound == *existing_clause
                },
            );
            requires_match.then_some((candidate_id, local_map))
        });

        if let Some((candidate_id, local_map)) = existing {
            for (from, to) in local_map.fields {
                map.insert_field(from, to);
            }
            for (from, to) in local_map.cases {
                map.insert_case(from, to);
            }
            map.insert_type(ty, candidate_id);
            active.pop();
            return Ok(Some(candidate_id));
        }

        // Otherwise synthesize the frame-owned twin with fresh field/case IDs.
        let mint_field = |fields_minted: &mut u64| -> Checked<StructuralFieldId> {
            *fields_minted = fields_minted
                .checked_add(1)
                .ok_or_else(|| identity(frame, "field identity overflow"))?;
            StructuralFieldId::new(*fields_minted)
                .ok_or_else(|| identity(frame, "field identity overflow"))
        };
        let mint_case = |cases_minted: &mut u64| -> Checked<StructuralCaseId> {
            *cases_minted = cases_minted
                .checked_add(1)
                .ok_or_else(|| identity(frame, "case identity overflow"))?;
            StructuralCaseId::new(*cases_minted)
                .ok_or_else(|| identity(frame, "case identity overflow"))
        };
        let mut new_shape = rebound_shape;
        match (&record.shape, &mut new_shape) {
            (StorageShape::Record(old_fields), StorageShape::Record(new_fields)) => {
                for (old, new) in old_fields.iter().zip(new_fields.iter_mut()) {
                    let minted = mint_field(&mut self.fields_minted)?;
                    new.id = minted;
                    map.insert_field(old.id, minted);
                }
            }
            (StorageShape::Sum(old_cases), StorageShape::Sum(new_cases)) => {
                for (old_case, new_case) in old_cases.iter().zip(new_cases.iter_mut()) {
                    let minted_case = mint_case(&mut self.cases_minted)?;
                    new_case.id = minted_case;
                    map.insert_case(old_case.id, minted_case);
                    for (old_field, new_field) in
                        old_case.fields.iter().zip(new_case.fields.iter_mut())
                    {
                        let minted = mint_field(&mut self.fields_minted)?;
                        new_field.id = minted;
                        map.insert_field(old_field.id, minted);
                    }
                }
            }
            _ => {}
        }
        for (old_erased, new_erased) in record.erased.iter().zip(rebound_erased.iter_mut()) {
            let minted = mint_field(&mut self.fields_minted)?;
            new_erased.id = minted;
            map.insert_field(old_erased.id, minted);
        }
        for clause in &mut rebound_requires {
            map.rebind_proposition(clause);
        }
        let suffix = format!(" (checking machine {})", member.get());
        let base_identity = record
            .identity
            .strip_suffix(&suffix)
            .unwrap_or(&record.identity)
            .to_owned();
        let identity = crate::read::places::storage_identity_for_inputs(base_identity, Some(frame));
        let new_record = crate::body::RecordType {
            multiplicity: record.multiplicity,
            cleanup: record.cleanup,
            identity,
            shape: new_shape,
            requires: rebound_requires,
            authored_layout: record.authored_layout,
            has_erased_lifetimes: false,
            erased: rebound_erased,
        };
        let new_source = crate::read::places::RecordSource {
            constant_input_owner: Some(frame),
            declaration: source_declaration,
            cleanup: source_cleanup,
            application: source_application,
            region_owner: source_region_owner,
            fields: source_fields,
            cases: source_cases,
            erased: source_erased,
        };
        let minted = self.push_record_row(new_record, new_source);
        map.insert_type(ty, minted);
        active.pop();
        Ok(Some(minted))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::components::{FoldedFrameTypes, ForwardedConsts};
    use crate::source_state::expression::ExpressionNode;
    use crate::source_state::{SourceCallCorrespondence, SourceNode, TypedTrees};
    use arena::NumericId;
    use semantic_vocabulary::{BlockId, EdgeId, InvocationSite, OperationId, ScalarType};
    use source_text::{SourceId, SourceSpan, Span};
    use terminal_psi::{
        Block, MachineContract, Operation, OperationKind, OperationResult, StructuralMultiplicity,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex, TerminalMachine,
        TerminalModule, Terminator,
    };

    fn id<T: NumericId>(raw: u64) -> T {
        T::new(raw).expect("nonzero id")
    }

    fn machine_with_ops(machine_id: u64, ops: Vec<Operation>) -> TerminalMachine {
        let mut block = Block::plain(
            id::<BlockId>(1),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: id::<EdgeId>(1),
                cleanup_actions: Vec::new(),
            },
        );
        block.operations = ops;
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

    fn structural_type(
        ty: StructuralTypeId,
        declaration_identity: TerminalIdentityIndex,
        identity: TerminalIdentityIndex,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity,
            quotient_carrier: None,
            id: ty,
            identity,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean),
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    #[test]
    fn publish_nominal_calls_distinguishes_valid_corrupt_and_honest_unsupported() {
        let mut typed = TypedTrees::default();
        let call_expr = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let span = SourceSpan::new(SourceId(0), Span::new(4, 14));
        let app_key = typed.type_identities.intern("Boxed<4>");
        let caller = id::<MachineId>(1);
        let callee = id::<MachineId>(2);
        let ty = id::<StructuralTypeId>(1);

        let valid_type = NominalTypeSource {
            callee,
            position: CallTypePosition::Parameter(0),
            actual: ty,
            expected: ty,
            actual_constructor: ty,
            expected_constructor: ty,
            actual_application: app_key,
            expected_application: app_key,
            const_arguments: Vec::new(),
            same_family_transport: false,
        };
        let call_source = NominalCallSource {
            caller,
            source: SourceOrigin::AuthoredNode {
                source_member: caller,
                owner: SymbolHandle::invalid(),
                node: SourceNode::Expression(call_expr),
                span: Some(span),
            },
            types: vec![valid_type],
        };
        let correspondence = SourceCallCorrespondence {
            machine: caller,
            source_member: caller,
            owner: SymbolHandle::invalid(),
            site: InvocationSite::Operation(id::<OperationId>(1)),
            source: SourceNode::Expression(call_expr),
        };
        let call_op = Operation::unsuspended(
            id::<OperationId>(1),
            OperationResult::Unit,
            OperationKind::Call {
                callee,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        );

        let build_module = |include_call: bool| {
            let mut module = TerminalModule::declarations();
            let mut ids = std::mem::take(&mut module.identities).into_builder();
            let decl_id = ids.intern("Boxed");
            let type_id = ids.intern("Boxed<4>");
            module.identities = ids.build();
            module
                .types
                .structural_types
                .push(structural_type(ty, decl_id, type_id));
            module.machines.push(machine_with_ops(
                caller.get(),
                if include_call {
                    vec![call_op.clone()]
                } else {
                    Vec::new()
                },
            ));
            module
                .machines
                .push(machine_with_ops(callee.get(), Vec::new()));
            module
        };

        let forwarded = ForwardedConsts::default();
        let frame_types = FoldedFrameTypes::default();

        // Positive: matching emitted operation publishes NominalCallType cleanly.
        {
            let mut program = Program::new(&typed, false);
            program.nominal_calls.push(NominalCallSource {
                caller: call_source.caller,
                source: call_source.source,
                types: vec![NominalTypeSource {
                    callee,
                    position: CallTypePosition::Parameter(0),
                    actual: ty,
                    expected: ty,
                    actual_constructor: ty,
                    expected_constructor: ty,
                    actual_application: app_key,
                    expected_application: app_key,
                    const_arguments: Vec::new(),
                    same_family_transport: false,
                }],
            });
            let mut module = build_module(true);
            let rows = program
                .publish_nominal_calls(
                    std::slice::from_ref(&correspondence),
                    &[],
                    &forwarded,
                    &frame_types,
                    &mut module,
                )
                .unwrap();
            assert_eq!(rows.len(), 1);
            assert_eq!(rows[0].caller, caller);
            assert_eq!(rows[0].callee, callee);
        }

        // Negative (ForeignIdentity): emitted call missing from module targets.
        {
            let mut program = Program::new(&typed, false);
            program.nominal_calls.push(NominalCallSource {
                caller: call_source.caller,
                source: call_source.source,
                types: vec![NominalTypeSource {
                    callee,
                    position: CallTypePosition::Parameter(0),
                    actual: ty,
                    expected: ty,
                    actual_constructor: ty,
                    expected_constructor: ty,
                    actual_application: app_key,
                    expected_application: app_key,
                    const_arguments: Vec::new(),
                    same_family_transport: false,
                }],
            });
            let mut module = build_module(false);
            let refusal = program
                .publish_nominal_calls(
                    std::slice::from_ref(&correspondence),
                    &[],
                    &forwarded,
                    &frame_types,
                    &mut module,
                )
                .unwrap_err();
            assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
            assert_eq!(refusal.detail, "nominal call lost its declared invocation");
        }

        // Negative (ForeignIdentity): unconsumed nominal call preserves its source span.
        {
            let mut program = Program::new(&typed, false);
            program.nominal_calls.push(NominalCallSource {
                caller: call_source.caller,
                source: call_source.source,
                types: vec![NominalTypeSource {
                    callee,
                    position: CallTypePosition::Parameter(0),
                    actual: ty,
                    expected: ty,
                    actual_constructor: ty,
                    expected_constructor: ty,
                    actual_application: app_key,
                    expected_application: app_key,
                    const_arguments: Vec::new(),
                    same_family_transport: false,
                }],
            });
            let mut module = build_module(true);
            let refusal = program
                .publish_nominal_calls(&[], &[], &forwarded, &frame_types, &mut module)
                .unwrap_err();
            assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
            assert_eq!(refusal.source_span, Some(span));
            assert_eq!(
                refusal.detail,
                "nominal call has no complete emitted type correspondence"
            );
        }

        // Negative (ForeignIdentity): conformance witness without a unique call site.
        {
            let mut program = Program::new(&typed, false);
            program.nominal_calls.push(NominalCallSource {
                caller,
                source: SourceOrigin::Unpositioned(crate::Unpositioned::ConformanceWitness),
                types: vec![NominalTypeSource {
                    callee,
                    position: CallTypePosition::Parameter(0),
                    actual: ty,
                    expected: ty,
                    actual_constructor: ty,
                    expected_constructor: ty,
                    actual_application: app_key,
                    expected_application: app_key,
                    const_arguments: Vec::new(),
                    same_family_transport: false,
                }],
            });
            let mut module = build_module(false);
            let refusal = program
                .publish_nominal_calls(&[], &[], &forwarded, &frame_types, &mut module)
                .unwrap_err();
            assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
            assert_eq!(
                refusal.detail,
                "conformance witness nominal call lost its unique site"
            );
        }

        // Honest Unsupported: InvokeNoNormal site has no CallSite coordinate yet.
        {
            let mut program = Program::new(&typed, false);
            program.nominal_calls.push(call_source);
            let non_op = SourceCallCorrespondence {
                site: InvocationSite::InvokeNoNormal(id::<EdgeId>(1)),
                ..correspondence
            };
            let mut module = build_module(true);
            let refusal = program
                .publish_nominal_calls(
                    std::slice::from_ref(&non_op),
                    &[],
                    &forwarded,
                    &frame_types,
                    &mut module,
                )
                .unwrap_err();
            assert_eq!(refusal.reason, RefusalReason::Unsupported);
            assert_eq!(
                refusal.detail,
                "call nominal const call lost its emitted coordinate"
            );
        }
    }

    #[test]
    fn visited_type_identities_deduplicates_across_inline_and_table_growth() {
        let table = crate::source_state::type_identity::TypeIdentityTable::default();
        let identities: Vec<NormalizedTypeIdentity> = (0..48)
            .map(|entry_index| table.intern(&format!("Nominal{entry_index}")))
            .collect();
        let mut visited = VisitedTypeIdentities::new();

        for &identity in &identities {
            assert!(visited.insert(identity));
            assert!(!visited.insert(identity));
        }
        assert!(matches!(visited, VisitedTypeIdentities::Table { .. }));
        for &identity in identities.iter().rev() {
            assert!(!visited.insert(identity));
        }
    }
}
