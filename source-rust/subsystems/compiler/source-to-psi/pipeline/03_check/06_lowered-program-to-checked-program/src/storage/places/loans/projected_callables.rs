//! Retain borrowed-provider loans across projected runtime callables.
//!
//! Reading a callable field from a borrowed operation record (such as
//! `let write: Console::write_line = Provider::get(@preview).write_line;`)
//! produces a scalar `ScalarType::Callable` value. That callable depends on
//! the owner's installed code, so the borrow of `preview` must remain live
//! until the callable's last use — even when extracted into a local, stored
//! in a field, joined across branches, passed to a helper, or returned from
//! a helper (`wiki/spec/build/component_publication.md#owned-runtime-providers`,
//! `wiki/spec/language/machine_values.md#invocation-storage-and-evidence`).

use super::site_effects::ActiveLoanIndex;
use super::*;
use semantic_vocabulary::{BlockId, CanonicalStructuralPathSegment, PlaceId, ScalarType, ValueId};
use terminal_psi::{
    Operation, OperationKind, RecordFieldValue, StructuralAccess, StructuralArgument,
    StructuralPathSegment, TerminalMachine, TerminalModule, Terminator,
};
use terminal_semantics::descriptor_lifetimes::{
    DescriptorLifetime, DescriptorLocation, DescriptorPathSegment, DescriptorPosition,
};

#[derive(Clone, PartialEq, Eq)]
struct SortedSet<T>(Vec<T>);

impl<T> Default for SortedSet<T> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<T: Ord> SortedSet<T> {
    fn insert(&mut self, value: T) -> bool {
        if let Some(last_value) = self.0.last() {
            match last_value.cmp(&value) {
                std::cmp::Ordering::Less => {
                    self.0.push(value);
                    return true;
                }
                std::cmp::Ordering::Equal => return false,
                std::cmp::Ordering::Greater => {}
            }
        }
        match self.0.binary_search(&value) {
            Ok(_) => false,
            Err(pos) => {
                self.0.insert(pos, value);
                true
            }
        }
    }

    fn iter(&self) -> std::slice::Iter<'_, T> {
        self.0.iter()
    }
}

impl<'a, T> IntoIterator for &'a SortedSet<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum CallableLoanOrigin {
    LocalLoan(usize),
    IncomingStructural(usize),
    IncomingScalar(usize),
}

#[derive(Default, Clone, PartialEq, Eq)]
struct ReturnedCallableBorrows {
    structural_params: SortedSet<usize>,
    scalar_params: SortedSet<usize>,
}

/// Flat table indexed by dense semantic IDs (`id.get() as usize`).
struct DenseTable<T> {
    rows: Vec<Option<T>>,
}

impl<T> DenseTable<T> {
    fn new() -> Self {
        Self { rows: Vec::new() }
    }

    fn get(&self, raw_id: u64) -> Option<&T> {
        self.rows.get(raw_id as usize).and_then(Option::as_ref)
    }

    fn insert(&mut self, raw_id: u64, value: T) {
        let slot = raw_id as usize;
        if slot >= self.rows.len() {
            self.rows.resize_with(slot + 1, || None);
        }
        self.rows[slot] = Some(value);
    }

    fn entry_or_default(&mut self, raw_id: u64) -> &mut T
    where
        T: Default,
    {
        let slot = raw_id as usize;
        if slot >= self.rows.len() {
            self.rows.resize_with(slot + 1, || None);
        }
        self.rows[slot].get_or_insert_with(T::default)
    }

    fn values(&self) -> impl Iterator<Item = &T> {
        self.rows.iter().filter_map(Option::as_ref)
    }
}

fn value_types(machine: &TerminalMachine) -> DenseTable<ScalarType> {
    let mut types = DenseTable::new();
    for param in &machine.parameters {
        types.insert(param.id.get(), param.scalar_type);
    }
    for block in &machine.blocks {
        for param in &block.parameters {
            types.insert(param.id.get(), param.scalar_type);
        }
        for op in &block.operations {
            if let Some(res) = op.result.scalar_ref() {
                types.insert(res.id.get(), res.scalar_type);
            }
        }
    }
    types
}

fn is_callable(types: &DenseTable<ScalarType>, id: ValueId) -> bool {
    matches!(types.get(id.get()), Some(ScalarType::Callable(_)))
}

fn canonical_path_matches(
    location: &DescriptorLocation,
    source: PlaceId,
    path: &[CanonicalStructuralPathSegment],
) -> bool {
    if location.root != source || location.path.len() > path.len() {
        return false;
    }
    location
        .path
        .iter()
        .zip(path.iter())
        .all(|(loc_seg, can_seg)| match (loc_seg, can_seg) {
            (DescriptorPathSegment::Referent, CanonicalStructuralPathSegment::Referent) => true,
            (DescriptorPathSegment::Field(a), CanonicalStructuralPathSegment::Field(b)) => a == b,
            (DescriptorPathSegment::Case(a), CanonicalStructuralPathSegment::Case(b)) => a == b,
            (
                DescriptorPathSegment::FixedIndex(a),
                CanonicalStructuralPathSegment::FixedIndex(b),
            ) => a == b,
            _ => false,
        })
}

fn structural_path_matches(
    location: &DescriptorLocation,
    source: PlaceId,
    path: &[StructuralPathSegment],
) -> bool {
    if location.root != source || location.path.len() > path.len() {
        return false;
    }
    location
        .path
        .iter()
        .zip(path.iter())
        .all(|(loc_seg, seg)| match (loc_seg, seg) {
            (DescriptorPathSegment::Referent, StructuralPathSegment::Referent) => true,
            (DescriptorPathSegment::Field(_), StructuralPathSegment::Field(_)) => true,
            (DescriptorPathSegment::Case(a), StructuralPathSegment::Case(b)) => a == b,
            (DescriptorPathSegment::FixedIndex(a), StructuralPathSegment::FixedIndex(b)) => a == b,
            (
                DescriptorPathSegment::AnyElement,
                StructuralPathSegment::RuntimeIndex { .. }
                | StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::AllElements,
            ) => true,
            _ => false,
        })
}

fn active_loans_covering_canonical(
    formed: &[Formed],
    active_loans: &ActiveLoanIndex,
    at: DescriptorPosition,
    source: PlaceId,
    path: &[CanonicalStructuralPathSegment],
    out: &mut SortedSet<CallableLoanOrigin>,
) -> bool {
    let mut changed = false;
    for loan_idx in active_loans.at(at) {
        let Some(life) = &formed[loan_idx].lifetime else {
            continue;
        };
        let covers = life
            .authorized
            .get(&at)
            .into_iter()
            .flatten()
            .chain(life.surviving.get(&at).into_iter().flatten())
            .any(|loc| canonical_path_matches(loc, source, path));
        if covers && out.insert(CallableLoanOrigin::LocalLoan(loan_idx)) {
            changed = true;
        }
    }
    changed
}

fn active_loans_covering_structural(
    formed: &[Formed],
    active_loans: &ActiveLoanIndex,
    at: DescriptorPosition,
    source: PlaceId,
    path: &[StructuralPathSegment],
    out: &mut SortedSet<CallableLoanOrigin>,
) -> bool {
    let mut changed = false;
    for loan_idx in active_loans.at(at) {
        let Some(life) = &formed[loan_idx].lifetime else {
            continue;
        };
        let covers = life
            .authorized
            .get(&at)
            .into_iter()
            .flatten()
            .chain(life.surviving.get(&at).into_iter().flatten())
            .any(|loc| structural_path_matches(loc, source, path));
        if covers && out.insert(CallableLoanOrigin::LocalLoan(loan_idx)) {
            changed = true;
        }
    }
    changed
}

fn insert_set<T: Ord + Copy>(dst: &mut SortedSet<T>, src: &SortedSet<T>) -> bool {
    let mut changed = false;
    for &item in src.iter() {
        changed |= dst.insert(item);
    }
    changed
}

/// Compute which incoming parameters each callable-returning machine in
/// `module` may borrow into its returned callable value.
fn compute_module_callable_summaries(
    module: &TerminalModule,
) -> DenseTable<ReturnedCallableBorrows> {
    let mut summaries = DenseTable::new();
    let callable_machines: Vec<&TerminalMachine> = module
        .machines
        .iter()
        .filter(|m| {
            m.result
                .scalar()
                .is_some_and(|v| matches!(v.scalar_type, ScalarType::Callable(_)))
        })
        .collect();
    if callable_machines.is_empty() {
        return summaries;
    }

    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    loop {
        let mut any_changed = false;
        for machine in &callable_machines {
            let next = summarize_callable_machine(&type_index, machine, &summaries);
            let prev = summaries.entry_or_default(machine.id.get());
            if *prev != next {
                *prev = next;
                any_changed = true;
            }
        }
        if !any_changed {
            break;
        }
    }
    summaries
}

fn summarize_callable_machine(
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    summaries: &DenseTable<ReturnedCallableBorrows>,
) -> ReturnedCallableBorrows {
    let types = value_types(machine);
    let mut value_origins: DenseTable<SortedSet<CallableLoanOrigin>> = DenseTable::new();
    let mut place_origins: DenseTable<SortedSet<CallableLoanOrigin>> = DenseTable::new();

    for (idx, param) in machine.parameters.iter().enumerate() {
        if matches!(param.scalar_type, ScalarType::Callable(_)) {
            value_origins
                .entry_or_default(param.id.get())
                .insert(CallableLoanOrigin::IncomingScalar(idx));
        }
    }
    for (idx, param) in machine.structural_parameters.iter().enumerate() {
        let borrows = param.access != StructuralAccess::Owned
            || type_index.has_borrowed_storage(param.structural_type);
        if borrows {
            place_origins
                .entry_or_default(param.place.get())
                .insert(CallableLoanOrigin::IncomingStructural(idx));
        }
    }

    let mut block_map = DenseTable::new();
    for (idx, block) in machine.blocks.iter().enumerate() {
        block_map.insert(block.id.get(), idx);
    }

    loop {
        let mut changed = false;
        for block in &machine.blocks {
            for op in &block.operations {
                let res_scalar = op.result.scalar_ref().map(|r| (r.id, r.scalar_type));
                let res_place = op.result.structural().map(|r| r.place);
                match &op.kind {
                    OperationKind::EstablishReference { source, .. }
                    | OperationKind::EstablishAccessReference { source, .. }
                    | OperationKind::UpgradeMutability { source }
                    | OperationKind::EstablishElementView { source, .. }
                    | OperationKind::EstablishMutableElementView { source, .. }
                    | OperationKind::ElementViewSubslice { source, .. }
                    | OperationKind::ElementViewFixedArray { source, .. }
                    | OperationKind::ByteSequenceSubslice { source, .. }
                    | OperationKind::MoveStructuralValue { source }
                    | OperationKind::DecomposeStructuralValue { subject: source } => {
                        if let (Some(dst), Some(src)) =
                            (res_place, place_origins.get(source.place.get()).cloned())
                        {
                            changed |= insert_set(place_origins.entry_or_default(dst.get()), &src);
                        }
                    }
                    OperationKind::TransformContent {
                        source, parents, ..
                    } => {
                        if let Some(dst) = res_place {
                            for arg in std::iter::once(source).chain(parents.iter()) {
                                if let Some(src) = place_origins.get(arg.place.get()).cloned() {
                                    changed |=
                                        insert_set(place_origins.entry_or_default(dst.get()), &src);
                                }
                            }
                        }
                    }
                    OperationKind::MoveStructuralField { source, .. }
                    | OperationKind::StructuralLeafCopy { source, .. }
                    | OperationKind::StructuralCaseLeafCopy { source, .. } => {
                        if let (Some(dst), Some(src)) =
                            (res_place, place_origins.get(source.get()).cloned())
                        {
                            changed |= insert_set(place_origins.entry_or_default(dst.get()), &src);
                        }
                    }
                    OperationKind::StoreStructuralField {
                        destination, value, ..
                    } => {
                        if let Some(src) = place_origins.get(value.place.get()).cloned() {
                            changed |=
                                insert_set(place_origins.entry_or_default(destination.get()), &src);
                        }
                    }
                    OperationKind::ScalarStructuralField { source, .. }
                    | OperationKind::PrimitiveScalarRead { source, .. } => {
                        if let Some((res_id, ScalarType::Callable(_))) = res_scalar
                            && let Some(src) = place_origins.get(source.get()).cloned()
                        {
                            changed |=
                                insert_set(value_origins.entry_or_default(res_id.get()), &src);
                        }
                    }
                    OperationKind::ElementViewRead { source, .. } => {
                        if let Some((res_id, ScalarType::Callable(_))) = res_scalar
                            && let Some(src) = place_origins.get(source.place.get()).cloned()
                        {
                            changed |=
                                insert_set(value_origins.entry_or_default(res_id.get()), &src);
                        }
                    }
                    OperationKind::EstablishPrimitiveLocal { value, .. } => {
                        if let (Some(dst), Some(src)) =
                            (res_place, value_origins.get(value.get()).cloned())
                        {
                            changed |= insert_set(place_origins.entry_or_default(dst.get()), &src);
                        }
                    }
                    OperationKind::EstablishRecord { fields }
                    | OperationKind::EstablishStructuralCase { fields, .. } => {
                        if let Some(dst) = res_place {
                            for field in fields {
                                match &field.value {
                                    RecordFieldValue::Uninitialized => {}
                                    RecordFieldValue::Scalar { value, .. }
                                    | RecordFieldValue::PendingScalar { value } => {
                                        if let Some(src) = value_origins.get(value.get()).cloned() {
                                            changed |= insert_set(
                                                place_origins.entry_or_default(dst.get()),
                                                &src,
                                            );
                                        }
                                    }
                                    RecordFieldValue::Structural(arg) => {
                                        if let Some(src) =
                                            place_origins.get(arg.place.get()).cloned()
                                        {
                                            changed |= insert_set(
                                                place_origins.entry_or_default(dst.get()),
                                                &src,
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                    OperationKind::EstablishScalarCase { fields, .. } => {
                        if let Some(dst) = res_place {
                            for field in fields {
                                if let Some(src) = value_origins.get(field.value.get()).cloned() {
                                    changed |=
                                        insert_set(place_origins.entry_or_default(dst.get()), &src);
                                }
                            }
                        }
                    }
                    OperationKind::EstablishScalarArray { elements } => {
                        if let Some(dst) = res_place {
                            for elem in elements {
                                if let Some(src) = value_origins.get(elem.get()).cloned() {
                                    changed |=
                                        insert_set(place_origins.entry_or_default(dst.get()), &src);
                                }
                            }
                        }
                    }
                    OperationKind::EstablishStructuralArray { elements } => {
                        if let Some(dst) = res_place {
                            for elem in elements {
                                if let Some(src) = place_origins.get(elem.place.get()).cloned() {
                                    changed |=
                                        insert_set(place_origins.entry_or_default(dst.get()), &src);
                                }
                            }
                        }
                    }
                    OperationKind::StructuralScalarFieldStore {
                        destination, value, ..
                    }
                    | OperationKind::WriteOnlyPrimitiveStore {
                        destination, value, ..
                    } => {
                        if let Some(src) = value_origins.get(value.get()).cloned() {
                            changed |=
                                insert_set(place_origins.entry_or_default(destination.get()), &src);
                        }
                    }
                    OperationKind::ElementViewWrite {
                        destination, value, ..
                    } => {
                        if let Some(src) = value_origins.get(value.get()).cloned() {
                            changed |= insert_set(
                                place_origins.entry_or_default(destination.place.get()),
                                &src,
                            );
                        }
                    }
                    OperationKind::Call {
                        callee, arguments, ..
                    } => {
                        if let Some((res_id, ScalarType::Callable(_))) = res_scalar
                            && let Some(summary) = summaries.get(callee.get())
                        {
                            for &s_idx in &summary.scalar_params {
                                if let Some(arg) = arguments.get(s_idx)
                                    && let Some(src) = value_origins.get(arg.get()).cloned()
                                {
                                    changed |= insert_set(
                                        value_origins.entry_or_default(res_id.get()),
                                        &src,
                                    );
                                }
                            }
                        }
                    }
                    OperationKind::CallStructuralScalar {
                        callee,
                        arguments,
                        structural_arguments,
                        ..
                    }
                    | OperationKind::CallStructuralWithScalarArguments {
                        callee,
                        arguments,
                        structural_arguments,
                        ..
                    } => {
                        if let Some((res_id, ScalarType::Callable(_))) = res_scalar {
                            if let Some(summary) = summaries.get(callee.get()) {
                                for &s_idx in &summary.scalar_params {
                                    if let Some(arg) = arguments.get(s_idx)
                                        && let Some(src) = value_origins.get(arg.get()).cloned()
                                    {
                                        changed |= insert_set(
                                            value_origins.entry_or_default(res_id.get()),
                                            &src,
                                        );
                                    }
                                }
                                for &st_idx in &summary.structural_params {
                                    if let Some(arg) = structural_arguments.get(st_idx)
                                        && let Some(src) =
                                            place_origins.get(arg.place.get()).cloned()
                                    {
                                        changed |= insert_set(
                                            value_origins.entry_or_default(res_id.get()),
                                            &src,
                                        );
                                    }
                                }
                            }
                        } else if let Some(dst) = res_place {
                            // A call returning a borrowed record (e.g. `|provider|::get(p)`)
                            // propagates borrowed input origins to the returned place.
                            for arg in structural_arguments {
                                if let Some(src) = place_origins.get(arg.place.get()).cloned() {
                                    changed |=
                                        insert_set(place_origins.entry_or_default(dst.get()), &src);
                                }
                            }
                        }
                    }
                    OperationKind::CallStructural {
                        structural_arguments,
                        ..
                    } => {
                        if let Some(dst) = res_place {
                            for arg in structural_arguments {
                                if let Some(src) = place_origins.get(arg.place.get()).cloned() {
                                    changed |=
                                        insert_set(place_origins.entry_or_default(dst.get()), &src);
                                }
                            }
                        }
                    }
                    OperationKind::BoundaryCall {
                        arguments,
                        structural_arguments,
                        ..
                    }
                    | OperationKind::CallMachine {
                        arguments,
                        structural_arguments,
                        ..
                    } => {
                        if let Some((res_id, ScalarType::Callable(_))) = res_scalar {
                            for arg in arguments {
                                if let Some(src) = value_origins.get(arg.get()).cloned() {
                                    changed |= insert_set(
                                        value_origins.entry_or_default(res_id.get()),
                                        &src,
                                    );
                                }
                            }
                            for arg in structural_arguments {
                                if let Some(src) = place_origins.get(arg.place.get()).cloned() {
                                    changed |= insert_set(
                                        value_origins.entry_or_default(res_id.get()),
                                        &src,
                                    );
                                }
                            }
                        } else if let Some(dst) = res_place {
                            for arg in structural_arguments {
                                if let Some(src) = place_origins.get(arg.place.get()).cloned() {
                                    changed |=
                                        insert_set(place_origins.entry_or_default(dst.get()), &src);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }

            propagate_terminator_origins(
                &block.terminator,
                machine,
                &block_map,
                &types,
                &mut value_origins,
                &mut place_origins,
                &mut changed,
            );
        }
        if !changed {
            break;
        }
    }

    let mut result = ReturnedCallableBorrows::default();
    for block in &machine.blocks {
        if let Terminator::Return { value, .. } = &block.terminator
            && let Some(origins) = value_origins.get(value.get())
        {
            for origin in origins {
                match *origin {
                    CallableLoanOrigin::IncomingStructural(i) => {
                        result.structural_params.insert(i);
                    }
                    CallableLoanOrigin::IncomingScalar(i) => {
                        result.scalar_params.insert(i);
                    }
                    CallableLoanOrigin::LocalLoan(_) => {}
                }
            }
        }
    }
    result
}

fn propagate_terminator_origins(
    terminator: &Terminator,
    machine: &TerminalMachine,
    block_map: &DenseTable<usize>,
    types: &DenseTable<ScalarType>,
    value_origins: &mut DenseTable<SortedSet<CallableLoanOrigin>>,
    place_origins: &mut DenseTable<SortedSet<CallableLoanOrigin>>,
    changed: &mut bool,
) {
    let mut forward_edge = |target: BlockId,
                            args: &[ValueId],
                            struct_args: &[StructuralArgument]| {
        let Some(&target_idx) = block_map.get(target.get()) else {
            return;
        };
        let target_block = &machine.blocks[target_idx];
        for (formal, actual) in target_block.parameters.iter().zip(args.iter()) {
            if is_callable(types, *actual)
                && let Some(src) = value_origins.get(actual.get()).cloned()
            {
                *changed |= insert_set(value_origins.entry_or_default(formal.id.get()), &src);
            }
        }
        for (formal, actual) in target_block
            .structural_parameters
            .iter()
            .zip(struct_args.iter())
        {
            if let Some(src) = place_origins.get(actual.place.get()).cloned() {
                *changed |= insert_set(place_origins.entry_or_default(formal.place.get()), &src);
            }
        }
    };

    match terminator {
        Terminator::Jump {
            target,
            arguments,
            structural_arguments,
            ..
        } => forward_edge(*target, arguments, structural_arguments),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            forward_edge(
                when_true.target,
                &when_true.arguments,
                &when_true.structural_arguments,
            );
            forward_edge(
                when_false.target,
                &when_false.arguments,
                &when_false.structural_arguments,
            );
        }
        Terminator::StructuralCase { source, cases, .. } => {
            let source_origins = place_origins.get(source.get()).cloned();
            for edge in cases {
                let Some(&target_idx) = block_map.get(edge.target.get()) else {
                    continue;
                };
                let target_block = &machine.blocks[target_idx];
                if let Some(src) = &source_origins {
                    for formal in &target_block.parameters {
                        if matches!(formal.scalar_type, ScalarType::Callable(_)) {
                            *changed |=
                                insert_set(value_origins.entry_or_default(formal.id.get()), src);
                        }
                    }
                }
                for (formal, actual) in target_block
                    .structural_parameters
                    .iter()
                    .zip(edge.structural_arguments.iter())
                {
                    if let Some(src) = place_origins.get(actual.place.get()).cloned() {
                        *changed |=
                            insert_set(place_origins.entry_or_default(formal.place.get()), &src);
                    }
                }
            }
        }
        _ => {}
    }
}

fn operation_used_scalars_and_places(op: &Operation) -> (Vec<ValueId>, Vec<PlaceId>) {
    let mut vals = Vec::new();
    let mut places = Vec::new();
    match &op.kind {
        OperationKind::CallMachine {
            callee,
            arguments,
            structural_arguments,
            ..
        } => {
            vals.push(*callee);
            vals.extend_from_slice(arguments);
            places.extend(structural_arguments.iter().map(|a| a.place));
        }
        OperationKind::Call { arguments, .. } => {
            vals.extend_from_slice(arguments);
        }
        OperationKind::CallUnit {
            arguments,
            structural_arguments,
            ..
        }
        | OperationKind::CallStructuralScalar {
            arguments,
            structural_arguments,
            ..
        }
        | OperationKind::CallStructuralWithScalarArguments {
            arguments,
            structural_arguments,
            ..
        }
        | OperationKind::BoundaryCall {
            arguments,
            structural_arguments,
            ..
        } => {
            vals.extend_from_slice(arguments);
            places.extend(structural_arguments.iter().map(|a| a.place));
        }
        OperationKind::CallStructural {
            structural_arguments,
            ..
        } => {
            places.extend(structural_arguments.iter().map(|a| a.place));
        }
        OperationKind::EstablishPrimitiveLocal { value, .. }
        | OperationKind::StructuralScalarFieldStore { value, .. }
        | OperationKind::WriteOnlyPrimitiveStore { value, .. }
        | OperationKind::ElementViewWrite { value, .. } => {
            vals.push(*value);
        }
        OperationKind::EstablishRecord { fields }
        | OperationKind::EstablishStructuralCase { fields, .. } => {
            for field in fields {
                match &field.value {
                    RecordFieldValue::Uninitialized => {}
                    RecordFieldValue::Scalar { value, .. }
                    | RecordFieldValue::PendingScalar { value } => vals.push(*value),
                    RecordFieldValue::Structural(arg) => places.push(arg.place),
                }
            }
        }
        OperationKind::EstablishScalarCase { fields, .. } => {
            vals.extend(fields.iter().map(|f| f.value));
        }
        OperationKind::EstablishScalarArray { elements } => {
            vals.extend_from_slice(elements);
        }
        OperationKind::EstablishStructuralArray { elements } => {
            places.extend(elements.iter().map(|e| e.place));
        }
        OperationKind::MoveStructuralValue { source }
        | OperationKind::DecomposeStructuralValue { subject: source }
        | OperationKind::EstablishReference { source, .. }
        | OperationKind::EstablishAccessReference { source, .. }
        | OperationKind::UpgradeMutability { source }
        | OperationKind::EstablishElementView { source, .. }
        | OperationKind::EstablishMutableElementView { source, .. }
        | OperationKind::ElementViewRead { source, .. } => {
            places.push(source.place);
        }
        OperationKind::StoreStructuralField { value, .. } => {
            places.push(value.place);
        }
        OperationKind::MoveStructuralField { source, .. }
        | OperationKind::StructuralLeafCopy { source, .. }
        | OperationKind::StructuralCaseLeafCopy { source, .. }
        | OperationKind::ScalarStructuralField { source, .. }
        | OperationKind::PrimitiveScalarRead { source, .. } => {
            places.push(*source);
        }
        _ => {}
    }
    (vals, places)
}

fn terminator_predecessors(
    machine: &TerminalMachine,
) -> (DenseTable<Vec<BlockId>>, DenseTable<u32>) {
    let mut preds: DenseTable<Vec<BlockId>> = DenseTable::new();
    let mut term_pos: DenseTable<u32> = DenseTable::new();
    for block in &machine.blocks {
        term_pos.insert(block.id.get(), block.operations.len() as u32);
        preds.entry_or_default(block.id.get());
        let mut add = |target: BlockId| {
            preds.entry_or_default(target.get()).push(block.id);
        };
        match &block.terminator {
            Terminator::Jump { target, .. } => add(*target),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                add(when_true.target);
                add(when_false.target);
            }
            Terminator::StructuralCase { cases, .. } => {
                for edge in cases {
                    add(edge.target);
                }
            }
            _ => {}
        }
    }
    (preds, term_pos)
}

/// Collect all positions strictly after `origin` on paths reaching any position
/// in `uses`.
fn backward_live_positions(
    origin: DescriptorPosition,
    uses: &[DescriptorPosition],
    preds: &DenseTable<Vec<BlockId>>,
    term_pos: &DenseTable<u32>,
) -> Vec<DescriptorPosition> {
    let mut visited: Vec<DescriptorPosition> = Vec::new();
    let mut stack = Vec::new();
    for &u in uses {
        if u != origin
            && let Err(pos) = visited.binary_search(&u)
        {
            visited.insert(pos, u);
            stack.push(u);
        }
    }
    while let Some((block, pos)) = stack.pop() {
        if pos > 0 {
            let prev = (block, pos - 1);
            if prev != origin
                && let Err(ins) = visited.binary_search(&prev)
            {
                visited.insert(ins, prev);
                stack.push(prev);
            }
        } else if let Some(pred_blocks) = preds.get(block.get()) {
            for &pred in pred_blocks {
                if let Some(&pred_term) = term_pos.get(pred.get()) {
                    let prev = (pred, pred_term);
                    if prev != origin
                        && let Err(ins) = visited.binary_search(&prev)
                    {
                        visited.insert(ins, prev);
                        stack.push(prev);
                    }
                }
            }
        }
    }
    visited
}

impl<'a> super::super::Storage<'a> {
    /// Keep every borrowed-provider loan live until the last use of any
    /// runtime callable projected from it, and report any local loan that
    /// would escape past its owner through a returned callable.
    pub(super) fn retain_projected_callables(
        &self,
        module: &TerminalModule,
        formed: &mut [Formed],
        active_loans: &ActiveLoanIndex,
    ) -> Checked<Vec<Option<Construct>>> {
        let types = value_types(self.lowered);
        if !types
            .values()
            .any(|ty| matches!(ty, ScalarType::Callable(_)))
        {
            return Ok(Vec::new());
        }

        let summaries = compute_module_callable_summaries(module);
        let mut value_origins: DenseTable<SortedSet<CallableLoanOrigin>> = DenseTable::new();
        let mut place_origins: DenseTable<SortedSet<CallableLoanOrigin>> = DenseTable::new();

        for (idx, param) in self.lowered.parameters.iter().enumerate() {
            if matches!(param.scalar_type, ScalarType::Callable(_)) {
                value_origins
                    .entry_or_default(param.id.get())
                    .insert(CallableLoanOrigin::IncomingScalar(idx));
            }
        }

        let mut block_map = DenseTable::new();
        for (idx, block) in self.lowered.blocks.iter().enumerate() {
            block_map.insert(block.id.get(), idx);
        }

        // Map (call_position, structural_argument_position) -> formed loan indices.
        let mut call_arg_loans: Vec<((DescriptorPosition, usize), Vec<usize>)> = Vec::new();
        for (loan_idx, loan) in formed.iter().enumerate() {
            if loan.invocation.is_some() {
                let key = (loan.at, loan.position);
                if let Some((last_key, last_loans)) = call_arg_loans.last_mut() {
                    match (*last_key).cmp(&key) {
                        std::cmp::Ordering::Less => {
                            call_arg_loans.push((key, vec![loan_idx]));
                            continue;
                        }
                        std::cmp::Ordering::Equal => {
                            last_loans.push(loan_idx);
                            continue;
                        }
                        std::cmp::Ordering::Greater => {}
                    }
                }
                match call_arg_loans.binary_search_by_key(&key, |(existing, _)| *existing) {
                    Ok(pos) => call_arg_loans[pos].1.push(loan_idx),
                    Err(pos) => call_arg_loans.insert(pos, (key, vec![loan_idx])),
                }
            }
        }

        loop {
            let mut changed = false;
            for block in &self.lowered.blocks {
                for (op_idx, op) in block.operations.iter().enumerate() {
                    let at = (block.id, op_idx as u32);
                    let res_scalar = op.result.scalar_ref().map(|r| (r.id, r.scalar_type));
                    let res_place = op.result.structural().map(|r| r.place);
                    match &op.kind {
                        OperationKind::ScalarStructuralField { source, path, .. } => {
                            if let Some((res_id, ScalarType::Callable(_))) = res_scalar {
                                let dst = value_origins.entry_or_default(res_id.get());
                                changed |= active_loans_covering_canonical(
                                    formed,
                                    active_loans,
                                    at,
                                    *source,
                                    path,
                                    dst,
                                );
                                if let Some(src) = place_origins.get(source.get()).cloned() {
                                    changed |= insert_set(dst, &src);
                                }
                            }
                        }
                        OperationKind::PrimitiveScalarRead { source, path } => {
                            if let Some((res_id, ScalarType::Callable(_))) = res_scalar {
                                let dst = value_origins.entry_or_default(res_id.get());
                                changed |= active_loans_covering_structural(
                                    formed,
                                    active_loans,
                                    at,
                                    *source,
                                    path,
                                    dst,
                                );
                                if let Some(src) = place_origins.get(source.get()).cloned() {
                                    changed |= insert_set(dst, &src);
                                }
                            }
                        }
                        OperationKind::ElementViewRead { source, path, .. } => {
                            if let Some((res_id, ScalarType::Callable(_))) = res_scalar {
                                let dst = value_origins.entry_or_default(res_id.get());
                                let mut full_path = source.path.clone();
                                full_path.extend_from_slice(path);
                                changed |= active_loans_covering_structural(
                                    formed,
                                    active_loans,
                                    at,
                                    source.place,
                                    &full_path,
                                    dst,
                                );
                                if let Some(src) = place_origins.get(source.place.get()).cloned() {
                                    changed |= insert_set(dst, &src);
                                }
                            }
                        }
                        OperationKind::EstablishPrimitiveLocal { value, .. } => {
                            if let (Some(dst), Some(src)) =
                                (res_place, value_origins.get(value.get()).cloned())
                            {
                                changed |=
                                    insert_set(place_origins.entry_or_default(dst.get()), &src);
                            }
                        }
                        OperationKind::EstablishRecord { fields }
                        | OperationKind::EstablishStructuralCase { fields, .. } => {
                            if let Some(dst) = res_place {
                                for field in fields {
                                    match &field.value {
                                        RecordFieldValue::Uninitialized => {}
                                        RecordFieldValue::Scalar { value, .. }
                                        | RecordFieldValue::PendingScalar { value } => {
                                            if let Some(src) =
                                                value_origins.get(value.get()).cloned()
                                            {
                                                changed |= insert_set(
                                                    place_origins.entry_or_default(dst.get()),
                                                    &src,
                                                );
                                            }
                                        }
                                        RecordFieldValue::Structural(arg) => {
                                            if let Some(src) =
                                                place_origins.get(arg.place.get()).cloned()
                                            {
                                                changed |= insert_set(
                                                    place_origins.entry_or_default(dst.get()),
                                                    &src,
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        OperationKind::EstablishScalarCase { fields, .. } => {
                            if let Some(dst) = res_place {
                                for field in fields {
                                    if let Some(src) = value_origins.get(field.value.get()).cloned()
                                    {
                                        changed |= insert_set(
                                            place_origins.entry_or_default(dst.get()),
                                            &src,
                                        );
                                    }
                                }
                            }
                        }
                        OperationKind::EstablishScalarArray { elements } => {
                            if let Some(dst) = res_place {
                                for elem in elements {
                                    if let Some(src) = value_origins.get(elem.get()).cloned() {
                                        changed |= insert_set(
                                            place_origins.entry_or_default(dst.get()),
                                            &src,
                                        );
                                    }
                                }
                            }
                        }
                        OperationKind::EstablishStructuralArray { elements } => {
                            if let Some(dst) = res_place {
                                for elem in elements {
                                    if let Some(src) = place_origins.get(elem.place.get()).cloned()
                                    {
                                        changed |= insert_set(
                                            place_origins.entry_or_default(dst.get()),
                                            &src,
                                        );
                                    }
                                }
                            }
                        }
                        OperationKind::StructuralScalarFieldStore {
                            destination, value, ..
                        }
                        | OperationKind::WriteOnlyPrimitiveStore {
                            destination, value, ..
                        } => {
                            if let Some(src) = value_origins.get(value.get()).cloned() {
                                changed |= insert_set(
                                    place_origins.entry_or_default(destination.get()),
                                    &src,
                                );
                            }
                        }
                        OperationKind::ElementViewWrite {
                            destination, value, ..
                        } => {
                            if let Some(src) = value_origins.get(value.get()).cloned() {
                                changed |= insert_set(
                                    place_origins.entry_or_default(destination.place.get()),
                                    &src,
                                );
                            }
                        }
                        OperationKind::MoveStructuralValue { source }
                        | OperationKind::DecomposeStructuralValue { subject: source }
                        | OperationKind::EstablishReference { source, .. }
                        | OperationKind::EstablishAccessReference { source, .. }
                        | OperationKind::UpgradeMutability { source }
                        | OperationKind::EstablishElementView { source, .. }
                        | OperationKind::EstablishMutableElementView { source, .. } => {
                            if let (Some(dst), Some(src)) =
                                (res_place, place_origins.get(source.place.get()).cloned())
                            {
                                changed |=
                                    insert_set(place_origins.entry_or_default(dst.get()), &src);
                            }
                        }
                        OperationKind::MoveStructuralField { source, .. }
                        | OperationKind::StructuralLeafCopy { source, .. }
                        | OperationKind::StructuralCaseLeafCopy { source, .. } => {
                            if let (Some(dst), Some(src)) =
                                (res_place, place_origins.get(source.get()).cloned())
                            {
                                changed |=
                                    insert_set(place_origins.entry_or_default(dst.get()), &src);
                            }
                        }
                        OperationKind::StoreStructuralField {
                            destination, value, ..
                        } => {
                            if let Some(src) = place_origins.get(value.place.get()).cloned() {
                                changed |= insert_set(
                                    place_origins.entry_or_default(destination.get()),
                                    &src,
                                );
                            }
                        }
                        OperationKind::Call {
                            callee, arguments, ..
                        } => {
                            if let Some((res_id, ScalarType::Callable(_))) = res_scalar
                                && let Some(summary) = summaries.get(callee.get())
                            {
                                for &s_idx in &summary.scalar_params {
                                    if let Some(arg) = arguments.get(s_idx)
                                        && let Some(src) = value_origins.get(arg.get()).cloned()
                                    {
                                        changed |= insert_set(
                                            value_origins.entry_or_default(res_id.get()),
                                            &src,
                                        );
                                    }
                                }
                            }
                        }
                        OperationKind::CallStructuralScalar {
                            callee,
                            arguments,
                            structural_arguments,
                            ..
                        }
                        | OperationKind::CallStructuralWithScalarArguments {
                            callee,
                            arguments,
                            structural_arguments,
                            ..
                        } => {
                            if let Some((res_id, ScalarType::Callable(_))) = res_scalar
                                && let Some(summary) = summaries.get(callee.get())
                            {
                                for &s_idx in &summary.scalar_params {
                                    if let Some(arg) = arguments.get(s_idx)
                                        && let Some(src) = value_origins.get(arg.get()).cloned()
                                    {
                                        changed |= insert_set(
                                            value_origins.entry_or_default(res_id.get()),
                                            &src,
                                        );
                                    }
                                }
                                for &st_idx in &summary.structural_params {
                                    let dst = value_origins.entry_or_default(res_id.get());
                                    if let Ok(pos) = call_arg_loans
                                        .binary_search_by_key(&(at, st_idx), |(key, _)| *key)
                                    {
                                        for &loan_idx in &call_arg_loans[pos].1 {
                                            if dst.insert(CallableLoanOrigin::LocalLoan(loan_idx)) {
                                                changed = true;
                                            }
                                        }
                                    }
                                    if let Some(arg) = structural_arguments.get(st_idx) {
                                        changed |= active_loans_covering_structural(
                                            formed,
                                            active_loans,
                                            at,
                                            arg.place,
                                            &arg.path,
                                            dst,
                                        );
                                        if let Some(src) =
                                            place_origins.get(arg.place.get()).cloned()
                                        {
                                            changed |= insert_set(dst, &src);
                                        }
                                    }
                                }
                            }
                        }
                        OperationKind::BoundaryCall {
                            arguments,
                            structural_arguments,
                            ..
                        }
                        | OperationKind::CallMachine {
                            arguments,
                            structural_arguments,
                            ..
                        } => {
                            if let Some((res_id, ScalarType::Callable(_))) = res_scalar {
                                for arg in arguments {
                                    if let Some(src) = value_origins.get(arg.get()).cloned() {
                                        changed |= insert_set(
                                            value_origins.entry_or_default(res_id.get()),
                                            &src,
                                        );
                                    }
                                }
                                for (st_idx, arg) in structural_arguments.iter().enumerate() {
                                    let dst = value_origins.entry_or_default(res_id.get());
                                    if let Ok(pos) = call_arg_loans
                                        .binary_search_by_key(&(at, st_idx), |(key, _)| *key)
                                    {
                                        for &loan_idx in &call_arg_loans[pos].1 {
                                            if dst.insert(CallableLoanOrigin::LocalLoan(loan_idx)) {
                                                changed = true;
                                            }
                                        }
                                    }
                                    changed |= active_loans_covering_structural(
                                        formed,
                                        active_loans,
                                        at,
                                        arg.place,
                                        &arg.path,
                                        dst,
                                    );
                                    if let Some(src) = place_origins.get(arg.place.get()).cloned() {
                                        changed |= insert_set(dst, &src);
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }

                propagate_terminator_origins(
                    &block.terminator,
                    self.lowered,
                    &block_map,
                    &types,
                    &mut value_origins,
                    &mut place_origins,
                    &mut changed,
                );
            }
            if !changed {
                break;
            }
        }

        // Collect all uses of each local loan carried by a projected callable,
        // and record any attempt to return a callable borrowing local storage.
        let mut loan_uses: Vec<Vec<DescriptorPosition>> = vec![Vec::new(); formed.len()];
        let mut has_loan_uses = false;
        let mut escaped: Vec<Option<Construct>> = vec![None; formed.len()];
        for block in &self.lowered.blocks {
            for (op_idx, op) in block.operations.iter().enumerate() {
                let at = (block.id, op_idx as u32);
                let (vals, places) = operation_used_scalars_and_places(op);
                for val in vals {
                    if let Some(origins) = value_origins.get(val.get()) {
                        for origin in origins {
                            if let CallableLoanOrigin::LocalLoan(loan_idx) = *origin {
                                loan_uses[loan_idx].push(at);
                                has_loan_uses = true;
                            }
                        }
                    }
                }
                for place in places {
                    if let Some(origins) = place_origins.get(place.get()) {
                        for origin in origins {
                            if let CallableLoanOrigin::LocalLoan(loan_idx) = *origin {
                                loan_uses[loan_idx].push(at);
                                has_loan_uses = true;
                            }
                        }
                    }
                }
            }

            let term_at = (block.id, block.operations.len() as u32);
            match &block.terminator {
                Terminator::Return { edge, value, .. } => {
                    if let Some(origins) = value_origins.get(value.get()) {
                        for origin in origins {
                            if let CallableLoanOrigin::LocalLoan(loan_idx) = *origin {
                                if formed[loan_idx].lender != Lender::Incoming {
                                    escaped[loan_idx].get_or_insert(Construct::Edge(*edge));
                                }
                                loan_uses[loan_idx].push(term_at);
                                has_loan_uses = true;
                            }
                        }
                    }
                }
                Terminator::ReturnStructural { edge, source, .. } => {
                    if let Some(origins) = place_origins.get(source.get()) {
                        for origin in origins {
                            if let CallableLoanOrigin::LocalLoan(loan_idx) = *origin {
                                if formed[loan_idx].lender != Lender::Incoming {
                                    escaped[loan_idx].get_or_insert(Construct::Edge(*edge));
                                }
                                loan_uses[loan_idx].push(term_at);
                                has_loan_uses = true;
                            }
                        }
                    }
                }
                Terminator::InvokeNoNormal {
                    arguments,
                    structural_arguments,
                    ..
                }
                | Terminator::ExternalCompletion {
                    arguments,
                    structural_arguments,
                    ..
                }
                | Terminator::Jump {
                    arguments,
                    structural_arguments,
                    ..
                } => {
                    for val in arguments {
                        if let Some(origins) = value_origins.get(val.get()) {
                            for origin in origins {
                                if let CallableLoanOrigin::LocalLoan(loan_idx) = *origin {
                                    loan_uses[loan_idx].push(term_at);
                                    has_loan_uses = true;
                                }
                            }
                        }
                    }
                    for arg in structural_arguments {
                        if let Some(origins) = place_origins.get(arg.place.get()) {
                            for origin in origins {
                                if let CallableLoanOrigin::LocalLoan(loan_idx) = *origin {
                                    loan_uses[loan_idx].push(term_at);
                                    has_loan_uses = true;
                                }
                            }
                        }
                    }
                }
                Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    for edge in [when_true, when_false] {
                        for val in &edge.arguments {
                            if let Some(origins) = value_origins.get(val.get()) {
                                for origin in origins {
                                    if let CallableLoanOrigin::LocalLoan(loan_idx) = *origin {
                                        loan_uses[loan_idx].push(term_at);
                                        has_loan_uses = true;
                                    }
                                }
                            }
                        }
                        for arg in &edge.structural_arguments {
                            if let Some(origins) = place_origins.get(arg.place.get()) {
                                for origin in origins {
                                    if let CallableLoanOrigin::LocalLoan(loan_idx) = *origin {
                                        loan_uses[loan_idx].push(term_at);
                                        has_loan_uses = true;
                                    }
                                }
                            }
                        }
                    }
                }
                Terminator::StructuralCase { source, cases, .. } => {
                    if let Some(origins) = place_origins.get(source.get()) {
                        for origin in origins {
                            if let CallableLoanOrigin::LocalLoan(loan_idx) = *origin {
                                loan_uses[loan_idx].push(term_at);
                                has_loan_uses = true;
                            }
                        }
                    }
                    for edge in cases {
                        for arg in &edge.structural_arguments {
                            if let Some(origins) = place_origins.get(arg.place.get()) {
                                for origin in origins {
                                    if let CallableLoanOrigin::LocalLoan(loan_idx) = *origin {
                                        loan_uses[loan_idx].push(term_at);
                                        has_loan_uses = true;
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        if !has_loan_uses {
            return Ok(escaped);
        }

        let (preds, term_pos) = terminator_predecessors(self.lowered);
        for (loan_idx, uses) in loan_uses.into_iter().enumerate() {
            if uses.is_empty() {
                continue;
            }
            let extra = backward_live_positions(formed[loan_idx].at, &uses, &preds, &term_pos);
            if extra.is_empty() {
                continue;
            }
            match &mut formed[loan_idx].lifetime {
                Some(life) => life.live.extend(extra),
                None => {
                    formed[loan_idx].lifetime = Some(DescriptorLifetime::retained_live_only(
                        extra.into_iter().collect(),
                    ));
                }
            }
        }

        Ok(escaped)
    }
}
