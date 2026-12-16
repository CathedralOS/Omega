//! Verify that a boundary requirement's published reference outputs and result
//! lifetimes are completely determined by the reviewed signature and its
//! retained data declarations. Private or opaque carriers inside a public
//! boundary still refuse so no hidden borrowed obligation escapes review.

use arena::IdSet;
use language_core::{DataSupplyMode, ReferenceAccess};
use semantic_vocabulary::{PackageKeyIdentity, StructuralTypeId};
use source_compiler::publication::AcceptedTerminalSource;
use source_compiler::representations::source_state::data::DataDefinition;
use source_compiler::representations::source_state::name::Identifier;
use source_compiler::representations::source_state::signature::StateSignature;
use source_compiler::representations::source_state::type_identity::{
    LifetimeParameterIdentity, lifetime_parameter_identity,
};
use source_compiler::representations::source_state::types::{
    TypeReferenceHandle, TypeReferenceNode,
};
use terminal_psi::{
    BoundaryLifetimeDependency, BoundaryMachineDeclaration, BoundaryMachineResult,
    BoundaryParameterKind, BoundaryReferenceDestination, BoundaryReferenceOutput,
    ByteSequenceCarrier, DeclaredResultLifetime, StructuralAccess, StructuralMultiplicity,
    StructuralParameterDeclaration, StructuralPathSegment, StructuralTypeDeclaration,
    StructuralTypeShape,
};
use terminal_semantics::descriptor_lifetimes::descriptor_path;
use terminal_semantics::descriptor_results::DescriptorSlotKind;
use terminal_semantics::references::{
    boundary_descriptor_access, boundary_lifetime_slots,
    validate_declared_boundary_reference_outputs,
};

use super::structural_data::declared_data;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Region {
    Parameter(u32, u32, usize),
    Elided(usize),
}

fn parameter_region(identity: LifetimeParameterIdentity) -> Region {
    Region::Parameter(
        identity.declaration.arena_index(),
        identity.declaration.generation(),
        identity.ordinal,
    )
}

#[derive(Clone)]
struct LifetimeBinding {
    name: Identifier,
    identity: LifetimeParameterIdentity,
    region: Region,
}

#[derive(Clone, Copy)]
enum ElisionMode {
    Input,
    Result(Option<Region>),
    Ambiguous,
}

#[derive(Clone, Copy)]
enum WalkTarget {
    Input(u32),
    Result,
}

fn signature_root_env(
    accepted: &AcceptedTerminalSource,
    signature: &StateSignature,
) -> Option<Vec<LifetimeBinding>> {
    let source = accepted.source();
    let requirement_symbol = source
        .closed_requirement_application(signature.symbol)
        .map_or(signature.symbol, |application| application.template);
    let (owner, _) = source.trait_machine_signature(requirement_symbol)?;
    if !owner.lifetime_parameters.is_empty() {
        return None;
    }
    let formals = source.executable_lifetime_parameters(signature.symbol);
    if formals.len() != signature.lifetime_parameters.len() {
        return None;
    }
    Some(
        signature
            .lifetime_parameters
            .iter()
            .zip(formals)
            .map(|(name, identity)| LifetimeBinding {
                name: name.clone(),
                identity,
                region: parameter_region(identity),
            })
            .collect(),
    )
}

/// Validate a boundary machine's declared reference outputs and collect its
/// writable descriptor slots directly from `TerminalModule` without `TypedTrees`.
pub(super) fn validate_boundary_reference_output_slots(
    module: &terminal_psi::TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    formal_parameter_count: usize,
) -> Option<Vec<(u32, Vec<StructuralPathSegment>)>> {
    let types = &module.types.structural_types;
    if validate_declared_boundary_reference_outputs(types, boundary).is_err() {
        return None;
    }
    if !boundary.has_valid_parameter_order()
        || formal_parameter_count != boundary.parameter_order.len()
    {
        return None;
    }
    let mut outputs = Vec::new();
    for parameter in &boundary.structural_parameters {
        for kind in [DescriptorSlotKind::References, DescriptorSlotKind::Views] {
            let slots = kind.writable_slots(
                types,
                parameter.place,
                parameter.structural_type,
                parameter.access,
            )?;
            for slot in slots {
                let path = descriptor_path(types, parameter.structural_type, &slot.path).filter(
                    |path| {
                        path.iter().all(|segment| {
                            matches!(
                                segment,
                                StructuralPathSegment::Field(_)
                                    | StructuralPathSegment::Case(_)
                                    | StructuralPathSegment::FixedIndex(_)
                            )
                        })
                    },
                )?;
                outputs.push((parameter.position, path));
            }
        }
    }
    if outputs.len() != boundary.reference_outputs.len() {
        return None;
    }
    Some(outputs)
}

pub(super) fn retained(
    accepted: &AcceptedTerminalSource,
    signature: &StateSignature,
    boundary: &BoundaryMachineDeclaration,
    private_owner: Option<PackageKeyIdentity>,
) -> bool {
    let module = accepted.module();
    let types = &module.types.structural_types;
    let Some(root_env) = signature_root_env(accepted, signature) else {
        return false;
    };
    let formals = accepted.source().state_signature_parameters(signature);
    let Some(outputs) = validate_boundary_reference_output_slots(module, boundary, formals.len())
    else {
        return false;
    };
    if outputs.is_empty() {
        return true;
    }

    let Some(mut collector) = InputCollector::collect_boundary_inputs(
        accepted,
        signature,
        boundary,
        private_owner,
        &root_env,
    ) else {
        return false;
    };
    if collector.inputs.len() > 1 {
        collector.inputs.sort_unstable();
    }
    let mut stored = collector
        .inputs
        .iter()
        .filter_map(|(region, input)| match input {
            BoundaryLifetimeDependency::Stored {
                argument_index,
                path,
                ..
            } => Some(((*argument_index, path.as_slice()), *region)),
            _ => None,
        })
        .collect::<Vec<_>>();
    if stored.len() > 1 {
        stored.sort_unstable_by_key(|(destination, _)| *destination);
    }

    let mut declared = Vec::with_capacity(outputs.len());
    for (position, path) in outputs {
        let family = declared_storage_path(&path);
        let destination = (position, family.as_ref());
        let first = first_sorted_index_by(&stored, |(key, _)| *key < destination);
        let Some(&(_, region)) = stored.get(first).filter(|(key, _)| *key == destination) else {
            return false;
        };
        if stored
            .get(first + 1)
            .is_some_and(|(key, _)| *key == destination)
        {
            return false;
        }
        let Some(formal) = boundary
            .structural_parameters
            .get(position as usize)
            .filter(|formal| formal.position == position)
        else {
            return false;
        };
        let Some(access) = boundary_descriptor_access(types, formal, &path) else {
            return false;
        };
        let start = first_sorted_index_by(&collector.inputs, |(other, _)| *other < region);
        let end = start
            + first_sorted_index_by(&collector.inputs[start..], |(other, _)| *other == region);
        let Some(dependencies) = boundary_output_dependencies(
            types,
            &boundary.structural_parameters,
            &collector.inputs[start..end],
        ) else {
            return false;
        };
        if dependencies.is_empty() {
            return false;
        }
        declared.push(BoundaryReferenceOutput {
            destination: BoundaryReferenceDestination::Parameter(position),
            path,
            access,
            dependencies,
        });
    }
    if declared.len() > 1 {
        declared.sort_unstable();
    }
    declared == boundary.reference_outputs
}

pub(super) fn result_lifetimes_retained(
    accepted: &AcceptedTerminalSource,
    signature: &StateSignature,
    boundary: &BoundaryMachineDeclaration,
    groups: &[DeclaredResultLifetime],
    private_owner: Option<PackageKeyIdentity>,
) -> bool {
    let BoundaryMachineResult::Structural(output) = &boundary.result else {
        return false;
    };
    let Some(root_env) = signature_root_env(accepted, signature) else {
        return false;
    };
    let Some(mut collector) = InputCollector::collect_boundary_inputs(
        accepted,
        signature,
        boundary,
        private_owner,
        &root_env,
    ) else {
        return false;
    };
    collector.elision = collector.result_elision_mode(signature, &root_env);
    if collector
        .walk_storage(
            WalkTarget::Result,
            output.structural_type,
            signature.return_type,
            &root_env,
        )
        .is_none()
    {
        return false;
    }
    if collector.results.is_empty() {
        return groups.is_empty();
    }
    if collector.inputs.len() > 1 {
        collector.inputs.sort_unstable();
    }
    let declared = group_result_lifetimes(&collector.inputs, collector.results);
    declared == groups
}

fn group_result_lifetimes(
    sorted_inputs: &[(Region, BoundaryLifetimeDependency)],
    mut results: Vec<(Region, Vec<StructuralPathSegment>)>,
) -> Vec<DeclaredResultLifetime> {
    if results.is_empty() {
        return Vec::new();
    }
    if results.len() > 1 {
        results.sort_unstable_by(|left, right| left.1.cmp(&right.1));
    }
    let mut by_sources: Vec<(Vec<BoundaryLifetimeDependency>, Vec<StructuralPathSegment>)> =
        Vec::new();
    let mut results_iter = results.into_iter().peekable();
    while let Some((first_region, path)) = results_iter.next() {
        let mut sources = Vec::new();
        let append_region_sources =
            |region: Region, target: &mut Vec<BoundaryLifetimeDependency>| {
                let start = first_sorted_index_by(sorted_inputs, |(known, _)| *known < region);
                let end = start
                    + first_sorted_index_by(&sorted_inputs[start..], |(known, _)| *known == region);
                target.extend(
                    sorted_inputs[start..end]
                        .iter()
                        .map(|(_, input)| input.clone()),
                );
            };
        append_region_sources(first_region, &mut sources);
        while let Some((next_region, _)) = results_iter.next_if(|(_, next_path)| *next_path == path)
        {
            append_region_sources(next_region, &mut sources);
        }
        if sources.len() > 1 {
            sources.sort_unstable();
            sources.dedup();
        }
        by_sources.push((sources, path));
    }
    if by_sources.len() > 1 {
        by_sources.sort_unstable();
    }
    let mut declared: Vec<DeclaredResultLifetime> = Vec::new();
    for (sources, path) in by_sources {
        if let Some(last_group) = declared.last_mut().filter(|group| group.inputs == sources) {
            if last_group.results.last() != Some(&path) {
                last_group.results.push(path);
            }
        } else {
            declared.push(DeclaredResultLifetime {
                inputs: sources,
                results: vec![path],
            });
        }
    }
    declared
}

struct InputCollector<'a> {
    accepted: &'a AcceptedTerminalSource,
    private_owner: Option<PackageKeyIdentity>,
    next_elided: usize,
    elision: ElisionMode,
    inputs: Vec<(Region, BoundaryLifetimeDependency)>,
    results: Vec<(Region, Vec<StructuralPathSegment>)>,
    path: Vec<StructuralPathSegment>,
    active: IdSet<StructuralTypeId>,
}

impl<'a> InputCollector<'a> {
    fn collect_boundary_inputs(
        accepted: &'a AcceptedTerminalSource,
        signature: &StateSignature,
        boundary: &BoundaryMachineDeclaration,
        private_owner: Option<PackageKeyIdentity>,
        root_env: &[LifetimeBinding],
    ) -> Option<Self> {
        let formals = accepted.source().state_signature_parameters(signature);
        if !boundary.has_valid_parameter_order() || formals.len() != boundary.parameter_order.len()
        {
            return None;
        }
        let mut collector = Self {
            accepted,
            private_owner,
            next_elided: 0,
            elision: ElisionMode::Input,
            inputs: Vec::new(),
            results: Vec::new(),
            path: Vec::new(),
            active: IdSet::new(),
        };
        for (lane, (source_pos, formal)) in boundary
            .parameter_positions(BoundaryParameterKind::Structural)
            .zip(&boundary.structural_parameters)
            .enumerate()
        {
            if formal.position as usize != lane {
                return None;
            }
            let authored = formals.get(source_pos)?;
            collector.collect_formal(formal, authored.type_reference, root_env)?;
        }
        Some(collector)
    }

    fn fresh_elided(&mut self) -> Region {
        let region = Region::Elided(self.next_elided);
        self.next_elided += 1;
        region
    }

    fn resolve_elided(&mut self) -> Option<Region> {
        match self.elision {
            ElisionMode::Input | ElisionMode::Result(None) => Some(self.fresh_elided()),
            ElisionMode::Result(Some(only)) => Some(only),
            ElisionMode::Ambiguous => None,
        }
    }

    fn result_elision_mode(
        &self,
        signature: &StateSignature,
        root_env: &[LifetimeBinding],
    ) -> ElisionMode {
        let declaration = self
            .accepted
            .source()
            .lifetime_declaration_owner(signature.symbol);
        select_result_elision_mode(
            self.next_elided,
            root_env
                .iter()
                .filter(|binding| binding.identity.declaration == declaration)
                .map(|binding| binding.region),
        )
    }

    fn resolve_lifetime_slot(
        &mut self,
        reference: TypeReferenceHandle,
        slot: usize,
        lifetime: Option<&Identifier>,
        env: &[LifetimeBinding],
    ) -> Option<Region> {
        match lifetime {
            Some(name) => {
                let source = self.accepted.source();
                let resolved = source
                    .operand_lifetimes(reference)
                    .get(slot)
                    .copied()
                    .filter(|identity| identity.declaration.is_valid())
                    .or_else(|| {
                        let owner = source.operand_lifetime_owner(reference);
                        owner
                            .is_valid()
                            .then(|| lifetime_parameter_identity(source, owner, name.as_str()))
                            .flatten()
                    });
                if let Some(identity) = resolved {
                    if let Some(region) = env.iter().rev().find_map(|binding| {
                        (binding.identity == identity).then_some(binding.region)
                    }) {
                        return Some(region);
                    }
                    return Some(parameter_region(identity));
                }
                env.iter()
                    .rev()
                    .find_map(|binding| (&binding.name == name).then_some(binding.region))
            }
            None => self.resolve_elided(),
        }
    }

    fn record_stored(&mut self, target: WalkTarget, region: Region, access: StructuralAccess) {
        match target {
            WalkTarget::Input(lane) => self.inputs.push((
                region,
                BoundaryLifetimeDependency::Stored {
                    argument_index: lane,
                    path: self.path.clone(),
                    access,
                },
            )),
            WalkTarget::Result => self.results.push((region, self.path.clone())),
        }
    }

    fn collect_formal(
        &mut self,
        formal: &StructuralParameterDeclaration,
        reference: TypeReferenceHandle,
        env: &[LifetimeBinding],
    ) -> Option<()> {
        let table = self.accepted.source();
        if !table.contains_type_reference(reference) {
            return None;
        }
        let reference = table.unconstrained_type_reference(reference);
        let stored_view_carrier = self
            .accepted
            .module()
            .structural_type(formal.structural_type)
            .is_some_and(|decl| {
                matches!(
                    decl.shape,
                    StructuralTypeShape::ElementView {
                        access: Some(_),
                        ..
                    } | StructuralTypeShape::ByteSequence(
                        ByteSequenceCarrier::BorrowedView { access: Some(_) }
                            | ByteSequenceCarrier::BoundedView {
                                access: Some(_),
                                ..
                            }
                    )
                )
            });
        if formal.access != StructuralAccess::Owned && !stored_view_carrier {
            let TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } = table.type_reference(reference)
            else {
                return None;
            };
            if structural_access(*access) != formal.access {
                return None;
            }
            let region = self.resolve_lifetime_slot(reference, 0, lifetime.as_ref(), env)?;
            self.inputs.push((
                region,
                BoundaryLifetimeDependency::Referent {
                    argument_index: formal.position,
                    access: formal.access,
                },
            ));
            let referee = table.unconstrained_type_reference(*referee);
            if let TypeReferenceNode::Slice { element_type } = table.type_reference(referee) {
                return self.collect_slice_elements(
                    WalkTarget::Input(formal.position),
                    formal.structural_type,
                    *element_type,
                    env,
                );
            }
            self.walk_storage(
                WalkTarget::Input(formal.position),
                formal.structural_type,
                referee,
                env,
            )
        } else {
            self.walk_storage(
                WalkTarget::Input(formal.position),
                formal.structural_type,
                reference,
                env,
            )
        }
    }

    fn collect_slice_elements(
        &mut self,
        target: WalkTarget,
        storage: StructuralTypeId,
        element_type: TypeReferenceHandle,
        env: &[LifetimeBinding],
    ) -> Option<()> {
        match &self.accepted.module().structural_type(storage)?.shape {
            StructuralTypeShape::ElementView { element, .. } => {
                let depth = self.path.len();
                self.path.push(StructuralPathSegment::AllElements);
                self.walk_storage(target, *element, element_type, env)?;
                self.path.truncate(depth);
                Some(())
            }
            StructuralTypeShape::ByteSequence(
                ByteSequenceCarrier::BorrowedView { .. } | ByteSequenceCarrier::BoundedView { .. },
            ) => Some(()),
            _ => None,
        }
    }

    fn walk_storage(
        &mut self,
        target: WalkTarget,
        storage: StructuralTypeId,
        reference: TypeReferenceHandle,
        env: &[LifetimeBinding],
    ) -> Option<()> {
        let source = self.accepted.source();
        let table = source;
        if !table.contains_type_reference(reference) {
            return None;
        }
        let reference = table.unconstrained_type_reference(reference);
        let module = self.accepted.module();
        let types = &module.types.structural_types;
        if terminal_semantics::borrowed_result_leaves(
            types.iter(),
            storage,
            StructuralMultiplicity::Unrestricted,
            0,
        )
        .is_ok()
        {
            return Some(());
        }
        match table.type_reference(reference) {
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } => {
                let expected = structural_access(*access);
                let region = self.resolve_lifetime_slot(reference, 0, lifetime.as_ref(), env)?;
                let shape = &module.structural_type(storage)?.shape;
                let referee = table.unconstrained_type_reference(*referee);
                match shape {
                    StructuralTypeShape::Reference {
                        referent,
                        access: actual,
                    } if *actual == expected => {
                        self.record_stored(target, region, expected);
                        let depth = self.path.len();
                        self.path.push(StructuralPathSegment::Referent);
                        self.walk_storage(target, *referent, referee, env)?;
                        self.path.truncate(depth);
                        Some(())
                    }
                    StructuralTypeShape::ElementView {
                        element,
                        access: actual,
                    } if *actual == Some(expected) => {
                        let TypeReferenceNode::Slice { element_type } =
                            table.type_reference(referee)
                        else {
                            return None;
                        };
                        self.record_stored(target, region, expected);
                        let depth = self.path.len();
                        self.path.push(StructuralPathSegment::AllElements);
                        self.walk_storage(target, *element, *element_type, env)?;
                        self.path.truncate(depth);
                        Some(())
                    }
                    StructuralTypeShape::ByteSequence(
                        ByteSequenceCarrier::BorrowedView {
                            access: Some(actual),
                        }
                        | ByteSequenceCarrier::BoundedView {
                            access: Some(actual),
                            ..
                        },
                    ) if *actual == expected
                        && matches!(
                            table.type_reference(referee),
                            TypeReferenceNode::Slice { .. }
                        ) =>
                    {
                        self.record_stored(target, region, expected);
                        Some(())
                    }
                    _ => None,
                }
            }
            TypeReferenceNode::FixedArray { element_type, .. } => {
                match &module.structural_type(storage)?.shape {
                    StructuralTypeShape::FixedArray { element, .. } => {
                        let depth = self.path.len();
                        self.path.push(StructuralPathSegment::AllElements);
                        self.walk_storage(target, *element, *element_type, env)?;
                        self.path.truncate(depth);
                        Some(())
                    }
                    _ => None,
                }
            }
            TypeReferenceNode::Named { .. } | TypeReferenceNode::Generic { .. } => {
                let data = declared_data(self.accepted, storage, reference)?;
                if !self.data_retained(data) {
                    return None;
                }
                if !self.active.insert(storage) {
                    return None;
                }
                let child_env = self.data_lifetime_env(data, reference, env)?;
                let records = self.accepted.source_records();
                let owner =
                    &records[lookup_sorted_by_key(records, &storage, |row| row.record).ok()?];
                let declaration = module.structural_type(storage)?;
                // A record whose lifetimes no stored reference carries, such
                // as `Pending<'source> { slot: u64; }`, still retains them as
                // a whole: its borrowed leaf is the record itself, with shared
                // access, as `borrowed_result_leaves` enumerates it. Each of
                // its own lifetime arguments anchors that leaf.
                if declaration.has_erased_lifetimes {
                    if data.lifetime_parameters.is_empty() {
                        return None;
                    }
                    for binding in &child_env {
                        self.record_stored(target, binding.region, StructuralAccess::SharedBorrow);
                    }
                }
                let members = source.data_members(data);
                for (case, field) in declaration.shape.fields_with_case() {
                    let Some(child) = field.field_type.as_structural() else {
                        continue;
                    };
                    let coordinate = owner.fields.iter().find(|row| row.field == field.id)?;
                    let authored = source
                        .data_member_fields(members)
                        .find(|row| row.symbol == coordinate.declaration)?
                        .type_reference;
                    let depth = self.path.len();
                    if let Some(case) = case {
                        self.path.push(StructuralPathSegment::Case(case.id));
                    }
                    self.path.push(StructuralPathSegment::Field(field.identity));
                    self.walk_storage(target, child, authored, &child_env)?;
                    self.path.truncate(depth);
                }
                self.active.remove(storage);
                Some(())
            }
            TypeReferenceNode::Unit => Some(()),
            _ => None,
        }
    }

    fn data_retained(&self, data: &DataDefinition) -> bool {
        let source = self.accepted.source();
        let retained = |definition: &DataDefinition| {
            let visible = definition.is_public
                || (self.private_owner.is_some()
                    && source.symbols.symbol_package_identity(definition.symbol)
                        == self.private_owner);
            visible
                && definition.supply_mode == DataSupplyMode::CheckedShape
                && definition.conformance_bounds.is_empty()
                && definition.quotient.is_none()
        };
        if !retained(data) {
            return false;
        }
        if let Some(instance) = data.generic_instance {
            let TypeReferenceNode::Generic { base_symbol, .. } = source.type_reference(instance)
            else {
                return false;
            };
            return source
                .unique_data_definition_by_symbol(*base_symbol)
                .is_some_and(retained);
        }
        true
    }

    fn data_lifetime_env(
        &mut self,
        data: &DataDefinition,
        reference: TypeReferenceHandle,
        env: &[LifetimeBinding],
    ) -> Option<Vec<LifetimeBinding>> {
        let lifetime_arguments = match self.accepted.source().type_reference(reference) {
            TypeReferenceNode::Generic {
                lifetime_arguments, ..
            } => lifetime_arguments.as_slice(),
            TypeReferenceNode::Named { .. } => &[],
            _ => return None,
        };
        if data.lifetime_parameters.is_empty() {
            if !lifetime_arguments.is_empty() {
                return None;
            }
            return Some(if data.generic_instance.is_some() {
                env.to_vec()
            } else {
                Vec::new()
            });
        }
        let declaration = self
            .accepted
            .source()
            .lifetime_declaration_owner(data.symbol);
        if lifetime_arguments.len() == data.lifetime_parameters.len() {
            let mut mapped = Vec::with_capacity(data.lifetime_parameters.len());
            for (ordinal, (parameter, argument)) in data
                .lifetime_parameters
                .iter()
                .zip(lifetime_arguments)
                .enumerate()
            {
                let region = self.resolve_lifetime_slot(reference, ordinal, Some(argument), env)?;
                mapped.push(LifetimeBinding {
                    name: parameter.clone(),
                    identity: LifetimeParameterIdentity {
                        declaration,
                        ordinal,
                    },
                    region,
                });
            }
            Some(mapped)
        } else if lifetime_arguments.is_empty() {
            let mut mapped = Vec::with_capacity(data.lifetime_parameters.len());
            for (ordinal, parameter) in data.lifetime_parameters.iter().enumerate() {
                let region = self.resolve_elided()?;
                mapped.push(LifetimeBinding {
                    name: parameter.clone(),
                    identity: LifetimeParameterIdentity {
                        declaration,
                        ordinal,
                    },
                    region,
                });
            }
            Some(mapped)
        } else {
            None
        }
    }
}

pub(super) fn structural_access(access: ReferenceAccess) -> StructuralAccess {
    match access {
        ReferenceAccess::Shared => StructuralAccess::SharedBorrow,
        ReferenceAccess::Mutable => StructuralAccess::MutableBorrow,
        ReferenceAccess::WriteOnly => StructuralAccess::WriteOnlyBorrow,
    }
}

fn select_result_elision_mode(
    next_elided: usize,
    declared_regions: impl IntoIterator<Item = Region>,
) -> ElisionMode {
    let mut candidate_count = next_elided;
    let mut single_region = (next_elided == 1).then_some(Region::Elided(0));
    for region in declared_regions {
        candidate_count += 1;
        if candidate_count > 1 {
            return ElisionMode::Ambiguous;
        }
        single_region = Some(region);
    }
    match candidate_count {
        0 => ElisionMode::Result(None),
        1 => ElisionMode::Result(single_region),
        _ => ElisionMode::Ambiguous,
    }
}

fn declared_storage_path(
    path: &[StructuralPathSegment],
) -> std::borrow::Cow<'_, [StructuralPathSegment]> {
    if !path
        .iter()
        .any(|segment| matches!(segment, StructuralPathSegment::FixedIndex(_)))
    {
        return std::borrow::Cow::Borrowed(path);
    }
    std::borrow::Cow::Owned(
        path.iter()
            .map(|segment| match segment {
                StructuralPathSegment::FixedIndex(_) => StructuralPathSegment::AllElements,
                segment => segment.clone(),
            })
            .collect(),
    )
}

fn boundary_output_dependencies(
    types: &[StructuralTypeDeclaration],
    parameters: &[StructuralParameterDeclaration],
    inputs: &[(Region, BoundaryLifetimeDependency)],
) -> Option<Vec<BoundaryLifetimeDependency>> {
    let mut dependencies = Vec::new();
    for (_, input) in inputs {
        let BoundaryLifetimeDependency::Stored {
            argument_index,
            path,
            ..
        } = input
        else {
            dependencies.push(input.clone());
            continue;
        };
        let parameter = parameters
            .get(*argument_index as usize)
            .filter(|parameter| parameter.position == *argument_index)?;
        if parameter.access == StructuralAccess::WriteOnlyBorrow {
            continue;
        }
        for slot in boundary_lifetime_slots(types, parameter, path).ok()? {
            let path = descriptor_path(types, parameter.structural_type, &slot.path)?;
            let access = boundary_descriptor_access(types, parameter, &path)?;
            dependencies.push(BoundaryLifetimeDependency::Stored {
                argument_index: *argument_index,
                path,
                access,
            });
        }
    }
    dependencies.sort_unstable();
    dependencies.dedup();
    Some(dependencies)
}

fn first_sorted_index_by<T>(slice: &[T], mut is_less: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = slice.first() else {
        return 0;
    };
    if !is_less(first) {
        return 0;
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_less(&slice[last_index]) {
        return slice.len();
    }
    if last_index == 1 || is_less(&slice[last_index - 1]) {
        return last_index;
    }
    1 + slice[1..last_index].partition_point(is_less)
}

fn lookup_sorted_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match key(first).cmp(target) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match key(&slice[last_index]).cmp(target) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by_key(target, key) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn declared_storage_path_borrows_when_no_fixed_index_and_normalizes_when_present() {
        let plain = vec![
            StructuralPathSegment::Referent,
            StructuralPathSegment::AllElements,
        ];
        assert!(matches!(
            declared_storage_path(&plain),
            std::borrow::Cow::Borrowed(_)
        ));
        let indexed = vec![
            StructuralPathSegment::Referent,
            StructuralPathSegment::FixedIndex(3),
        ];
        let normalized = declared_storage_path(&indexed);
        assert!(matches!(normalized, std::borrow::Cow::Owned(_)));
        assert_eq!(
            normalized.as_ref(),
            &[
                StructuralPathSegment::Referent,
                StructuralPathSegment::AllElements,
            ]
        );
    }

    #[test]
    fn result_elision_mode_handles_zero_single_and_ambiguous_candidates() {
        assert!(matches!(
            select_result_elision_mode(0, []),
            ElisionMode::Result(None)
        ));
        assert!(matches!(
            select_result_elision_mode(1, []),
            ElisionMode::Result(Some(Region::Elided(0)))
        ));
        let declared = Region::Parameter(1, 2, 0);
        assert!(matches!(
            select_result_elision_mode(0, [declared]),
            ElisionMode::Result(Some(region)) if region == declared
        ));
        assert!(matches!(
            select_result_elision_mode(1, [declared]),
            ElisionMode::Ambiguous
        ));
        assert!(matches!(
            select_result_elision_mode(0, [declared, Region::Parameter(1, 2, 1)]),
            ElisionMode::Ambiguous
        ));
    }

    #[test]
    fn group_result_lifetimes_merges_regions_per_path_and_groups_sorted_paths() {
        let first_region = Region::Elided(0);
        let second_region = Region::Elided(1);
        let first_dep = BoundaryLifetimeDependency::Referent {
            argument_index: 0,
            access: StructuralAccess::SharedBorrow,
        };
        let second_dep = BoundaryLifetimeDependency::Referent {
            argument_index: 1,
            access: StructuralAccess::MutableBorrow,
        };
        let mut sorted_inputs = vec![
            (first_region, first_dep.clone()),
            (second_region, second_dep.clone()),
        ];
        sorted_inputs.sort_unstable();
        let results = vec![
            (second_region, vec![StructuralPathSegment::AllElements]),
            (first_region, vec![StructuralPathSegment::Referent]),
            (second_region, vec![StructuralPathSegment::Referent]),
            (first_region, vec![StructuralPathSegment::AllElements]),
        ];
        let grouped = group_result_lifetimes(&sorted_inputs, results);
        assert_eq!(grouped.len(), 1);
        assert_eq!(grouped[0].inputs, vec![first_dep, second_dep]);
        assert_eq!(
            grouped[0].results,
            vec![
                vec![StructuralPathSegment::AllElements],
                vec![StructuralPathSegment::Referent],
            ]
        );
    }
}
