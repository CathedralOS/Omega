// Public reference-result lifetime contracts for selected calls, bodiless
// requirements, and runtime callables.
//
// Selected and rigid calls must retain every backing source the public
// lifetime allows, even when a concrete implementing body always returns one
// input. Both read the single declared account on `MachineContract::result_lifetimes`
// (selected calls via their public header and closed conformance schema in
// `definition.rs`; rigid calls via the bodiless requirement itself; runtime
// callables via `callable_reference_result`). `DeclaredReferenceResult`
// validates that the declared lifetime groups partition the exact borrowed
// result frontier, translates each group's input dependencies into
// `TerminalDynamicReferenceRegion`s, and checks implementing bodies' actual
// returned origins against those public bounds (`validate_actual_sources`,
// `validate_actual_result`).

// This module only borrows and validates public lifetime headers. It never
// publishes new results, grants backing permissions, or lets a concrete
// body's narrower `reference_sources` replace the public header's lifetime
// groups.

use std::borrow::Cow;

use semantic_vocabulary::{ContractId, MachineId, StructuralTypeId};
use terminal_psi::{
    BoundaryLifetimeDependency, BoundaryMachineResult, BoundaryStructuralResultDeclaration,
    DeclaredResultLifetime, MachineContract, ReferenceResultShape, StructuralAccess,
    StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
    TerminalCallableContract, TerminalDynamicReferenceOrigin, TerminalDynamicReferenceRegion,
    TerminalMachineResult, TerminalModule,
};

mod definition;

/// Recover the groups described by the original signature using the lowered
/// boundary’s structural parameters and result.
pub fn boundary_result_lifetimes_from_signature(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    lifetimes: usize,
    parameters: &[String],
    result: &str,
) -> Result<Vec<DeclaredResultLifetime>, &'static str> {
    let terminal_psi::BoundaryMachineResult::Structural(output) = &boundary.result else {
        return Err("a result lifetime requires a structural boundary result");
    };
    if !boundary.has_valid_parameter_order() || parameters.len() != boundary.parameter_order.len() {
        return Err("boundary lifetime signature differs from its published formal namespace");
    }
    let formals = boundary
        .parameter_positions(terminal_psi::BoundaryParameterKind::Structural)
        .zip(&boundary.structural_parameters)
        .map(|(position, formal)| (position, formal.structural_type, formal.access));
    definition::signature_result_lifetimes(
        module,
        u32::try_from(lifetimes).map_err(|_| "boundary lifetime namespace exceeds u32")?,
        parameters,
        result,
        output.structural_type,
        formals,
    )
}

enum ReferenceTypeIndex<'module> {
    Owned(crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'module>),
    Borrowed(&'module crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'module>),
}

impl<'module> std::ops::Deref for ReferenceTypeIndex<'module> {
    type Target = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'module>;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Owned(index) => index,
            Self::Borrowed(index) => index,
        }
    }
}

/// A call's public reference result: the declared lifetime groups of the
/// contract it invokes, validated against that contract's result frontier.
pub struct DeclaredReferenceResult<'module> {
    type_index: ReferenceTypeIndex<'module>,
    contract: &'module MachineContract,
    groups: &'module [DeclaredResultLifetime], // Canonical, strictly sorted lifetime groups from `contract.result_lifetimes`.
    leaves: usize, // Total count of borrowed result leaves across `groups`; must match `borrowed_result_leaves`.
}

/// The public result of a call when one is declared rather than formed by a
/// body the caller can see: a selected call (`required` names its public
/// header) or a rigid call reaching a bodiless requirement. `None` means the
/// callee's actual body origins govern.
pub(crate) fn public_reference_result(
    module: &TerminalModule,
    caller: MachineId,
    callee: MachineId,
    required: Option<ContractId>,
) -> Result<Option<DeclaredReferenceResult<'_>>, &'static str> {
    match required {
        Some(required) => selected_reference_result(module, caller, callee, required).map(Some),
        None => requirement_reference_result(module, callee),
    }
}

pub(crate) fn public_reference_result_indexed<'module>(
    module: &'module TerminalModule,
    type_index: &'module crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'module>,
    caller: MachineId,
    callee: MachineId,
    required: Option<ContractId>,
) -> Result<Option<DeclaredReferenceResult<'module>>, &'static str> {
    match required {
        Some(required) => {
            selected_reference_result_indexed(module, type_index, caller, callee, required)
                .map(Some)
        }
        None => {
            let machine = module
                .machine(callee)
                .ok_or("requirement reference call has no callee declaration")?;
            requirement_reference_result_for_machine_indexed(type_index, machine)
        }
    }
}

pub fn selected_reference_result(
    module: &TerminalModule,
    caller: MachineId,
    callee: MachineId,
    required: ContractId,
) -> Result<DeclaredReferenceResult<'_>, &'static str> {
    selected_reference_result_with_index(
        module,
        ReferenceTypeIndex::Owned(
            crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(
                &module.types.structural_types,
            ),
        ),
        caller,
        callee,
        required,
    )
}

pub(crate) fn selected_reference_result_indexed<'module>(
    module: &'module TerminalModule,
    type_index: &'module crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'module>,
    caller: MachineId,
    callee: MachineId,
    required: ContractId,
) -> Result<DeclaredReferenceResult<'module>, &'static str> {
    selected_reference_result_with_index(
        module,
        ReferenceTypeIndex::Borrowed(type_index),
        caller,
        callee,
        required,
    )
}

fn selected_reference_result_with_index<'module>(
    module: &'module TerminalModule,
    type_index: ReferenceTypeIndex<'module>,
    caller: MachineId,
    callee: MachineId,
    required: ContractId,
) -> Result<DeclaredReferenceResult<'module>, &'static str> {
    let contract = module
        .invocation_machine_contract(callee, Some(required))
        .ok_or("selected reference call has no exact public header and body association")?;
    let dispatch = contract
        .selected_application
        .as_ref()
        .ok_or("selected reference call has no original public application")?;
    let applications = crate::closed_conformances::dispatch_applications(module);
    let application =
        crate::closed_conformances::dispatch_application(&applications, caller, dispatch, callee)?;
    if !application.static_applications.iter().any(|method| {
        method.public_requirement_identity == dispatch.public_requirement_identity
            && method.realization_identity == dispatch.realization_identity
            && method.source_callable_identity == dispatch.realization_callable_identity
            && method.callable == terminal_psi::TargetMachineCallable::Machine(callee)
    }) {
        return Err("selected reference call lost its exact declared method tuple");
    }
    let schema = unique_matching_schema(
        &application.schemas,
        dispatch.declaring_trait_identity,
        dispatch.public_requirement_identity,
        dispatch.requirement_identity,
        dispatch.realization_identity,
    )?;
    let declared = declared_reference_result_indexed(type_index, contract)?;
    if definition::result_lifetimes(module, contract, schema)? != declared.groups {
        return Err("selected result lifetimes differ from the original public definition");
    }
    Ok(declared)
}

/// `None` when `callee` has a body, whose actual origins and writes govern.
/// A bodiless requirement uses its public account even when it returns no
/// borrowed value: its write authority must not become an absent body walk.
pub(crate) fn requirement_reference_result(
    module: &TerminalModule,
    callee: MachineId,
) -> Result<Option<DeclaredReferenceResult<'_>>, &'static str> {
    let machine = module
        .machine(callee)
        .ok_or("requirement reference call has no callee declaration")?;
    requirement_reference_result_for_machine(&module.types.structural_types, machine)
}

pub(crate) fn requirement_reference_result_for_machine<'module>(
    types: &'module [StructuralTypeDeclaration],
    machine: &'module terminal_psi::TerminalMachine,
) -> Result<Option<DeclaredReferenceResult<'module>>, &'static str> {
    if !machine.blocks.is_empty() {
        return Ok(None);
    }
    let type_index = ReferenceTypeIndex::Owned(
        crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types),
    );
    requirement_reference_result_for_machine_with_index(type_index, machine)
}

pub(crate) fn requirement_reference_result_for_machine_indexed<'module>(
    type_index: &'module crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'module>,
    machine: &'module terminal_psi::TerminalMachine,
) -> Result<Option<DeclaredReferenceResult<'module>>, &'static str> {
    if !machine.blocks.is_empty() {
        return Ok(None);
    }
    requirement_reference_result_for_machine_with_index(
        ReferenceTypeIndex::Borrowed(type_index),
        machine,
    )
}

fn requirement_reference_result_for_machine_with_index<'module>(
    type_index: ReferenceTypeIndex<'module>,
    machine: &'module terminal_psi::TerminalMachine,
) -> Result<Option<DeclaredReferenceResult<'module>>, &'static str> {
    if machine.contract.result_lifetimes.is_none()
        && let Some(leaves) = static_shared_byte_view_only_result(&type_index, &machine.contract)
    {
        return Ok(Some(DeclaredReferenceResult {
            type_index,
            contract: &machine.contract,
            groups: &[],
            leaves,
        }));
    }
    let declared = declared_reference_result_indexed(type_index, &machine.contract)?;
    Ok(Some(declared))
}

/// Returns the number of result view leaves when `contract` takes no borrowed
/// storage and every borrowed leaf in its result is a shared byte view (such
/// as a static `+ Utf8` literal inside `BoundaryPlanResult`).
fn static_shared_byte_view_only_result(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    contract: &MachineContract,
) -> Option<usize> {
    let result = contract.result.structural()?;
    let no_borrowed_inputs = contract.structural_parameters.iter().all(|parameter| {
        parameter.access == StructuralAccess::Owned
            && crate::borrowed_result_leaves(
                types,
                parameter.structural_type,
                parameter.multiplicity,
                0,
            )
            .is_ok()
    });
    if !no_borrowed_inputs {
        return None;
    }
    let leaves = crate::borrowed_result_leaves(
        types,
        result.structural_type,
        result.multiplicity,
        usize::MAX,
    )
    .ok()?;
    if leaves.is_empty() {
        return None;
    }
    let all_shared_byte_views = leaves.iter().all(|leaf| {
        matches!(leaf.kind, crate::BorrowedResultLeafKind::View)
            && crate::runtime_structural_path_tip(types, result.structural_type, &leaf.path)
                .is_some_and(|tip| {
                    matches!(
                        tip.shape,
                        StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView {
                                access: Some(StructuralAccess::SharedBorrow),
                            }
                        )
                    )
                })
    });
    all_shared_byte_views.then_some(leaves.len())
}

fn declared_reference_result_indexed<'module>(
    type_index: ReferenceTypeIndex<'module>,
    contract: &'module MachineContract,
) -> Result<DeclaredReferenceResult<'module>, &'static str> {
    let groups = match contract.result_lifetimes.as_deref() {
        Some(groups) => groups,
        None => {
            // A result with no borrowed leaves has a uniquely empty lifetime
            // frontier. Prove that from its complete shape; an unresolved
            // borrowed result still refuses instead of fabricating origins.
            if let Some(result) = contract.result.structural() {
                crate::borrowed_result_leaves(
                    &*type_index,
                    result.structural_type,
                    result.multiplicity,
                    0,
                )
                .map_err(
                    |_| "public reference result has an unresolved declared lifetime frontier",
                )?;
            }
            &[]
        }
    };
    let leaves = validate_result_lifetime_groups(groups)?;
    let declared = DeclaredReferenceResult {
        type_index,
        contract,
        groups,
        leaves,
    };
    declared.validate()?;
    Ok(declared)
}

/// A runtime callable uses the same declared result account as an ordinary
/// public header. Its duplicate shape columns must agree, and the retired
/// spatial-only origins cannot replace the declared lifetime groups.
pub fn callable_reference_result<'module>(
    types: &'module [StructuralTypeDeclaration],
    callable: &'module TerminalCallableContract,
) -> Result<DeclaredReferenceResult<'module>, &'static str> {
    callable_reference_result_with_index(
        ReferenceTypeIndex::Owned(
            crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types),
        ),
        callable,
    )
}

pub(crate) fn callable_reference_result_indexed<'module>(
    type_index: &'module crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'module>,
    callable: &'module TerminalCallableContract,
) -> Result<DeclaredReferenceResult<'module>, &'static str> {
    callable_reference_result_with_index(ReferenceTypeIndex::Borrowed(type_index), callable)
}

fn callable_reference_result_with_index<'module>(
    type_index: ReferenceTypeIndex<'module>,
    callable: &'module TerminalCallableContract,
) -> Result<DeclaredReferenceResult<'module>, &'static str> {
    if callable.parameter_order != callable.proof.parameter_order
        || callable.scalar_parameters != callable.proof.parameters
        || callable.structural_parameters != callable.proof.structural_parameters
        || callable.proof_result != callable.proof.result
        || !callable
            .result
            .matches_machine_result(&callable.proof_result)
        || !callable.result_reference_regions.is_empty()
    {
        return Err("runtime result differs from its one declared lifetime account");
    }
    declared_reference_result_indexed(type_index, &callable.proof)
}

pub use terminal_psi::declared_lifetime_path_is_static;

pub(crate) fn validate_result_lifetime_groups(
    groups: &[DeclaredResultLifetime],
) -> Result<usize, &'static str> {
    if groups.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err("selected result lifetime groups are repeated or not canonical");
    }
    groups.iter().try_fold(0_usize, |count, group| {
        if group.results.is_empty()
            || group.inputs.windows(2).any(|pair| pair[0] >= pair[1])
            || group.results.windows(2).any(|pair| pair[0] >= pair[1])
        {
            return Err("selected result lifetime membership is repeated or not canonical");
        }
        if group
            .results
            .iter()
            .any(|result| !declared_lifetime_path_is_static(result))
            || group.inputs.iter().any(|input| match input {
                BoundaryLifetimeDependency::Referent { access, .. } => {
                    *access == StructuralAccess::Owned
                }
                BoundaryLifetimeDependency::Stored {
                    access,
                    path: stored,
                    ..
                } => {
                    *access == StructuralAccess::Owned || !declared_lifetime_path_is_static(stored)
                }
            })
        {
            return Err("selected result lifetime membership is not a static borrowed frontier");
        }
        count
            .checked_add(group.results.len())
            .ok_or("selected result lifetime frontier exceeds host positions")
    })
}

impl DeclaredReferenceResult<'_> {
    pub fn contract(&self) -> &MachineContract {
        self.contract
    }

    /// The body may choose one public source, but cannot return storage that
    /// the public lifetime never permits. Compare actual formation separately
    /// from the conservative input union retained by callers.
    pub fn validate_actual_sources(
        &self,
        parameters: &[terminal_psi::StructuralParameterDeclaration],
        mappings: &[terminal_psi::StructuralReferenceResultSource],
    ) -> Result<(), &'static str> {
        let result = self
            .contract
            .result
            .structural()
            .ok_or("selected reference body has no structural public result")?;
        let leaves = super::reference_origins::reference_leaves(
            &*self.type_index,
            result.structural_type,
            mappings.len(),
        )
        .ok_or("selected reference body omits a complete actual result frontier")?;
        if leaves.len() != mappings.len()
            || mappings.windows(2).any(|pair| pair[0].path >= pair[1].path)
            || leaves
                .iter()
                .zip(mappings)
                .any(|(leaf, mapping)| leaf.path != mapping.path)
        {
            return Err("selected reference body has another actual result frontier");
        }
        for mapping in mappings {
            if mapping.sources.is_empty() {
                return Err("selected reference body omits actual backing sources");
            }
            for source in &mapping.sources {
                let actual = source
                    .parameter()
                    .ok_or("selected reference backing needs its admitted producer resource")?;
                let position =
                    terminal_psi::structural_parameter_position(parameters, actual.place).ok_or(
                        "selected reference body returns storage outside its formal roster",
                    )?;
                let root = parameters[position].structural_type;
                let mut covered = false;
                for region in self.reference_regions(&mapping.path) {
                    let region = region?;
                    if region_argument(&region)? != position {
                        continue;
                    }
                    let allowed = terminal_psi::ReferenceOriginSource {
                        place: actual.place,
                        path: region
                            .source_path
                            .iter()
                            .cloned()
                            .map(terminal_psi::ReferenceOriginProjection::Exact)
                            .collect(),
                        extent: semantic_vocabulary::ReferenceOriginExtent::WithinRegion,
                        access: region.access,
                    };
                    if super::reference_origins::reference_origin_is_covered(
                        &*self.type_index,
                        root,
                        actual,
                        std::slice::from_ref(&allowed),
                    ) {
                        covered = true;
                        break;
                    }
                }
                if !covered {
                    return Err(
                        "selected implementation returns a reference outside its declared public lifetime",
                    );
                }
            }
        }
        Ok(())
    }

    /// Check a selected body's actual returned storage against the declared
    /// input regions. Descriptor copying does not authorize another input.
    pub(crate) fn validate_actual_result(
        &self,
        parameters: &[terminal_psi::StructuralParameterDeclaration],
        result: &terminal_psi::StructuralResultDeclaration,
        contents: &crate::descriptor_results::DescriptorResultContents,
    ) -> Result<(), &'static str> {
        let expected = self
            .contract
            .result
            .structural()
            .ok_or("callable body has no structural public result")?;
        if result.structural_type != expected.structural_type
            || result.multiplicity != expected.multiplicity
        {
            return Err("callable body changes the declared result carrier");
        }
        if self.type_index.contains_reference(result.structural_type) {
            let mappings = super::reference_origins::reference_result_contents_indexed(
                &self.type_index,
                parameters,
                result,
                contents,
            )?;
            self.validate_actual_sources(parameters, &mappings)?;
        }
        let region_count: usize = self
            .groups
            .iter()
            .map(|group| group.results.len().saturating_mul(group.inputs.len()))
            .sum();
        let mut regions = Vec::with_capacity(region_count);
        for group in self.groups {
            for path in &group.results {
                for region in self.reference_regions(path) {
                    regions.push(region?.into_owned());
                }
            }
        }
        super::reference_origins::descriptor_regions::validate_descriptor_result_regions(
            self.type_index.types(),
            parameters,
            result,
            &regions,
            &contents.slots,
        )
    }

    fn validate(&self) -> Result<(), &'static str> {
        let Some(result) = self.contract.result.structural() else {
            return if self.groups.is_empty() {
                Ok(())
            } else {
                Err("nonstructural public result advertises borrowed lifetime leaves")
            };
        };
        // This column records a checked body's actual origins. A public
        // header or bodiless requirement uses its declared lifetime groups;
        // copying an implementation's narrower row here is not authority.
        if !result.reference_sources.is_empty() {
            return Err("public reference result replaces declared lifetimes with body origins");
        }
        let leaves = crate::borrowed_result_leaves(
            &*self.type_index,
            result.structural_type,
            result.multiplicity,
            self.leaves,
        )?;
        if leaves.len() != self.leaves {
            return Err(
                "selected lifetime groups do not cover the complete public result frontier",
            );
        }
        for leaf in leaves {
            let mut groups = self
                .groups
                .iter()
                .filter(|group| contains_result_path(&group.results, &leaf.path));
            let group = groups
                .next()
                .ok_or("selected lifetime groups omit a public result leaf")?;
            if groups.next().is_some() {
                return Err("selected result leaf belongs to multiple declared lifetimes");
            }
            if group.inputs.is_empty() {
                return Err(
                    "selected caller-chosen result needs its admitted backing and retention",
                );
            }
            let output_access =
                output_leaf_access(&self.type_index, result.structural_type, &leaf.path)?;
            for input in &group.inputs {
                let region = declared_region_with_access(
                    &self.type_index,
                    self.contract,
                    input,
                    &leaf.path,
                    output_access,
                )?;
                let argument = region_argument(&region)?;
                super::reference_origins::result_regions::validate_input_region(
                    &*self.type_index,
                    self.contract.structural_parameters[argument].structural_type,
                    self.contract.structural_parameters[argument].access,
                    &region.source_path,
                    region.access,
                )?;
            }
        }
        Ok(())
    }

    fn region(
        &self,
        input: &BoundaryLifetimeDependency,
        path: &[StructuralPathSegment],
    ) -> Result<TerminalDynamicReferenceRegion, &'static str> {
        declared_region(&self.type_index, self.contract, input, path)
    }
}

fn output_leaf_access(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    result_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Result<StructuralAccess, &'static str> {
    let leaf = crate::runtime_structural_path_tip(types, result_type, path)
        .ok_or("selected lifetime output path has no canonical borrowed carrier")?;
    match leaf.shape {
        StructuralTypeShape::Reference { access, .. } => Ok(access),
        StructuralTypeShape::ElementView {
            access: Some(access),
            ..
        }
        | StructuralTypeShape::ByteSequence(
            terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: Some(access),
            }
            | terminal_psi::ByteSequenceCarrier::BoundedView {
                access: Some(access),
                ..
            },
        ) => Ok(access),
        _ => Err("selected lifetime output is not a declared borrowed descriptor"),
    }
}

/// One declared lifetime input as the input region a result leaf may borrow.
/// The region names storage the formal can supply at the leaf's access; it
/// is a public bound, never the storage a body actually returned.
fn declared_region(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    contract: &MachineContract,
    input: &BoundaryLifetimeDependency,
    path: &[StructuralPathSegment],
) -> Result<TerminalDynamicReferenceRegion, &'static str> {
    let result = contract
        .result
        .structural()
        .ok_or("selected result lifetime has no structural result")?;
    let access = output_leaf_access(types, result.structural_type, path)?;
    declared_region_with_access(types, contract, input, path, access)
}

fn declared_region_with_access(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    contract: &MachineContract,
    input: &BoundaryLifetimeDependency,
    path: &[StructuralPathSegment],
    access: StructuralAccess,
) -> Result<TerminalDynamicReferenceRegion, &'static str> {
    let (argument_index, mut source_path, supplied) = match input {
        BoundaryLifetimeDependency::Referent {
            argument_index,
            access,
        } => (*argument_index, Vec::new(), *access),
        BoundaryLifetimeDependency::Stored {
            argument_index,
            path,
            access,
        } => (*argument_index, path.clone(), *access),
    };
    let position = usize::try_from(argument_index)
        .map_err(|_| "selected lifetime input ordinal exceeds host positions")?;
    let parameter = contract
        .structural_parameters
        .get(position)
        .ok_or("selected lifetime input names no public structural formal")?;
    if !access.admits_referent(supplied) {
        return Err("selected reference result exceeds a possible input's declared access");
    }
    match input {
        BoundaryLifetimeDependency::Referent { .. } => {
            if parameter.access != supplied || parameter.access == StructuralAccess::Owned {
                return Err("selected lifetime referent is not that public borrowed formal");
            }
        }
        BoundaryLifetimeDependency::Stored { .. } => {
            let source =
                crate::runtime_structural_path_tip(types, parameter.structural_type, &source_path)
                    .ok_or("selected lifetime stored input has no canonical carrier")?;
            match source.shape {
                StructuralTypeShape::Reference { access, .. } if access == supplied => {
                    source_path.push(StructuralPathSegment::Referent);
                }
                StructuralTypeShape::ElementView {
                    access: Some(access),
                    ..
                }
                | StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(access),
                    }
                    | terminal_psi::ByteSequenceCarrier::BoundedView {
                        access: Some(access),
                        ..
                    },
                ) if access == supplied => {}
                StructuralTypeShape::BorrowingOpaque { .. } => {}
                _ => {
                    return Err(
                        "selected lifetime stored input differs from its declared descriptor",
                    );
                }
            }
        }
    }
    Ok(TerminalDynamicReferenceRegion {
        path: path.to_vec(),
        origin: TerminalDynamicReferenceOrigin::Parameter { argument_index },
        source_path,
        access,
    })
}

fn region_argument(region: &TerminalDynamicReferenceRegion) -> Result<usize, &'static str> {
    let TerminalDynamicReferenceOrigin::Parameter { argument_index } = region.origin else {
        return Err("declared lifetime input unexpectedly uses an invocation origin");
    };
    usize::try_from(argument_index)
        .map_err(|_| "selected lifetime input ordinal exceeds host positions")
}

/// The public header's result as a call-site shape reads it.
fn public_result(contract: &MachineContract) -> BoundaryMachineResult {
    match &contract.result {
        TerminalMachineResult::Unit => BoundaryMachineResult::Unit,
        TerminalMachineResult::Scalar(result) => BoundaryMachineResult::Scalar(result.value_type()),
        TerminalMachineResult::Structural(result) => {
            BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
                structural_type: result.structural_type,
                multiplicity: result.multiplicity,
                qualifications: result.qualifications.to_vec(),
                projected_qualifications: result.projected_qualifications.to_vec(),
            })
        }
    }
}

fn contains_result_path(
    results: &[Vec<StructuralPathSegment>],
    target: &[StructuralPathSegment],
) -> bool {
    let Some(first) = results.first() else {
        return false;
    };
    match target.cmp(first.as_slice()) {
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => {}
    }
    let last_index = results.len() - 1;
    match target.cmp(results[last_index].as_slice()) {
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => {}
    }
    if last_index <= 1 {
        return false;
    }
    results[1..last_index]
        .binary_search_by(|known| known.as_slice().cmp(target))
        .is_ok()
}

impl ReferenceResultShape for DeclaredReferenceResult<'_> {
    fn result(&self) -> Cow<'_, BoundaryMachineResult> {
        Cow::Owned(public_result(self.contract))
    }
    fn maximum_reference_leaves(&self) -> usize {
        self.leaves
    }
    fn reference_regions<'a>(
        &'a self,
        path: &'a [StructuralPathSegment],
    ) -> impl Iterator<Item = Result<Cow<'a, TerminalDynamicReferenceRegion>, &'static str>> + 'a
    {
        self.groups
            .iter()
            .filter(move |group| contains_result_path(&group.results, path))
            .flat_map(move |group| {
                group
                    .inputs
                    .iter()
                    .map(move |input| self.region(input, path).map(Cow::Owned))
            })
    }
    fn structural_parameter_count(&self) -> usize {
        self.contract.structural_parameters.len()
    }
    fn structural_parameter(&self, index: usize) -> Option<(StructuralTypeId, StructuralAccess)> {
        self.contract
            .structural_parameters
            .get(index)
            .map(|parameter| (parameter.structural_type, parameter.access))
    }
}

fn unique_matching_schema(
    schemas: &[terminal_psi::ClosedConformanceSchema],
    declaring_trait_identity: terminal_psi::TerminalIdentityIndex,
    public_requirement_identity: terminal_psi::TerminalIdentityIndex,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
    realization_identity: terminal_psi::TerminalIdentityIndex,
) -> Result<&terminal_psi::ClosedConformanceSchema, &'static str> {
    let mut matching = schemas.iter().filter(|schema| {
        schema.declaring_trait_identity == declaring_trait_identity
            && schema.public_requirement_identity == public_requirement_identity
            && schema.requirement_identity == requirement_identity
            && schema.realization_identity == realization_identity
    });
    let schema = matching
        .next()
        .ok_or("selected reference result lost its original public definition")?;
    if matching.next().is_some() {
        return Err("selected reference result has competing public definitions");
    }
    Ok(schema)
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_psi::{
        ClosedConformanceSchema, ClosedConformanceSchemaKind, NominalDeclarationIdentity,
        TerminalIdentityIndex,
    };

    fn schema_row(ids: [u32; 4], definition: u8) -> ClosedConformanceSchema {
        ClosedConformanceSchema {
            requirement_declaration: NominalDeclarationIdentity::new(TerminalIdentityIndex(ids[1])),
            declaring_trait_identity: TerminalIdentityIndex(ids[0]),
            public_requirement_identity: TerminalIdentityIndex(ids[1]),
            requirement_identity: TerminalIdentityIndex(ids[2]),
            realization_identity: TerminalIdentityIndex(ids[3]),
            definition: vec![definition],
            kind: ClosedConformanceSchemaKind::Nongeneric,
            lifetime_parameter_count: 0,
            parameter_kinds: Vec::new(),
            finite_tuples: None,
        }
    }

    #[test]
    fn unique_matching_schema_rejects_missing_and_competing_definitions() {
        let key = [1, 2, 3, 4].map(TerminalIdentityIndex);
        let first = schema_row([1, 2, 3, 4], 10);
        let other = schema_row([1, 2, 3, 5], 20);
        let competing = schema_row([1, 2, 3, 4], 30);

        assert_eq!(
            unique_matching_schema(&[], key[0], key[1], key[2], key[3]).unwrap_err(),
            "selected reference result lost its original public definition"
        );
        assert_eq!(
            unique_matching_schema(&[first.clone(), other], key[0], key[1], key[2], key[3])
                .unwrap()
                .definition,
            vec![10]
        );
        assert_eq!(
            unique_matching_schema(&[first, competing], key[0], key[1], key[2], key[3])
                .unwrap_err(),
            "selected reference result has competing public definitions"
        );
    }
}
