// Support file for `packages`: recovers concrete local lender homes for hidden
// package references so handbacks, call write effects, and opened calls can
// verify availability against the original typed initializers.
use super::*;
use crate::descriptor_lifetimes::{DescriptorLocation, DescriptorPosition};
use crate::descriptor_results::{DescriptorAnalysis, DescriptorCallOrigin};
use semantic_vocabulary::PlaceId;

pub(crate) fn local_mutable_field_homes(
    module: &TerminalModule,
    machine: &TerminalMachine,
    at: DescriptorPosition,
    references: &mut DescriptorAnalysis<'_>,
    source: PlaceId,
    path: &[StructuralPathSegment],
    checked: Option<&CheckedPackageSites>,
) -> Option<Vec<(PlaceId, Vec<StructuralPathSegment>)>> {
    if module.execution.packages.schemas.is_empty() || path.is_empty() {
        return None;
    }
    let root = machine.structural_place_type(source)?;
    let member =
        fields::hidden_reference_field_indexed(module, references.type_index(), root, path)?;
    if member.access != StructuralAccess::MutableBorrow {
        return None;
    }
    let replayed;
    let checked = match checked {
        Some(checked) => checked,
        None => {
            replayed = check_package_sites_indexed(module, references.type_index()).ok()?;
            &replayed
        }
    };
    field_homes(
        module,
        machine,
        at,
        references,
        (source, path),
        member,
        checked,
    )
}

// Match every local reference home of `(source, path)` against the concrete
// `EstablishRecord` initializers of `member.record`, bailing out on runtime
// indices because a dynamic offset cannot pin a fixed cell statically.
fn field_homes(
    _module: &TerminalModule,
    machine: &TerminalMachine,
    at: DescriptorPosition,
    references: &mut DescriptorAnalysis<'_>,
    (source, path): (PlaceId, &[StructuralPathSegment]),
    member: fields::HiddenReferenceField<'_>,
    checked: &CheckedPackageSites,
) -> Option<Vec<(PlaceId, Vec<StructuralPathSegment>)>> {
    if member
        .path
        .iter()
        .any(|step| step.runtime_index().is_some())
    {
        return None;
    }
    let root = machine.structural_place_type(source)?;
    let slot = references
        .type_index()
        .descriptor_location(source, root, path, None)?;
    let homes = references.local_reference_homes(machine.id, at, &slot)?;
    let mut pending: Vec<_> = homes.iter().collect();
    pending.sort_unstable();
    pending.dedup();
    let mut input_path = Vec::new();
    for block in &machine.blocks {
        for (ordinal, operation) in block.operations.iter().enumerate() {
            let OperationKind::EstablishRecord { fields } = &operation.kind else {
                continue;
            };
            if !operation
                .result
                .structural()
                .is_some_and(|result| !(result.structural_type != member.record))
            {
                continue;
            }
            let concrete = checked
                .field_type(machine.id, operation.id, member.field)?
                .as_structural()?;
            let concrete_reference_id =
                crate::inline_descriptor_type(references.type_index(), concrete, member.path)?.id;
            let argument = fields
                .iter()
                .find(|initializer| initializer.field == member.field)?
                .value
                .as_structural()?;
            input_path.clear();
            input_path.extend_from_slice(&argument.path);
            input_path.extend_from_slice(member.path);
            let input = references.type_index().descriptor_location(
                argument.place,
                machine.structural_place_type(argument.place)?,
                &input_path,
                None,
            )?;
            let cut = (block.id, u32::try_from(ordinal).ok()?);
            if references.match_reference_initializer(
                machine.id,
                cut,
                &input,
                concrete_reference_id,
                &mut pending,
            )? {
                return Some(homes);
            }
        }
    }
    None
}

/// A conservative call effect can invalidate the hidden state reached through
/// its mutable package argument. Resolve the complete set of local lenders
/// captured by that field. Unknown captures keep the ordinary refusal.
pub fn local_call_write_origins(
    module: &TerminalModule,
    machine: &TerminalMachine,
    at: DescriptorPosition,
    references: &mut DescriptorAnalysis<'_>,
    location: &DescriptorLocation,
) -> Option<Vec<DescriptorCallOrigin>> {
    if module.execution.packages.schemas.is_empty() {
        return None;
    }
    let operation = machine
        .block(&at.0)?
        .operations
        .get(usize::try_from(at.1).ok()?)?;
    let root = machine.structural_place_type(location.root)?;
    let path = references
        .type_index()
        .descriptor_path(root, &location.path)?;
    let (StructuralPathSegment::Referent, carrier) = path.split_last()? else {
        return None;
    };
    let (_, package) = carrier.split_last()?;
    let written_argument = terminal_psi::call_structural_arguments(&operation.kind)
        .iter()
        .any(|arg| {
            if arg.place == location.root
                && arg.access == StructuralAccess::MutableBorrow
                && (package.starts_with(&arg.path) || path == arg.path)
            {
                return true;
            }
            let Some(arg_root) = machine.structural_place_type(arg.place) else {
                return false;
            };
            let argument_location = {
                let type_index = references.type_index();
                let Ok(arg_path) = crate::resolved_structural_path(type_index, arg_root, &arg.path)
                else {
                    return false;
                };
                let Some(arg_type) = type_index.descriptor_location_type(arg_root, &arg_path)
                else {
                    return false;
                };
                let Some(decl) = type_index.find(arg_type) else {
                    return false;
                };
                if !matches!(
                    decl.shape,
                    terminal_psi::StructuralTypeShape::ElementView {
                        access: Some(StructuralAccess::MutableBorrow),
                        ..
                    }
                ) {
                    return false;
                }
                DescriptorLocation {
                    root: arg.place,
                    path: arg_path,
                }
            };
            references
                .symbolic_source_origins(machine.id, at, &argument_location)
                .into_iter()
                .flatten()
                .any(|origin| {
                    let crate::descriptor_results::DescriptorSourceOrigin::Backing(
                        DescriptorCallOrigin::Argument { source, projection },
                    ) = origin
                    else {
                        return false;
                    };
                    if source != location.root {
                        return false;
                    }
                    let Some(backing_path) = projection
                        .captured_storage_path()
                        .or_else(|| projection.enclosing_storage().map(|region| region.path))
                    else {
                        return false;
                    };
                    package.starts_with(&backing_path) || path == backing_path
                })
        });
    if !written_argument {
        return None;
    }
    local_mutable_field_homes(
        module,
        machine,
        at,
        references,
        location.root,
        carrier,
        None,
    )?
    .into_iter()
    .map(|(source, path)| {
        // A runtime index would need its original evaluation point to
        // identify the same cell after the call.
        (!path.iter().any(|segment| segment.runtime_index().is_some())).then(|| {
            DescriptorCallOrigin::Argument {
                source,
                projection: crate::borrowed_storage::Projection::new(&path),
            }
        })
    })
    .collect()
}

/// The concrete local address of each checked package reference used by this
/// invocation. A reference read from an incoming package can remain symbolic.
/// A local input contributes an address only after its actual captured home
/// has been recovered from the corresponding typed construction.
pub(crate) fn opened_call_homes(
    module: &TerminalModule,
    checked: &CheckedPackageSites,
    machine: MachineId,
    operation: OperationId,
    at: DescriptorPosition,
    references: &mut DescriptorAnalysis<'_>,
) -> Vec<(DescriptorLocation, DescriptorLocation)> {
    let mut homes = Vec::new();
    if checked.invocation_contract(machine, operation).is_none() {
        return homes;
    }
    let Some(machine) = module.machine(machine) else {
        return homes;
    };
    let Some(operation) = machine.operation(operation) else {
        return homes;
    };
    let OperationKind::CallMachine {
        structural_arguments,
        ..
    } = &operation.kind
    else {
        return homes;
    };
    for (argument_index, argument) in structural_arguments.iter().enumerate() {
        if checked
            .borrowed_argument(machine.id, operation.id, argument_index)
            .is_none()
        {
            continue;
        }
        let Some((StructuralPathSegment::Referent, carrier)) = argument.path.split_last() else {
            continue;
        };
        let Some(arg_root) = machine.structural_place_type(argument.place) else {
            continue;
        };
        let Some(member) = fields::hidden_reference_field_indexed(
            module,
            references.type_index(),
            arg_root,
            carrier,
        ) else {
            continue;
        };
        let Some(targets) = field_homes(
            module,
            machine,
            at,
            references,
            (argument.place, carrier),
            member,
            checked,
        )
        .or_else(|| {
            let slot = references.type_index().descriptor_location(
                argument.place,
                arg_root,
                carrier,
                None,
            )?;
            super::returned::local_result_homes(
                module,
                machine,
                references.source_rows(),
                references,
                at,
                &slot,
            )
        }) else {
            continue;
        };
        let [(source, path)] = targets.as_slice() else {
            continue;
        };
        if path.iter().any(|step| step.runtime_index().is_some()) {
            continue;
        }
        let type_index = references.type_index();
        let input = type_index.descriptor_location(argument.place, arg_root, &argument.path, None);
        let backing = machine
            .structural_place_type(*source)
            .and_then(|root| type_index.descriptor_location(*source, root, path, None));
        if let (Some(input), Some(backing)) = (input, backing) {
            homes.push((input, backing));
        }
    }
    homes
}
