// Binds a callee's declared reference-result origins (machine or public
// callable) onto the caller's actual structural arguments.

use super::reference_origin_type;
use semantic_vocabulary::{ReferenceOriginExtent, StructuralTypeId};
use terminal_psi::TerminalDynamicReferenceOrigin;
use terminal_psi::{
    ReferenceOriginProjection, StructuralArgument, StructuralParameterDeclaration,
    StructuralPathSegment, StructuralReferenceResultSource,
};

pub enum ReferenceCallContract<'declaration> {
    Machine {
        parameters: &'declaration [StructuralParameterDeclaration], // Formal structural parameters of the target machine.
        sources: &'declaration [StructuralReferenceResultSource], // Declared per-leaf origin mappings on the machine's result.
    },
    Callable(super::super::DeclaredReferenceResult<'declaration>), // Public callable or boundary slot with dynamic reference regions.
}

pub enum ReferenceCallOrigin {
    Parameter {
        source: StructuralArgument, // Caller argument extended with the bound storage prefix and origin access.
        transfers_existing: bool, // True when the call forwards an existing stored loan rather than establishing a new borrow of caller storage.
        upgraded_mutability: bool, // True when the origin came from an explicit shared-to-mutable upgrade.
    },
    Invocation {
        carrier_type: StructuralTypeId, // Provider carrier supplying the reference independently of caller arguments.
        path: Vec<ReferenceOriginProjection>, // Declared projection within `carrier_type`.
        access: terminal_psi::StructuralAccess,
    },
}

pub struct ReferenceCallSource {
    pub origin: ReferenceCallOrigin,
    pub suffix: Vec<ReferenceOriginProjection>, // Element-selection suffix kept relative to `origin`.
    pub endpoint: StructuralTypeId, // Resolved structural type at the tip of the bound origin.
    pub extent: ReferenceOriginExtent, // `Projected` for an exact sub-place or `WithinRegion` for an enclosing region.
}

pub struct ReferenceCallResult {
    pub path: Vec<StructuralPathSegment>, // Output leaf path in the call's structural result.
    pub sources: Vec<ReferenceCallSource>, // Candidate origins that may back this output leaf.
}

impl ReferenceCallSource {
    /// The origin suffix a returned reference projects from its actual
    /// argument, or `None` when that storage cannot be the declared
    /// referent. `source_root` is the argument's resolved storage type.
    ///
    /// The returned reference keeps exactly the storage its argument lent.
    /// An argument may lend a scalar under another carrier: an exclusive
    /// loan of a restricted field stays a place loan, so its recast is not
    /// materialized before the call. The origin then records the presented
    /// view over the stored carrier, as an established reference view does,
    /// so later reads and writes still address the original backing.
    pub fn projected_origin_suffix<'types>(
        &self,
        types: impl crate::StructuralDeclarations<'types>,
        source_root: StructuralTypeId,
        expected: StructuralTypeId,
        access: terminal_psi::StructuralAccess,
    ) -> Option<std::borrow::Cow<'_, [ReferenceOriginProjection]>> {
        let endpoint = reference_origin_type(types.clone(), source_root, &self.suffix)?;
        if self.extent != ReferenceOriginExtent::Projected || endpoint == expected {
            return Some(std::borrow::Cow::Borrowed(&self.suffix));
        }
        let scalar = |identity| {
            crate::structural_declaration(types.clone(), identity)
                .filter(|declaration| declaration.scalar_restriction.is_none())
                .and_then(|declaration| match declaration.shape {
                    terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar) => Some(scalar),
                    _ => None,
                })
        };
        if !crate::scalar_reference_view_admits(access, scalar(endpoint)?, scalar(expected)?) {
            return None;
        }
        let mut suffix = Vec::with_capacity(self.suffix.len() + 1);
        suffix.extend_from_slice(&self.suffix);
        suffix.push(ReferenceOriginProjection::Exact(
            StructuralPathSegment::RepresentationView {
                structural_type: expected,
                stored_scalar: None,
            },
        ));
        Some(std::borrow::Cow::Owned(suffix))
    }
}

pub fn bind_reference_call_results<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    contract: ReferenceCallContract<'_>,
    arguments: &[StructuralArgument],
) -> Result<Vec<ReferenceCallResult>, &'static str> {
    match contract {
        ReferenceCallContract::Machine {
            parameters,
            sources,
        } => {
            let mut results = Vec::with_capacity(sources.len());
            for mapping in sources {
                let mut candidates = Vec::with_capacity(mapping.sources.len());
                for origin in &mapping.sources {
                    let upgraded_mutability = matches!(
                        origin,
                        terminal_psi::StructuralReferenceOrigin::UpgradedParameter(_)
                    );
                    let origin = match origin {
                        terminal_psi::StructuralReferenceOrigin::Parameter(origin)
                        | terminal_psi::StructuralReferenceOrigin::UpgradedParameter(origin) => {
                            origin
                        }
                        terminal_psi::StructuralReferenceOrigin::Invocation {
                            carrier_type,
                            path,
                            extent,
                            access,
                        } => {
                            let endpoint =
                                reference_origin_type(types.clone(), *carrier_type, path).ok_or(
                                    "invocation reference origin has no typed provider endpoint",
                                )?;
                            candidates.push(ReferenceCallSource {
                                origin: ReferenceCallOrigin::Invocation {
                                    carrier_type: *carrier_type,
                                    path: path.clone(),
                                    access: *access,
                                },
                                suffix: Vec::new(),
                                endpoint,
                                extent: *extent,
                            });
                            continue;
                        }
                    };
                    let argument_index =
                        terminal_psi::structural_parameter_position(parameters, origin.place)
                            .ok_or("returned origin names no formal input")?;
                    let parameter = &parameters[argument_index];
                    let actual_argument = arguments
                        .get(argument_index)
                        .ok_or("returned origin has no actual structural argument")?;
                    let binding = super::bind_reference_origin(
                        types.clone(),
                        parameter.structural_type,
                        origin,
                    )?;
                    let transfers_existing = !upgraded_mutability
                        && binding.transfers_existing(
                            types.clone(),
                            parameter.structural_type,
                            parameter.access,
                        );
                    let mut source = actual_argument.clone();
                    source.path.extend(binding.source.path);
                    source.access = origin.access;
                    candidates.push(ReferenceCallSource {
                        origin: ReferenceCallOrigin::Parameter {
                            source,
                            transfers_existing,
                            upgraded_mutability,
                        },
                        suffix: binding.suffix.to_vec(),
                        endpoint: binding.endpoint,
                        extent: binding.extent,
                    });
                }
                results.push(ReferenceCallResult {
                    path: mapping.path.clone(),
                    sources: candidates,
                });
            }
            Ok(results)
        }
        ReferenceCallContract::Callable(contract) => {
            bind_public_reference_call_results(types, &contract, arguments)
        }
    }
}

fn push_public_result(
    results: &mut Vec<ReferenceCallResult>,
    path: &[StructuralPathSegment],
    candidate: ReferenceCallSource,
) {
    if let Some(last) = results.last_mut()
        && last.path == path
    {
        last.sources.push(candidate);
    } else if let Some(result) = results.iter_mut().find(|result| result.path == path) {
        result.sources.push(candidate);
    } else {
        results.push(ReferenceCallResult {
            path: path.to_vec(),
            sources: vec![candidate],
        });
    }
}

pub(crate) fn bind_public_reference_call_results<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    slot: &impl terminal_psi::ReferenceResultShape,
    arguments: &[StructuralArgument],
) -> Result<Vec<ReferenceCallResult>, &'static str> {
    let declared_result = slot.result();
    let terminal_psi::BoundaryMachineResult::Structural(result) = declared_result.as_ref() else {
        return Ok(Vec::new());
    };
    let leaves = super::borrowed_result_leaves(
        types.clone(),
        result.structural_type,
        result.multiplicity,
        slot.maximum_reference_leaves(),
    )?;
    let mut results: Vec<ReferenceCallResult> = Vec::new();
    for leaf in leaves
        .iter()
        .filter(|leaf| matches!(leaf.kind, super::BorrowedResultLeafKind::Reference(_)))
    {
        for region in slot.reference_regions(&leaf.path) {
            let region = region?;
            let index = match region.origin {
                TerminalDynamicReferenceOrigin::Parameter { argument_index } => argument_index,
                TerminalDynamicReferenceOrigin::Invocation { carrier_type } => {
                    let path = region
                        .source_path
                        .iter()
                        .cloned()
                        .map(ReferenceOriginProjection::Exact)
                        .collect::<Vec<_>>();
                    let endpoint = reference_origin_type(types.clone(), carrier_type, &path)
                        .ok_or("dynamic invocation reference origin has no typed endpoint")?;
                    let candidate = ReferenceCallSource {
                        origin: ReferenceCallOrigin::Invocation {
                            carrier_type,
                            path,
                            access: region.access,
                        },
                        suffix: Vec::new(),
                        endpoint,
                        extent: ReferenceOriginExtent::Projected,
                    };
                    push_public_result(&mut results, &region.path, candidate);
                    continue;
                }
            };
            let argument_index = usize::try_from(index)
                .map_err(|_| "dynamic returned region input ordinal overflows")?;
            let (parameter_type, _) = slot
                .structural_parameter(argument_index)
                .ok_or("dynamic returned region names no formal input")?;
            let actual_argument = arguments
                .get(argument_index)
                .ok_or("dynamic returned region has no actual structural argument")?;
            let origin_path = region
                .source_path
                .iter()
                .cloned()
                .map(ReferenceOriginProjection::Exact)
                .collect::<Vec<_>>();
            let endpoint = reference_origin_type(types.clone(), parameter_type, &origin_path)
                .ok_or("dynamic returned region has no typed input endpoint")?;
            let source_path = crate::reference_source_storage_path(
                types.clone(),
                parameter_type,
                &region.source_path,
            );
            let mut source = actual_argument.clone();
            let transfers_existing = source.access == terminal_psi::StructuralAccess::Owned;
            source.path.extend_from_slice(source_path);
            source.access = region.access;
            let candidate = ReferenceCallSource {
                origin: ReferenceCallOrigin::Parameter {
                    source,
                    transfers_existing,
                    upgraded_mutability: false,
                },
                suffix: Vec::new(),
                endpoint,
                extent: ReferenceOriginExtent::WithinRegion,
            };
            push_public_result(&mut results, &region.path, candidate);
        }
    }
    Ok(results)
}
