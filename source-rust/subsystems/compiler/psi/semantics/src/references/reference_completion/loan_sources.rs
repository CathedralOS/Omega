//! Resolve incoming view occurrences, provider loan access, and borrowed loan
//! sources for reference-bearing arguments and results.

use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{StructuralAccess, StructuralPathSegment, StructuralTypeShape};

/// A borrow keeps the resource it arrived with. Literal storage can own
/// shared permission; an input or an earlier loan keeps its own identity.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BorrowedLoanSource {
    Owner,
    Incoming,
    Loan(semantic_vocabulary::ObligationId),
    Provider,
}

// Inline byte-view fields carry their type on the field itself. They need
// not have a separate type declaration, but still name an exact leaf.
pub(super) fn borrowed_descriptor_shape(
    module: &terminal_psi::TerminalModule,
    root_type: StructuralTypeId,
    path: &[crate::descriptor_lifetimes::DescriptorPathSegment],
) -> Option<StructuralTypeShape> {
    let path = crate::descriptor_lifetimes::descriptor_path(
        &module.types.structural_types,
        root_type,
        path,
    )?;
    let shape = if let Some(tip) =
        crate::runtime_structural_path_tip(module.types.structural_types.iter(), root_type, &path)
    {
        match &tip.shape {
            StructuralTypeShape::ByteSequence(carrier) => {
                StructuralTypeShape::ByteSequence(*carrier)
            }
            StructuralTypeShape::ElementView { element, access } => {
                StructuralTypeShape::ElementView {
                    element: *element,
                    access: *access,
                }
            }
            _ => return None,
        }
    } else {
        StructuralTypeShape::ByteSequence(
            crate::runtime_structural_field(
                module.types.structural_types.iter(),
                root_type,
                &path,
            )?
            .field_type
            .byte_sequence_carrier()?,
        )
    };
    (shape.is_borrowed_byte_carrier() || matches!(shape, StructuralTypeShape::ElementView { .. }))
        .then_some(shape)
}

fn borrowed_query_descriptor_shape(
    module: &terminal_psi::TerminalModule,
    root_type: StructuralTypeId,
    query: &crate::descriptor_results::DescriptorContentsQuery,
) -> Option<StructuralTypeShape> {
    if let Some(location) = query.exact_location() {
        return borrowed_descriptor_shape(module, root_type, &location.path);
    }
    let types = &module.types.structural_types;
    let shape = match query.selected_type(types, root_type)? {
        Some(tip) => match &terminal_psi::find_structural_type(types, tip)?.shape {
            StructuralTypeShape::ByteSequence(carrier) => {
                StructuralTypeShape::ByteSequence(*carrier)
            }
            StructuralTypeShape::ElementView { element, access } => {
                StructuralTypeShape::ElementView {
                    element: *element,
                    access: *access,
                }
            }
            _ => return None,
        },
        None => {
            let carrier = query.access_byte_carrier(types, root_type)??;
            StructuralTypeShape::ByteSequence(carrier)
        }
    };
    (shape.is_borrowed_byte_carrier() || matches!(shape, StructuralTypeShape::ElementView { .. }))
        .then_some(shape)
}

/// Different slices may borrow the same input value. Every possible source
/// must name that same input, field, or element-indexed view field. Address
/// and length checks keep all slice and capture information.
pub fn incoming_view_query(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    origins: &[crate::descriptor_results::DescriptorSourceOrigin],
) -> Result<crate::descriptor_results::DescriptorContentsQuery, &'static str> {
    use crate::descriptor_lifetimes::{descriptor_location, descriptor_path};
    use crate::descriptor_results::{
        DescriptorCallOrigin, DescriptorContentsQuery, DescriptorContentsStep,
        DescriptorSourceOrigin,
    };
    let mut original: Option<DescriptorContentsQuery> = None;
    for origin in origins {
        let query = match origin {
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                source,
                projection,
            }) if !projection.indirect => {
                let parameter = crate::exactly_one::exactly_one(
                    machine.structural_parameters.iter(),
                    |parameter| parameter.place == *source,
                )
                .ok_or("the view's original incoming borrow cannot be identified")?;
                let path = projection
                    .original_descriptor_path()
                    .ok_or("the view's original borrowed field cannot be identified")?;
                let location = descriptor_location(
                    &module.types.structural_types,
                    *source,
                    parameter.structural_type,
                    path,
                    None,
                )
                .ok_or("the view's original borrowed field cannot be identified")?;
                DescriptorContentsQuery::from_location(&location)
            }
            DescriptorSourceOrigin::OwnerBacking(held)
                if held.worker_result.is_none()
                    && !held.projection.indirect
                    && held
                        .projection
                        .original_descriptor_path()
                        .is_some_and(|path| path.is_empty()) =>
            {
                let location = held
                    .owner_query()
                    .and_then(|query| query.exact_location())
                    .ok_or("the returning step has no exact incoming owner")?;
                DescriptorContentsQuery::from_location(&location)
            }
            DescriptorSourceOrigin::IncomingSlot(location) => {
                DescriptorContentsQuery::from_location(location)
            }
            DescriptorSourceOrigin::IncomingContents { query, projection }
                if !projection.upgraded_mutability && !projection.is_native_enclosing_storage() =>
            {
                query.clone()
            }
            _ => return Err("the view's original borrow cannot be identified"),
        };
        let allows_reference_steps = matches!(
            origin,
            DescriptorSourceOrigin::IncomingSlot(_)
                | DescriptorSourceOrigin::IncomingContents { .. }
        );
        let parameter =
            crate::exactly_one::exactly_one(machine.structural_parameters.iter(), |parameter| {
                parameter.place == query.root
            })
            .ok_or("the view's original incoming borrow cannot be identified")?;
        let valid = if let Some(location) = query.exact_location() {
            let path = descriptor_path(
                &module.types.structural_types,
                parameter.structural_type,
                &location.path,
            )
            .ok_or("the view's original borrowed field cannot be identified")?;
            let path_valid = if allows_reference_steps {
                query
                    .inline_steps(&module.types.structural_types, parameter.structural_type)
                    .is_some_and(|inline| {
                        query
                            .steps
                            .iter()
                            .zip(inline)
                            .all(|(step, is_inline)| match step {
                                DescriptorContentsStep::Address(segment) => {
                                    is_inline
                                        || matches!(
                                            segment,
                                            terminal_psi::ResolvedStructuralPathSegment::Referent
                                        )
                                }
                                DescriptorContentsStep::Element { .. } => true,
                            })
                    })
            } else {
                crate::projection_stays_in_inline_storage(
                    module.types.structural_types.iter(),
                    parameter.structural_type,
                    &path,
                )
            };
            if !path_valid {
                return Err("the view's original borrowed field cannot be identified");
            }
            // Only a checked step can release the slice held inside this owner.
            // A general opaque value does not imply an incoming view.
            match origin {
                DescriptorSourceOrigin::OwnerBacking(_) => crate::runtime_structural_path_tip(
                    module.types.structural_types.iter(),
                    parameter.structural_type,
                    &path,
                )
                .is_some_and(|ty| {
                    ty.owns_linear_claim
                        && matches!(ty.shape, StructuralTypeShape::BorrowingOpaque { .. })
                }),
                _ => borrowed_descriptor_shape(module, parameter.structural_type, &location.path)
                    .is_some(),
            }
        } else {
            query
                .validate(&module.types.structural_types, parameter.structural_type)
                .ok_or("the view's original borrowed field cannot be identified")?;
            let inline = query
                .inline_steps(&module.types.structural_types, parameter.structural_type)
                .ok_or("the view's original borrowed field cannot be identified")?;
            let address_steps_inline =
                query
                    .steps
                    .iter()
                    .zip(inline)
                    .all(|(step, is_inline)| match step {
                        DescriptorContentsStep::Address(segment) => {
                            is_inline
                                || (allows_reference_steps
                                    && matches!(
                                        segment,
                                        terminal_psi::ResolvedStructuralPathSegment::Referent
                                    ))
                        }
                        DescriptorContentsStep::Element { .. } => true,
                    });
            let prefix_before_element: Vec<_> = query
                .steps
                .iter()
                .map_while(|step| match step {
                    DescriptorContentsStep::Address(segment) => Some(*segment),
                    DescriptorContentsStep::Element { .. } => None,
                })
                .collect();
            let valid_shape =
                borrowed_query_descriptor_shape(module, parameter.structural_type, &query)
                    .is_some()
                    || (allows_reference_steps
                        && borrowed_descriptor_shape(
                            module,
                            parameter.structural_type,
                            &prefix_before_element,
                        )
                        .is_some());
            address_steps_inline && valid_shape
        };
        if !valid {
            return Err("the view's original borrowed field cannot be identified");
        }
        if original.as_ref().is_some_and(|previous| *previous != query) {
            return Err("the view can name different incoming borrows or fields");
        }
        original = Some(query);
    }
    original.ok_or("the view's original borrow cannot be identified")
}

/// Different slices may borrow the same input value. Every possible source
/// must name that same input or field. Address and length checks keep
/// all slice and capture information.
pub fn incoming_view_occurrence(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    origins: &[crate::descriptor_results::DescriptorSourceOrigin],
) -> Result<crate::descriptor_lifetimes::DescriptorLocation, &'static str> {
    incoming_view_query(module, machine, origins)?
        .exact_location()
        .ok_or("the view's original borrowed field cannot be identified")
}

/// A shared reference whose arrivals each bring a different live loan
/// (`match choice { true -> incoming, _ -> incoming }` forms one loan per
/// arm) has no single parent loan at the join. It still borrows the
/// caller's storage when the arrival replay traces every arrival to the
/// same exact field of one borrowed input: that input is the lender of
/// each arm's loan. Arrivals from different inputs or local storage stay
/// refused, and so do exclusive references, whose reborrow must descend
/// from the one loan its arrival brought.
fn joined_incoming_loans(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    at: crate::descriptor_lifetimes::DescriptorPosition,
    descriptor: &crate::descriptor_lifetimes::DescriptorLocation,
) -> Result<BorrowedLoanSource, &'static str> {
    use crate::descriptor_results::{DescriptorCallOrigin, DescriptorSourceOrigin};
    const UNRESOLVED: &str =
        "reference descriptor has an unresolved surviving immediate loan occurrence";
    let shared = machine
        .structural_place_type(descriptor.root)
        .and_then(|ty| {
            let path = crate::descriptor_lifetimes::descriptor_path(
                &module.types.structural_types,
                ty,
                &descriptor.path,
            )?;
            crate::runtime_structural_path_tip(module.types.structural_types.iter(), ty, &path)
        })
        .is_some_and(|row| {
            matches!(
                row.shape,
                StructuralTypeShape::Reference {
                    access: StructuralAccess::SharedBorrow,
                    ..
                }
            )
        });
    if !shared {
        return Err(UNRESOLVED);
    }
    let origins = analysis
        .symbolic_source_origins(machine.id, at, descriptor)
        .ok_or(UNRESOLVED)?;
    let [DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument { source, projection })] =
        origins.as_slice()
    else {
        return Err("joined reference arms borrow from different lenders");
    };
    let parameter =
        crate::exactly_one::exactly_one(machine.structural_parameters.iter(), |parameter| {
            parameter.place == *source
        })
        .filter(|parameter| parameter.access != StructuralAccess::Owned)
        .ok_or("joined reference arms borrow from different lenders")?;
    let path = projection.original_descriptor_path().ok_or(UNRESOLVED)?;
    if projection.window.is_some()
        || projection
            .enclosing_storage()
            .is_none_or(|storage| storage.path != path)
        || !crate::projection_stays_in_inline_storage(
            module.types.structural_types.iter(),
            parameter.structural_type,
            path,
        )
    {
        return Err(UNRESOLVED);
    }
    Ok(BorrowedLoanSource::Incoming)
}

/// Complete borrowed-resource correspondence at this use. A family keeps
/// every incoming storage identity; it does not select a new loan's parent.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BorrowedLoanSources {
    Single(BorrowedLoanSource),
    Incoming(Vec<crate::descriptor_results::DescriptorCallOrigin>),
    Selected(crate::descriptor_lifetimes::DescriptorLoanChoice),
}

impl BorrowedLoanSources {
    pub fn single(self) -> Result<BorrowedLoanSource, &'static str> {
        match self {
            Self::Single(source) => Ok(source),
            Self::Incoming(family) if family.len() == 1 => Ok(BorrowedLoanSource::Incoming),
            Self::Incoming(_) => {
                Err("reference descriptor has no single immediate incoming occurrence")
            }
            Self::Selected(_) => {
                Err("reference descriptor has an unresolved surviving immediate loan occurrence")
            }
        }
    }

    /// Returning a descriptor passes on the whole choice made by its
    /// producing call. Each possible loan must pass normal return cleanup.
    pub fn returned_loans(self) -> Result<Vec<semantic_vocabulary::ObligationId>, &'static str> {
        if let Self::Selected(mut choice) = self {
            return match choice.nodes.remove(&choice.root) {
                Some(crate::descriptor_lifetimes::LoanChoice::CallResult { loans, .. }) => {
                    Ok(loans)
                }
                _ => Err("returned reference needs the exact loans selected by its producing call"),
            };
        }
        if let Self::Incoming(ref family) = self
            && !family.is_empty()
        {
            return Ok(Vec::new());
        }
        match self.single()? {
            BorrowedLoanSource::Loan(parent) => Ok(vec![parent]),
            BorrowedLoanSource::Incoming | BorrowedLoanSource::Provider => Ok(Vec::new()),
            BorrowedLoanSource::Owner => {
                Err("owned view backing is not an incoming reference occurrence")
            }
        }
    }
}

/// Check the permission of a borrowed descriptor from the original provider
/// invocation. Its lifetime dependencies retain inputs and grant no address.
pub(crate) fn provider_loan_access(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    descriptor: &crate::descriptor_lifetimes::DescriptorLocation,
    origins: &[crate::descriptor_results::DescriptorSourceOrigin],
) -> Result<Option<StructuralAccess>, &'static str> {
    if origins.is_empty()
        || !origins.iter().all(|origin| {
            matches!(
                origin,
                crate::descriptor_results::DescriptorSourceOrigin::Provider(_)
            )
        })
    {
        return Ok(None);
    }
    if origins.iter().any(|origin| {
        matches!(origin,
        crate::descriptor_results::DescriptorSourceOrigin::Provider(provider)
            if provider.invocations.is_empty())
    }) {
        return Err("provider view has no establishing invocation");
    }
    if origins.iter().any(|origin| {
        let crate::descriptor_results::DescriptorSourceOrigin::Provider(provider) = origin else {
            return false;
        };
        provider.projection.indirect
            || !provider
                .projection
                .original_descriptor_path()
                .is_some_and(|path| path.is_empty())
    }) {
        return Err("a view inside provider storage needs its own original borrow");
    }
    let root = machine
        .structural_place_type(descriptor.root)
        .ok_or("provider borrow has no exact descriptor type")?;
    let mut path = crate::descriptor_lifetimes::descriptor_path(
        &module.types.structural_types,
        root,
        &descriptor.path,
    )
    .ok_or("provider borrow has no exact descriptor path")?;
    let reference_access =
        crate::runtime_structural_path_tip(module.types.structural_types.iter(), root, &path)
            .and_then(|row| match row.shape {
                StructuralTypeShape::Reference { access, .. }
                    if access != StructuralAccess::Owned =>
                {
                    Some(access)
                }
                _ => None,
            });
    if reference_access.is_some() {
        path.push(StructuralPathSegment::Referent);
    }
    let view_shape = borrowed_descriptor_shape(module, root, &descriptor.path);
    let view_access = view_shape.as_ref().and_then(|shape| match shape {
        StructuralTypeShape::ElementView { access, .. } => *access,
        StructuralTypeShape::ByteSequence(
            terminal_psi::ByteSequenceCarrier::BorrowedView { access }
            | terminal_psi::ByteSequenceCarrier::BoundedView { access, .. },
        ) => *access,
        _ => None,
    });
    let access = reference_access
        .or(view_access)
        .unwrap_or(StructuralAccess::SharedBorrow);
    let view = view_shape.is_some();
    if !(view || reference_access.is_some())
        || crate::structural_projection_authority(
            machine,
            &module.types.structural_types,
            &terminal_psi::StructuralArgument {
                place: descriptor.root,
                path,
                access,
            },
        ) != Some(access)
    {
        return Err("a writable provider borrow needs its exact payload region");
    }
    // A writable reference can lend its provider's storage when every possible
    // result grants exclusive access. A writable input debt could be the
    // original storage, so the result reborrows it: the input stays frozen
    // while the result lives, and the call already forgot what it knew about
    // that input. Only a guarantee the boundary publishes about its state
    // after the call could survive a later write through the result, so such
    // a boundary still needs a captured write footprint.
    // A stored output anchored only by the reference it replaces has one:
    // the provider can leave that reference, narrow it, or install storage
    // of its own, so every write lands in the old referent or outside the
    // caller's storage, and the slot's own mutable loan stays its debt.
    if matches!(access, terminal_psi::exclusive_borrow_pair_pattern!())
        && !origins.iter().all(|origin| {
            use crate::descriptor_results::{DescriptorProviderOutput, DescriptorSourceOrigin};
            let DescriptorSourceOrigin::Provider(provider) = origin else {
                return false;
            };
            let Some(boundary) = module.boundary_machine(provider.boundary) else {
                return false;
            };
            let path = match &provider.output {
                DescriptorProviderOutput::Result(path) => path,
                DescriptorProviderOutput::Stored(index) => {
                    return access == StructuralAccess::MutableBorrow
                        && stored_output_replaces_its_anchor(boundary, *index);
                }
            };
            let terminal_psi::BoundaryMachineResult::Structural(result) = &boundary.result else {
                return false;
            };
            let is_access_view = boundary.declaration.as_ref().is_some_and(|decl| {
                matches!(
                    decl.execution,
                    terminal_psi::CheckedBoundaryExecution::AccessView
                        | terminal_psi::CheckedBoundaryExecution::RunSlice(_)
                        | terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                            language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable
                        )
                )
            });
            let shared_inputs = provider
                .lifetime_dependencies
                .iter()
                .all(|debt| debt.access == StructuralAccess::SharedBorrow);
            // Only a result that is itself the reference reborrows the input;
            // a reference stored inside a returned record still needs its
            // exact payload region.
            let reborrows_writable_input = path.is_empty()
                && provider.lifetime_dependencies.iter().all(|debt| {
                    debt.access == StructuralAccess::SharedBorrow
                        || access.admits_referent(debt.access)
                })
                && boundary.scalar_ensures.is_empty()
                && boundary.membership_ensures.is_empty()
                && boundary.normal_qualifications.is_empty()
                && boundary.content_guarantees.is_empty()
                && boundary.reference_outputs.is_empty();
            (is_access_view || shared_inputs || reborrows_writable_input)
                && crate::runtime_structural_path_tip(
                    module.types.structural_types.iter(),
                    result.structural_type,
                    path,
                )
                .is_some_and(|row| {
                    matches!(
                        row.shape,
                        StructuralTypeShape::Reference {
                            access: granted,
                            ..
                        } | StructuralTypeShape::ElementView {
                            access: Some(granted),
                            ..
                        } | StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView {
                                access: Some(granted)
                            }
                        ) if access.admits_referent(granted)
                    )
                })
        })
    {
        return Err("a writable provider borrow needs its exact payload region");
    }
    Ok(Some(access))
}

/// The provider's write footprint for a stored mutable reference is the old
/// referent when the slot's only lifetime anchor is the reference stored
/// there on entry. Any other input anchor could alias a second writable
/// input, so that output still has no exact payload region.
fn stored_output_replaces_its_anchor(
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    index: u32,
) -> bool {
    use terminal_psi::{BoundaryLifetimeDependency, BoundaryReferenceDestination};
    let Some(output) = usize::try_from(index)
        .ok()
        .and_then(|index| boundary.reference_outputs.get(index))
    else {
        return false;
    };
    let BoundaryReferenceDestination::Parameter(position) = output.destination;
    output.access == StructuralAccess::MutableBorrow
        && matches!(
            output.dependencies.as_slice(),
            [BoundaryLifetimeDependency::Stored {
                argument_index,
                path,
                ..
            }] if *argument_index == position && *path == output.path
        )
}

/// The caller storage a call may write through a provider-stored mutable
/// reference. When every provider output that could fill the slot is anchored
/// only by the reference it replaced, the provider either left that
/// reference, narrowed it, or installed storage of its own. Only the replaced
/// reference's referent is caller storage, so its captured addresses are the
/// write footprint. Any other origin has no footprint here.
pub fn provider_write_footprint(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    at: crate::descriptor_lifetimes::DescriptorPosition,
    descriptor: &crate::descriptor_lifetimes::DescriptorLocation,
) -> Option<Vec<crate::descriptor_results::DescriptorCallOrigin>> {
    use crate::descriptor_results::{DescriptorProviderOutput, DescriptorSourceOrigin};
    let origins = analysis.symbolic_source_origins(machine.id, at, descriptor)?;
    let mut footprint = Vec::new();
    for origin in &origins {
        let DescriptorSourceOrigin::Provider(provider) = origin else {
            return None;
        };
        let DescriptorProviderOutput::Stored(index) = provider.output else {
            return None;
        };
        let boundary = module.boundary_machine(provider.boundary)?;
        if !stored_output_replaces_its_anchor(boundary, index)
            || provider.lifetime_dependencies.is_empty()
        {
            return None;
        }
        for debt in &provider.lifetime_dependencies {
            let DescriptorSourceOrigin::Backing(
                anchor @ crate::descriptor_results::DescriptorCallOrigin::Argument { .. },
            ) = &debt.origin
            else {
                return None;
            };
            if !footprint.contains(anchor) {
                footprint.push(anchor.clone());
            }
        }
    }
    (!footprint.is_empty()).then_some(footprint)
}

/// Select one immediate resource when a new borrow or result needs it.
pub fn borrowed_loan_source<'a>(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    at: crate::descriptor_lifetimes::DescriptorPosition,
    descriptor: &crate::descriptor_lifetimes::DescriptorLocation,
    candidates: impl Iterator<
        Item = (
            semantic_vocabulary::ObligationId,
            &'a crate::descriptor_lifetimes::DescriptorLifetime,
        ),
    >,
) -> Result<BorrowedLoanSource, &'static str> {
    borrowed_loan_sources(module, machine, analysis, at, descriptor, candidates)?.single()
}

/// Every captured address must belong to a borrowed input that admits the
/// requested access to the same referent type. A local address supplies no
/// incoming permission, even when its layout matches an input.
fn input_storage_admits(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    family: &[crate::descriptor_results::DescriptorCallOrigin],
    referent: Result<StructuralTypeId, &'static str>,
    access: StructuralAccess,
) -> Result<bool, &'static str> {
    for origin in family {
        let crate::descriptor_results::DescriptorCallOrigin::Argument { source, projection } =
            origin
        else {
            return Ok(false);
        };
        let Some(parameter) =
            crate::exactly_one::exactly_one(machine.structural_parameters.iter(), |parameter| {
                parameter.place == *source
            })
            .filter(|parameter| parameter.access != StructuralAccess::Owned)
        else {
            return Ok(false);
        };
        let path = projection
            .captured_storage_path()
            .ok_or("borrowed successor has no exact captured original input path")?;
        if !crate::projection_stays_in_inline_storage(
            module.types.structural_types.iter(),
            parameter.structural_type,
            &path,
        ) {
            return Ok(false);
        }
        let original = crate::runtime_structural_path_tip(
            module.types.structural_types.iter(),
            parameter.structural_type,
            &path,
        )
        .ok_or("borrowed successor has no exact original referent type")?;
        let referent = referent?;
        if original.id != referent
            && !crate::calls::folded_nominal_types_match(
                module,
                machine,
                nominal_calls,
                original.id,
                referent,
            )
        {
            return Err("borrowed successor changes its original incoming referent type");
        }
        if !crate::reference_source_projection_accessible(
            module.types.structural_types.iter(),
            parameter.structural_type,
            parameter.multiplicity,
            parameter.access,
            &path,
            access,
        ) {
            return Err("borrowed successor exceeds its original incoming access");
        }
    }
    Ok(!family.is_empty())
}

/// A stored reference can retain an input loan through a worker or an
/// aggregate. Only replay of the actual input addresses supplies a candidate;
/// the caller still checks each parameter's referent and borrow permission.
fn transported_input_reference(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    descriptor: &crate::descriptor_lifetimes::DescriptorLocation,
    origins: &[crate::descriptor_results::DescriptorSourceOrigin],
) -> Option<(
    StructuralTypeId,
    StructuralAccess,
    Vec<crate::descriptor_results::DescriptorCallOrigin>,
)> {
    use crate::descriptor_results::{DescriptorCallOrigin, DescriptorSourceOrigin};
    let types = &module.types.structural_types;
    let carrier = machine.structural_place_type(descriptor.root)?;
    let ty =
        crate::descriptor_lifetimes::descriptor_location_type(types, carrier, &descriptor.path)?;
    let StructuralTypeShape::Reference { referent, access } =
        terminal_psi::find_structural_type(types, ty)?.shape
    else {
        return None;
    };
    let mut family = Vec::with_capacity(origins.len());
    for origin in origins {
        let DescriptorSourceOrigin::Backing(
            argument @ DescriptorCallOrigin::Argument { projection, .. },
        ) = origin
        else {
            return None;
        };
        if !projection.exact
            || projection.upgraded_mutability
            || projection.is_native_enclosing_storage()
        {
            return None;
        }
        family.push(argument.clone());
    }
    Some((referent, access, family))
}

/// Authenticate the resources carried by this borrowed transport.
pub fn borrowed_loan_sources<'a>(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    at: crate::descriptor_lifetimes::DescriptorPosition,
    descriptor: &crate::descriptor_lifetimes::DescriptorLocation,
    candidates: impl Iterator<
        Item = (
            semantic_vocabulary::ObligationId,
            &'a crate::descriptor_lifetimes::DescriptorLifetime,
        ),
    >,
) -> Result<BorrowedLoanSources, &'static str> {
    borrowed_loan_sources_with_resolve(module, machine, analysis, at, descriptor, candidates, true)
}

fn borrowed_loan_sources_with_resolve<'a>(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    at: crate::descriptor_lifetimes::DescriptorPosition,
    descriptor: &crate::descriptor_lifetimes::DescriptorLocation,
    candidates: impl Iterator<
        Item = (
            semantic_vocabulary::ObligationId,
            &'a crate::descriptor_lifetimes::DescriptorLifetime,
        ),
    >,
    allow_resolve: bool,
) -> Result<BorrowedLoanSources, &'static str> {
    let may_resolve = allow_resolve
        && descriptor
            .path
            .contains(&crate::descriptor_lifetimes::DescriptorPathSegment::Referent);
    let mut saved_candidates = Vec::new();
    let mut parent = None;
    let mut alternatives = Vec::new();
    // Loans that may still own the descriptor here, but not on every
    // arrival: each arm of a join formed its own loan.
    let mut joined = Vec::new();
    for (identity, lifetime) in candidates {
        if may_resolve {
            saved_candidates.push((identity, lifetime));
        }
        // An input a provider-returned view keeps borrowed is retained for
        // the result's use, but the provider lends the bytes: that
        // lifetime authorizes no carrier anywhere and is never a view's
        // immediate loan occurrence.
        if lifetime
            .authorized
            .values()
            .all(std::collections::BTreeSet::is_empty)
        {
            continue;
        }
        let authorized = lifetime
            .authorized
            .get(&at)
            .is_some_and(|names| names.contains(descriptor));
        if lifetime
            .surviving
            .get(&at)
            .is_some_and(|names| names.contains(descriptor))
            && !authorized
        {
            if !lifetime.live.contains(&at) {
                return Err(
                    "reference descriptor has an unresolved surviving immediate loan occurrence",
                );
            }
            joined.push((identity, lifetime));
            continue;
        }
        if !authorized {
            continue;
        }
        if let Some(first) = parent {
            if alternatives.is_empty() {
                alternatives.push(first);
            }
            alternatives.push((identity, lifetime));
        } else {
            parent = Some((identity, lifetime));
        }
    }
    if !alternatives.is_empty() {
        if joined.is_empty()
            && let Some(choice) = crate::descriptor_lifetimes::DescriptorLoanChoice::returned(
                (at, descriptor.clone()),
                &alternatives,
            )
        {
            return Ok(BorrowedLoanSources::Selected(choice));
        }
        return Err("reference descriptor has ambiguous immediate loan occurrences");
    }
    let parent = parent.map(|(id, _)| id);
    if !joined.is_empty() {
        const UNRESOLVED: &str =
            "reference descriptor has an unresolved surviving immediate loan occurrence";
        if parent.is_some() {
            return Err(UNRESOLVED);
        }
        let unresolved = match joined_incoming_loans(module, machine, analysis, at, descriptor) {
            Ok(source) => return Ok(BorrowedLoanSources::Single(source)),
            Err(reason) => reason,
        };
        let flow = analysis.flow_arc(machine.id).map_err(|_| unresolved)?;
        let selected = |incoming| {
            crate::descriptor_lifetimes::joined_loan_authority(
                &flow,
                (at, descriptor.clone()),
                &joined,
                incoming,
            )
        };
        if let Some(choice) = selected(None) {
            return Ok(BorrowedLoanSources::Selected(choice));
        }
        // The first arrival at a loop header may carry an input directly;
        // later arrivals can carry a view formed inside the loop (either a
        // recurring reborrow of that input or a fresh borrow of loop-local
        // storage). Trace every arrival edge back to either a live joined loan
        // or the unique incoming entry view.
        let origins = analysis
            .symbolic_source_origins(machine.id, at, descriptor)
            .ok_or(unresolved)?;
        let incoming_origins: Vec<_> = origins
            .iter()
            .filter(|origin| {
                incoming_view_query(module, machine, std::slice::from_ref(origin)).is_ok()
            })
            .cloned()
            .collect();
        if incoming_origins.is_empty() {
            return Err(unresolved);
        }
        let original =
            incoming_view_occurrence(module, machine, &incoming_origins).map_err(|_| unresolved)?;
        let incoming = crate::descriptor_lifetimes::descriptor_entry_lifetime(
            &flow,
            (machine.entry, 0),
            &original,
        );
        return selected(Some((&original, &incoming)))
            .filter(|choice| choice.includes_incoming() && choice.loans().next().is_some())
            .map(BorrowedLoanSources::Selected)
            .ok_or(unresolved);
    }
    if let Some(parent) = parent {
        return Ok(BorrowedLoanSources::Single(BorrowedLoanSource::Loan(
            parent,
        )));
    }
    // A reference read through another reference (such as `active.body` where
    // `active` is a match payload binding `@mutable Message` pointing to local
    // `message`) names `active.*.body`, whereas the stored loan's lifetime
    // tracks the canonical storage slot `message.body`. Resolve the `Referent`
    // prefix to that canonical slot and check the same candidate loans.
    if may_resolve
        && let Some(resolved) = analysis.location(machine.id, at, descriptor)
        && resolved != *descriptor
    {
        return borrowed_loan_sources_with_resolve(
            module,
            machine,
            analysis,
            at,
            &resolved,
            saved_candidates.into_iter(),
            false,
        );
    }
    // A borrowed block header can continue a borrowed machine input
    // without creating a new loan occurrence. Read its original storage
    // from the same arrival replay used for ordinary reference paths.
    let view_shape = machine
        .structural_place_type(descriptor.root)
        .and_then(|ty| borrowed_descriptor_shape(module, ty, &descriptor.path));
    let view = view_shape.is_some();
    // Every immutable literal or empty arrival supplies shared permission.
    // Their identities may differ, but no arrival may introduce mutable,
    // local, provider or unresolved backing into this owner-backed case.
    if view_shape.as_ref().is_some_and(|shape| {
        shape.is_shared_readable_byte_view()
            || matches!(
                shape,
                StructuralTypeShape::ElementView {
                    access: None | Some(StructuralAccess::SharedBorrow),
                    ..
                }
            )
    }) && analysis
        .source_origins(machine.id, at, descriptor)
        .is_some_and(|origins| {
            !origins.is_empty()
                && origins.iter().all(|origin| match origin {
                    crate::descriptor_results::DescriptorCallOrigin::Empty => true,
                    crate::descriptor_results::DescriptorCallOrigin::Literal {
                        machine: owner,
                        place,
                    } => module
                        .machine(*owner)
                        .and_then(|machine| machine.structural_place(*place))
                        .is_some_and(|place| {
                            matches!(place.kind,
                                semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
                                    structural_type, ..
                                } if module.structural_type(structural_type)
                                    .is_some_and(|ty| ty.shape.is_shared_readable_byte_view()))
                        }),
                    _ => false,
                })
        })
    {
        return Ok(BorrowedLoanSources::Single(BorrowedLoanSource::Owner));
    }
    // An activation claim owns its exclusive bytes in activation storage,
    // which the attempt that established it holds
    // (resources/activation_storage.md, "Custody"). A borrow through such a
    // claim borrows from that owner.
    if view
        && machine
            .structural_place_type(descriptor.root)
            .and_then(|root| {
                let types = &module.types.structural_types;
                let path =
                    crate::descriptor_lifetimes::descriptor_path(types, root, &descriptor.path)?;
                crate::runtime_structural_path_tip(types.iter(), root, &path)
            })
            .is_some_and(|ty| {
                ty.owns_linear_claim
                    && ty.shape
                        == StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView {
                                access: Some(StructuralAccess::MutableBorrow),
                            },
                        )
            })
        && analysis
            .source_origins(machine.id, at, descriptor)
            .is_some_and(|origins| {
                !origins.is_empty()
                    && origins.iter().all(|origin| match origin {
                        crate::descriptor_results::DescriptorCallOrigin::Argument {
                            source,
                            ..
                        } => machine.blocks.iter().flat_map(|block| &block.operations).any(
                            |operation| {
                                matches!(
                                    operation.kind,
                                    terminal_psi::OperationKind::EstablishActivationClaim { .. }
                                ) && operation
                                    .result
                                    .structural()
                                    .is_some_and(|result| result.place == *source)
                            },
                        ),
                        _ => false,
                    })
            })
    {
        return Ok(BorrowedLoanSources::Single(BorrowedLoanSource::Owner));
    }
    let source_origins = analysis.symbolic_source_origins(machine.id, at, descriptor);
    let provider = source_origins.as_ref().is_some_and(|origins| {
        !origins.is_empty()
            && origins.iter().all(|origin| {
                matches!(
                    origin,
                    crate::descriptor_results::DescriptorSourceOrigin::Provider(_)
                )
            })
    });
    // An incoming storage argument can keep different original inputs
    // on different arrivals. Authenticate every address without choosing
    // one of those inputs as the parent of a new loan.
    if !provider
        && let Some(arrival) = crate::arrival_parameter(machine, descriptor.root)
            .filter(|arrival| arrival.access != StructuralAccess::Owned)
    {
        let family = analysis.captured_storage_family(machine.id, at, descriptor)?;
        let types = &module.types.structural_types;
        let referent = crate::descriptor_lifetimes::descriptor_path(
            types,
            arrival.structural_type,
            &descriptor.path,
        )
        .ok_or("borrowed successor has no exact current referent path")
        .and_then(|path| {
            crate::runtime_structural_path_tip(types.iter(), arrival.structural_type, &path)
                .map(|ty| ty.id)
                .ok_or("borrowed successor has no exact current referent type")
        });
        if input_storage_admits(
            module,
            machine,
            analysis.nominal_calls(),
            &family,
            referent,
            arrival.access,
        )? {
            return Ok(BorrowedLoanSources::Incoming(family));
        }
    }
    if source_origins.is_none()
        && analysis
            .unchanged_selected_input_reference(machine, at, descriptor)
            .is_some()
    {
        return Ok(BorrowedLoanSources::Single(BorrowedLoanSource::Incoming));
    }
    let origins = source_origins
        .ok_or("reference descriptor has no complete original loan correspondence")?;
    if provider_loan_access(module, machine, descriptor, &origins)?.is_some() {
        return Ok(BorrowedLoanSources::Single(BorrowedLoanSource::Provider));
    }
    // A fixed-array reference to an incoming view's whole window borrows
    // that view's own payload, as the view does.
    if view || incoming_view_query(module, machine, &origins).is_ok() {
        incoming_view_query(module, machine, &origins)?;
        return Ok(BorrowedLoanSources::Single(BorrowedLoanSource::Incoming));
    }
    if let Some((referent, access, family)) =
        transported_input_reference(module, machine, descriptor, &origins)
        && input_storage_admits(
            module,
            machine,
            analysis.nominal_calls(),
            &family,
            Ok(referent),
            access,
        )?
    {
        return Ok(BorrowedLoanSources::Incoming(family));
    }
    let (provider_origins, backing_origins): (Vec<_>, Vec<_>) =
        origins.iter().cloned().partition(|origin| {
            matches!(
                origin,
                crate::descriptor_results::DescriptorSourceOrigin::Provider(_)
            )
        });
    if !provider_origins.is_empty()
        && !backing_origins.is_empty()
        && provider_loan_access(module, machine, descriptor, &provider_origins)?.is_some()
        && let Some((referent, access, family)) =
            transported_input_reference(module, machine, descriptor, &backing_origins)
        && input_storage_admits(
            module,
            machine,
            analysis.nominal_calls(),
            &family,
            Ok(referent),
            access,
        )?
    {
        return Ok(BorrowedLoanSources::Incoming(family));
    }
    verify_incoming_descriptor_origins(module, machine, view, &origins)?;
    // None denotes this verified caller-owned resource, not a failed
    // lookup. No local Loan identity is invented for an incoming leaf.
    Ok(BorrowedLoanSources::Single(BorrowedLoanSource::Incoming))
}

/// Authenticate the resources carried by a borrowed descriptor selected
/// through an arbitrary descriptor contents query, including element-indexed
/// collection entries.
pub fn borrowed_contents_loan_sources<'a>(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    at: crate::descriptor_lifetimes::DescriptorPosition,
    query: &crate::descriptor_results::DescriptorContentsQuery,
    candidates: impl Iterator<
        Item = (
            semantic_vocabulary::ObligationId,
            &'a crate::descriptor_lifetimes::DescriptorLifetime,
        ),
    >,
) -> Result<BorrowedLoanSources, &'static str> {
    use crate::descriptor_results::{
        DescriptorCallOrigin, DescriptorPayloadTarget, DescriptorSourceOrigin,
    };
    if let Some(descriptor) = query.exact_location() {
        return borrowed_loan_sources(module, machine, analysis, at, &descriptor, candidates);
    }
    let candidates: Vec<_> = candidates.collect();
    let targets = analysis
        .payload_targets(machine.id, at, query)
        .filter(|targets| !targets.is_empty())
        .ok_or("reference descriptor has no complete original loan correspondence")?;
    if targets.iter().all(|target| {
        matches!(
            target,
            DescriptorPayloadTarget::Storage {
                completed: None,
                ..
            }
        )
    }) {
        if let [DescriptorPayloadTarget::Storage { location, .. }] = targets.as_slice() {
            return borrowed_loan_sources(
                module,
                machine,
                analysis,
                at,
                location,
                candidates.into_iter(),
            );
        }
        let mut agreed: Option<BorrowedLoanSource> = None;
        let mut element_loans = Vec::with_capacity(targets.len());
        let mut ambiguous = false;
        for target in &targets {
            let DescriptorPayloadTarget::Storage { location, .. } = target else {
                unreachable!()
            };
            let source = borrowed_loan_sources(
                module,
                machine,
                analysis,
                at,
                location,
                candidates.iter().copied(),
            )?
            .single()?;
            if let BorrowedLoanSource::Loan(loan) = source {
                element_loans.push(loan);
            }
            ambiguous |= agreed.is_some_and(|previous| previous != source);
            agreed = Some(source);
        }
        if ambiguous {
            // Different elements were lent by different loans. When every
            // element carries a local loan, the reborrow descends from each
            // one the selector may choose; mixing in owner, incoming or
            // provider permission stays unsupported.
            if element_loans.len() != targets.len() {
                return Err("reference descriptor has ambiguous immediate loan occurrences");
            }
            return Ok(BorrowedLoanSources::Selected(
                crate::descriptor_lifetimes::DescriptorLoanChoice::elements(
                    (at, query.observation()),
                    element_loans,
                ),
            ));
        }
        return agreed
            .map(BorrowedLoanSources::Single)
            .ok_or("reference descriptor has no complete original loan correspondence");
    }
    if !targets
        .iter()
        .all(|target| matches!(target, DescriptorPayloadTarget::Incoming(_)))
    {
        return Err("reference descriptor has no complete original loan correspondence");
    }
    let view_shape = machine
        .structural_place_type(query.root)
        .and_then(|ty| borrowed_query_descriptor_shape(module, ty, query));
    let view = view_shape.is_some();
    let origins = analysis
        .symbolic_contents_origins(machine.id, at, query)
        .ok_or("reference descriptor has no complete original loan correspondence")?;
    if view_shape.as_ref().is_some_and(|shape| {
        shape.is_shared_readable_byte_view()
            || matches!(
                shape,
                StructuralTypeShape::ElementView {
                    access: None | Some(StructuralAccess::SharedBorrow),
                    ..
                }
            )
    }) && !origins.is_empty()
        && origins.iter().all(|origin| match origin {
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty) => true,
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Literal {
                machine: owner,
                place,
            }) => module
                .machine(*owner)
                .and_then(|machine| machine.structural_place(*place))
                .is_some_and(|place| {
                    matches!(
                        place.kind,
                        semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
                            structural_type,
                            ..
                        } if module
                            .structural_type(structural_type)
                            .is_some_and(|ty| ty.shape.is_shared_readable_byte_view())
                    )
                }),
            _ => false,
        })
    {
        return Ok(BorrowedLoanSources::Single(BorrowedLoanSource::Owner));
    }
    if view && incoming_view_query(module, machine, &origins).is_ok() {
        return Ok(BorrowedLoanSources::Single(BorrowedLoanSource::Incoming));
    }
    verify_incoming_descriptor_origins(module, machine, view, &origins)?;
    Ok(BorrowedLoanSources::Single(BorrowedLoanSource::Incoming))
}

fn verify_incoming_descriptor_origins(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    view: bool,
    origins: &[crate::descriptor_results::DescriptorSourceOrigin],
) -> Result<(), &'static str> {
    if origins.is_empty() {
        return Err("reference descriptor has no authenticated formation or incoming loan");
    }
    for origin in origins {
        if let crate::descriptor_results::DescriptorSourceOrigin::IncomingContents {
            query,
            projection,
        } = origin
            && (*projection == crate::borrowed_storage::Projection::new(&[])
                || (projection.is_within_region_enclosing_storage()
                    && !projection.upgraded_mutability
                    && !projection.is_native_enclosing_storage()
                    && !projection.indirect
                    && projection.path.is_empty()))
        {
            let parameter = machine
                .structural_parameters
                .iter()
                .find(|parameter| parameter.place == query.root)
                .ok_or("incoming reference occurrence names no declared input")?;
            query
                .validate(&module.types.structural_types, parameter.structural_type)
                .ok_or("incoming reference occurrence has no exact declared path")?;
            let valid_view = view
                && borrowed_query_descriptor_shape(module, parameter.structural_type, query)
                    .is_some();
            if valid_view {
                continue;
            }
            let selected = query
                .selected_type(&module.types.structural_types, parameter.structural_type)
                .flatten()
                .and_then(|ty| {
                    terminal_psi::find_structural_type(&module.types.structural_types, ty)
                })
                .ok_or("incoming reference occurrence has no exact declared path")?;
            if matches!(selected.shape, StructuralTypeShape::Reference { .. })
                || view
                    && crate::descriptor_results::is_descriptor(
                        module.types.structural_types.iter(),
                        selected.id,
                    )
            {
                continue;
            }
            return Err("incoming reference parent is not an original contained reference leaf");
        }
        let original = origin
            .captured_entry_slot()
            .ok_or("reference descriptor has no authenticated formation or incoming loan")?;
        let parameter = machine
            .structural_parameters
            .iter()
            .find(|parameter| parameter.place == original.root)
            .ok_or("incoming reference occurrence names no declared input")?;
        let path = crate::descriptor_lifetimes::descriptor_path(
            &module.types.structural_types,
            parameter.structural_type,
            &original.path,
        )
        .ok_or("incoming reference occurrence has no exact declared path")?;
        if !crate::projection_stays_in_inline_storage(
            module.types.structural_types.iter(),
            parameter.structural_type,
            &path,
        ) || !crate::runtime_structural_path_tip(
            module.types.structural_types.iter(),
            parameter.structural_type,
            &path,
        )
        .is_some_and(|row| {
            matches!(row.shape, StructuralTypeShape::Reference { .. })
                || view
                    && crate::descriptor_results::is_descriptor(
                        module.types.structural_types.iter(),
                        row.id,
                    )
        }) {
            return Err("incoming reference parent is not an original contained reference leaf");
        }
    }
    Ok(())
}
