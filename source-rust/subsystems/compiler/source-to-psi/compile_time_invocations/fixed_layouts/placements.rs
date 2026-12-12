//! A layout policy returns its public fields as ordinary data. Its sealed
//! placement calls record the actual second argument and the exact slot selected
//! at that call. Only executed calls contribute a private field.
use super::PrivateLayoutPlacementReceipt;
use crate::compile_time_invocations::BuildTimeValue;
use crate::source_state::expression::{ExpressionHandle, StaticMachineArgument};
use crate::source_state::{PlanLaidGeometry, PlanLaidSchemaField, PrivateCallbackSlotApplication};
use checked_program_to_psi as production;
use language_core::sealed_intrinsics::SealedIntrinsic;
use layout_plans::{LayoutPlacementReport, PrivateCallbackLayoutDemandReport};
use semantic_vocabulary::{CanonicalStructuralPathSegment as Path, StructuralTypeId};
use symbols::SymbolHandle;
use terminal_interpreter::{TerminalCallObservation, TerminalProgram, TerminalStorageContents};
use terminal_psi::{StructuralTypeShape, TerminalModule};

pub(super) struct Site<'source> {
    pub call: TerminalCallObservation,
    expression: ExpressionHandle,
    slot: &'source StaticMachineArgument,
    parameter: Option<StructuralTypeId>,
}

pub(super) fn executed_sites<'s>(
    accepted: &'s production::AcceptedTerminalSource,
    module: &TerminalModule,
) -> Result<Vec<Site<'s>>, String> {
    let typed = accepted.source();
    let mut placements: Vec<_> = accepted
        .closure()
        .elaboration()
        .machines
        .iter()
        .filter_map(|(id, &symbol)| {
            (typed.symbols.sealed_intrinsic(symbol)
                == Some(SealedIntrinsic::PrivateLayoutPlacement))
            .then_some(id)
        })
        .collect();
    if placements.is_empty() {
        return Ok(Vec::new());
    }
    if placements.len() > 1 && !placements.is_sorted() {
        placements.sort_unstable();
    }
    // Match both directions: missing correspondence would make a private slot
    // look like padding. Index only the calls to the sealed placement helpers.
    let single_placement = (placements.len() == 1).then(|| placements[0]);
    let mut emitted: Vec<_> = module
        .machines
        .iter()
        .flat_map(|machine| {
            machine
                .module_invocations()
                .map(move |call| ((machine.id, call.site), call.inputs.callee))
        })
        .filter(|(_, callee)| match single_placement {
            Some(only) => *callee == only,
            None => placements.binary_search(callee).is_ok(),
        })
        .collect();
    if emitted.len() > 1 && !emitted.is_sorted_by_key(|(site, _)| *site) {
        emitted.sort_unstable_by_key(|(site, _)| *site);
    }
    let mut sites = Vec::with_capacity(emitted.len());
    for row in accepted.emitted_source_calls() {
        let crate::source_state::SourceNode::Expression(expression) = row.source else {
            continue;
        };
        let Some(call) = typed.expression_table.call_node(expression) else {
            continue;
        };
        let Some(private) = &call.private_layout_operation else {
            continue;
        };
        let symbol = typed.symbols.get(call.target_symbol).parent;
        if typed.symbols.sealed_intrinsic(symbol) != Some(SealedIntrinsic::PrivateLayoutPlacement) {
            return Err("private layout placement did not call the sealed core declaration".into());
        }
        let position = emitted
            .binary_search_by_key(&(row.machine, row.site), |(site, _)| *site)
            .map_err(|_| "private layout call has no emitted invocation")?;
        let callee = emitted[position].1;
        if accepted.closure().elaboration().machines.get(callee) != Some(&symbol) {
            return Err("private layout call targets another machine".into());
        }
        let target = module
            .machine(callee)
            .ok_or("private layout call lost its callee")?;
        let argument = 1;
        let parameter = target
            .structural_parameters
            .iter()
            .find(|p| p.position == argument)
            .map(|p| p.structural_type);
        sites.push(Site {
            call: TerminalCallObservation {
                caller: row.machine,
                site: row.site,
                callee,
                argument,
            },
            expression,
            slot: &private.selected_slot,
            parameter,
        });
    }
    if sites.len() > 1 && !sites.is_sorted_by_key(|row| (row.call.caller, row.call.site)) {
        sites.sort_unstable_by_key(|row| (row.call.caller, row.call.site));
    }
    if sites.windows(2).any(|pair| {
        (pair[0].call.caller, pair[0].call.site) == (pair[1].call.caller, pair[1].call.site)
    }) {
        return Err("private layout repeats an emitted call site".into());
    }
    if emitted.len() != sites.len() {
        return Err("emitted private placement is missing its declared slot selection".into());
    }
    Ok(sites)
}

pub(super) fn decode(
    program: &TerminalProgram<'_>,
    sites: &[Site<'_>],
    events: Vec<terminal_interpreter::ObservedTerminalCall>,
) -> Result<Vec<PrivateLayoutPlacementReceipt>, String> {
    events
        .into_iter()
        .map(|event| {
            let site_index = sites
                .binary_search_by_key(&(event.call.caller, event.call.site), |row| {
                    (row.call.caller, row.call.site)
                })
                .map_err(|_| "unrecognized private layout execution")?;
            let site = &sites[site_index];
            if site.call != event.call {
                return Err("private layout execution names another callee or argument".into());
            }
            let scalar = |value: &TerminalStorageContents| match value {
                TerminalStorageContents::Scalar { value, .. } => {
                    build_time_evaluation::projection::scalar_result(program, value.clone())
                }
                _ => Err("private placement argument has a non-scalar leaf".into()),
            };
            let placement = if let Some(parameter) = site.parameter {
                let owner = program
                    .module()
                    .structural_type(parameter)
                    .ok_or("private placement lost its FieldPlan declaration")?;
                let StructuralTypeShape::Sum { cases } = &owner.shape else {
                    return Err("private placement requires a FieldPlan sum".into());
                };
                let case_id = event
                    .values
                    .iter()
                    .find_map(|row| match (&row.path[..], &row.contents) {
                        ([], TerminalStorageContents::Case(id)) => Some(*id),
                        _ => None,
                    })
                    .ok_or("private placement lacks its executed FieldPlan case")?;
                let case = cases
                    .iter()
                    .find(|case| case.id == case_id)
                    .ok_or("private placement has an unknown FieldPlan case")?;
                if event.values.len() != case.fields.len() + 1 {
                    return Err("private placement has incomplete or extra FieldPlan values".into());
                }
                let label = |identity| {
                    program
                        .module()
                        .identities
                        .text(identity)
                        .ok_or("private placement lost a FieldPlan member identity")
                };
                let mut payload = Vec::with_capacity(case.fields.len());
                for field in &case.fields {
                    let row = event
                        .values
                        .iter()
                        .find(|row| row.path == [Path::Case(case_id), Path::Field(field.id)])
                        .ok_or("private placement lost an active FieldPlan field")?;
                    payload.push((label(field.identity)?.to_owned(), scalar(&row.contents)?));
                }
                BuildTimeValue::Case {
                    variant: label(case.identity)?.to_owned(),
                    payload,
                }
            } else {
                let [row] = event.values.as_slice() else {
                    return Err("private offset placement has no single scalar argument".into());
                };
                if !row.path.is_empty() {
                    return Err("private offset placement has a non-root argument".into());
                }
                scalar(&row.contents)?
            };
            Ok(PrivateLayoutPlacementReceipt {
                operation_expression: site.expression,
                selected_slot: site.slot.clone(),
                placement,
            })
        })
        .collect()
}

fn placement(value: &BuildTimeValue) -> Result<LayoutPlacementReport, String> {
    if let BuildTimeValue::Int(_) = value {
        return Ok(LayoutPlacementReport::At {
            offset: super::validation::count(value, "offset")?,
        });
    }
    field_plan(value)
}

/// Decode the placement value returned by an executed public or private policy entry.
pub(super) fn field_plan(value: &BuildTimeValue) -> Result<LayoutPlacementReport, String> {
    let BuildTimeValue::Case { variant, payload } = value else {
        return Err("layout field representation is not a FieldPlan case".into());
    };
    let field = |name| {
        payload
            .iter()
            .find(|(label, _)| label == name)
            .ok_or_else(|| format!("layout FieldPlan lacks {name}"))
            .and_then(|(_, value)| super::validation::count(value, name))
    };
    let variant = variant.rsplit("::").next().unwrap_or(variant);
    match (variant, payload.as_slice()) {
        ("At", [(label, offset)]) if label == "offset" => Ok(LayoutPlacementReport::At {
            offset: super::validation::count(offset, "offset")?,
        }),
        ("At", _) if payload.len() == 1 => Ok(LayoutPlacementReport::At {
            offset: field("offset")?,
        }),
        ("Bits", [(k0, v0), (k1, v1), (k2, v2), (k3, v3), (k4, v4)])
            if k0 == "container"
                && k1 == "container_width"
                && k2 == "destination_lsb"
                && k3 == "source_lsb"
                && k4 == "width" =>
        {
            Ok(LayoutPlacementReport::Bits {
                container: super::validation::count(v0, "container")?,
                container_width: super::validation::count(v1, "container_width")?,
                destination_lsb: super::validation::count(v2, "destination_lsb")?,
                source_lsb: super::validation::count(v3, "source_lsb")?,
                width: super::validation::count(v4, "width")?,
            })
        }
        ("Bits", _) if payload.len() == 5 => Ok(LayoutPlacementReport::Bits {
            container: field("container")?,
            container_width: field("container_width")?,
            destination_lsb: field("destination_lsb")?,
            source_lsb: field("source_lsb")?,
            width: field("width")?,
        }),
        _ => Err(format!(
            "layout representation `{variant}` has no established fixed-field validation"
        )),
    }
}

pub(super) fn close(
    typed: &mut crate::source_state::TypedTrees,
    accepted: &crate::source_state::FrozenTypedTrees,
    receipts: &[PrivateLayoutPlacementReceipt],
    owner: SymbolHandle,
    policy: &StaticMachineArgument,
    semantic: crate::source_state::types::TypeReferenceHandle,
    sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<Vec<PrivateCallbackLayoutDemandReport<PrivateCallbackSlotApplication>>, String> {
    use crate::source_state::type_identity::{
        IndexIdentityArgument, portable_applied_index_identity,
    };
    if receipts.is_empty() {
        return Ok(Vec::new());
    }
    let identity = |argument| {
        portable_applied_index_identity(typed, argument, owner, &[])
            .and_then(|id| typed.type_identity_text(id))
            .ok_or("active layout policy lost its applied identity")
    };
    let layout = identity(IndexIdentityArgument::StaticArgument(policy))?;
    let semantic = identity(IndexIdentityArgument::TypeArgument(semantic))?;
    let mut close_group = |first: &PrivateLayoutPlacementReceipt,
                           group: &mut dyn Iterator<Item = &PrivateLayoutPlacementReceipt>,
                           group_len: usize|
     -> Result<
        PrivateCallbackLayoutDemandReport<PrivateCallbackSlotApplication>,
        String,
    > {
        let slot = typed.private_callback_slot_application(&first.selected_slot, owner, sources)?;
        let selected = &slot.selection;
        if selected.declaration_identity
            != accepted.normalized_hermetic_symbol_identity(first.selected_slot.symbol)?
        {
            return Err(
                "internal compiler error: layout record selects a different source declaration"
                    .into(),
            );
        }
        if selected.layout_identity != layout || selected.semantic_identity != semantic {
            return Err("private callback slot belongs to another layout or semantic type".into());
        }
        let mut placements = Vec::with_capacity(group_len);
        for receipt in group {
            if receipt.selected_slot.const_literal.is_some()
                || receipt.selected_slot.evidence_projection.is_some()
                || receipt.selected_slot.application.is_some()
                || receipt
                    .selected_slot
                    .authored_machine_application
                    .is_valid()
            {
                return Err("private callback slot changes its closed application".into());
            }
            placements.push(placement(&receipt.placement)?);
        }
        if placements.len() > 1
            && !placements.is_sorted_by_key(layout_plans::layout_placement_sort_key)
        {
            placements.sort_unstable_by_key(layout_plans::layout_placement_sort_key);
        }
        Ok(PrivateCallbackLayoutDemandReport {
            slot_identity: format!(
                "{}#{:016x}",
                selected.declaration_identity, selected.application_report_fingerprint
            ),
            layout_subject_identity: layout.clone(),
            callback_requirement_identity: selected.requirement_identity.clone(),
            slot_application: slot,
            placements,
        })
    };
    let mut demands = Vec::with_capacity(receipts.len());
    if receipts.len() <= 1
        || receipts.is_sorted_by_key(|r| {
            (
                r.selected_slot.symbol.arena_index(),
                r.selected_slot.symbol.generation(),
            )
        })
    {
        for group in
            receipts.chunk_by(|left, right| left.selected_slot.symbol == right.selected_slot.symbol)
        {
            demands.push(close_group(&group[0], &mut group.iter(), group.len())?);
        }
    } else {
        let mut rows = receipts.iter().collect::<Vec<_>>();
        rows.sort_unstable_by_key(|r| {
            (
                r.selected_slot.symbol.arena_index(),
                r.selected_slot.symbol.generation(),
            )
        });
        for group in
            rows.chunk_by(|left, right| left.selected_slot.symbol == right.selected_slot.symbol)
        {
            demands.push(close_group(
                group[0],
                &mut group.iter().copied(),
                group.len(),
            )?);
        }
    }
    if demands.len() > 1
        && !demands.is_sorted_by(|left, right| left.slot_identity <= right.slot_identity)
    {
        demands.sort_unstable_by(|left, right| left.slot_identity.cmp(&right.slot_identity));
    }
    Ok(demands)
}

pub(super) fn validate(
    typed: &crate::source_state::TypedTrees,
    geometry: &PlanLaidGeometry,
    fields: &[PlanLaidSchemaField],
    target: &layout_plans::LayoutTargetFacts,
) -> Result<(), String> {
    if geometry.private_callback_demands.is_empty() {
        return Ok(());
    }
    let layout = geometry.validated_layout.record()?;
    let size = layout
        .size
        .ok_or("private callback slots require fixed storage")?;
    let mut occupied = Vec::with_capacity(fields.len() + geometry.private_callback_demands.len());
    for field in fields {
        let storage = field.record_storage(layout, typed.symbols.name(field.schema_field))?;
        occupied.extend(storage.occupied_bits(field.byte_size, target.little_endian)?);
    }
    let mut physical = Vec::new();
    for demand in &geometry.private_callback_demands {
        let placements = if target.little_endian {
            demand.placements.as_slice()
        } else {
            physical.clear();
            for placement in &demand.placements {
                let LayoutPlacementReport::Bits {
                    container,
                    container_width,
                    destination_lsb,
                    source_lsb,
                    width,
                } = *placement
                else {
                    physical.push(*placement);
                    continue;
                };
                // Validate the original transfer as well as its physical bytes;
                // splitting it must not hide an out-of-bounds container.
                if container_width > 64
                    || width > 64
                    || container
                        .checked_add(container_width / 8)
                        .is_none_or(|end| end > size)
                {
                    return Err(
                        "private callback bit fragment exceeds its transfer container".into(),
                    );
                }
                let fragment = semantic_vocabulary::AuthoredBitFragment {
                    container_byte_offset: container,
                    container_width_bits: container_width,
                    destination_lsb,
                    source_lsb,
                    width,
                };
                for part in fragment
                    .physical_byte_fragments()
                    .ok_or("invalid private callback bit fragment")?
                {
                    physical.push(LayoutPlacementReport::Bits {
                        container: part.container_byte_offset,
                        container_width: part.container_width_bits,
                        destination_lsb: part.destination_lsb,
                        source_lsb: part.source_lsb,
                        width: part.width,
                    });
                }
            }
            &physical
        };
        occupied.extend(
            layout_plans::validate_private_callback_placements(
                placements,
                target.pointer_size,
                target.pointer_alignment,
                size,
                layout.align,
            )?
            .into_iter()
            .map(|(start, end)| (u128::from(start), u128::from(end))),
        );
    }
    if occupied.len() > 1 && !occupied.is_sorted() {
        occupied.sort_unstable();
    }
    if occupied.windows(2).any(|pair| pair[0].1 > pair[1].0) {
        return Err("private callback placement overlaps other storage in its layout".into());
    }
    Ok(())
}
