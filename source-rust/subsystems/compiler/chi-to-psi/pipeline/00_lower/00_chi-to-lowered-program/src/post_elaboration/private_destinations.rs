use super::PrivateDestination;
use application_identity::callback_declarations::PrivateCallbackSlotSelection;
use application_identity::conformance_identity::ConformanceIdentityDescription;
use layout_plans::PrivateCallbackLayoutDemandReport;
use std::sync::Arc;
type Demand = PrivateCallbackLayoutDemandReport<PrivateCallbackSlotSelection>;
pub(super) fn demands(
    destinations: Vec<PrivateDestination>,
    semantic: &str,
    layout: &str,
) -> Vec<Demand> {
    let mut result = Vec::with_capacity(destinations.len());
    for PrivateDestination {
        declaration,
        callback,
        requirement,
        placements,
    } in destinations
    {
        let trait_name = "core::layout::PrivateCallbackSlot";
        let identity = ConformanceIdentityDescription {
            declaration: &declaration,
            trait_name,
            trait_arguments: &[semantic, layout, &callback],
            ..Default::default()
        };
        let encoding = identity.encoded_bytes();
        let (application_report_fingerprint, application_commitment) =
            application_identity::conformance_identity::source_identity_commitments(&encoding);
        let slot_application = PrivateCallbackSlotSelection {
            declaration_identity: Arc::from(declaration.as_str()),
            trait_identity: trait_name.into(),
            semantic_identity: semantic.into(),
            layout_identity: layout.into(),
            requirement_identity: requirement.as_str().into(),
            application_report_fingerprint,
            application_commitment,
            application_encoding: encoding.into(),
        };
        result.push(Demand {
            slot_application,
            slot_identity: format!("{declaration}#{application_report_fingerprint:016x}").into(),
            layout_subject_identity: layout.into(),
            callback_requirement_identity: requirement.into(),
            placements,
        });
    }
    result.sort_by(|a, b| a.slot_identity.cmp(&b.slot_identity));
    result
}
// A natural record can contain fields with authored storage. Commit the
// checked source identities on each inline path to a private destination,
// including its natural parents. The slot geometry stays target-specific.
pub(super) fn bind_paths(module: &mut terminal_psi::TerminalModule) -> Result<(), &'static str> {
    let catalog = &module.layouts.native_layouts;
    let mut paths = arena::IdSet::new();
    for layout in catalog.records() {
        if catalog
            .realizations(layout)
            .map_err(|_| "missing private layout targets")?
            .iter()
            .any(|r| !r.report.private_callback_demands.is_empty())
        {
            paths.insert(layout.record);
        }
    }
    // By-value fields refer to earlier records in declaration order.
    for ty in &module.types.structural_types {
        if let terminal_psi::StructuralTypeShape::Record { fields, .. } = &ty.shape
            && fields.iter().any(|field| {
                field
                    .field_type
                    .as_structural()
                    .is_some_and(|child| paths.contains(child))
            })
        {
            paths.insert(ty.id);
        }
    }
    let mut updated = terminal_psi::NativeLayoutCatalog::default();
    for layout in catalog.records() {
        let realizations = catalog
            .realizations(layout)
            .map_err(|_| "lost native layout target")?;
        if !paths.contains(layout.record) {
            let fields = catalog
                .fields(layout)
                .map_err(|_| "lost native layout fields")?;
            updated.insert(
                layout.record,
                layout.data_identity,
                layout.policy_identity,
                layout.semantic_identity,
                fields.iter().cloned(),
                realizations.iter().cloned(),
            );
            continue;
        }
        let record = module
            .structural_type(layout.record)
            .ok_or("missing private destination owner")?;
        let fields = record
            .shape
            .record_fields()
            .ok_or("private destination owner is not a record")?;
        if record.declaration_identity.is_absent()
            || fields
                .iter()
                .any(|field| field.declaration_identity.is_absent())
        {
            return Err("callback path lost a nominal record or field declaration");
        }
        let data = if layout.data_identity.is_absent() {
            record.declaration_identity
        } else {
            layout.data_identity
        };
        updated.insert(
            layout.record,
            data,
            layout.policy_identity,
            layout.semantic_identity,
            fields
                .iter()
                .map(|field| terminal_psi::NativeLayoutFieldIdentity {
                    field: field.id,
                    declaration_identity: field.declaration_identity,
                }),
            realizations.iter().cloned(),
        );
    }
    module.layouts.native_layouts = updated;
    Ok(())
}
