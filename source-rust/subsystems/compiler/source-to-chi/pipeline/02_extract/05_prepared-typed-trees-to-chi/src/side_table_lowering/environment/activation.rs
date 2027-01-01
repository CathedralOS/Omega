//! Pre-extract sealed activation metadata from frozen syntax and Stages 02–04 side-tables.

use application_identity::type_identity::{
    compiler_type_identity, encoding::bare, vocabulary::TypeForm,
};
pub(super) use chi_internal::handoff::{
    PreExtractedActivation, PreExtractedReplyIssuer, PreExtractedReplyIssuerArgs,
    PreExtractedTypeIdentity,
};
use language_core::bundled_files::BundledFile;
use semantic_vocabulary::MachineId;
use terminal_psi::TerminalActivationStorage as Storage;

use super::context::SideTableContext;

fn pre_extract_type_identity(
    context: &SideTableContext<'_>,
    raw_argument: u32,
) -> PreExtractedTypeIdentity {
    use semantic_vocabulary::ScalarType;
    use typed_trees::side_table::{TypeId, TypeKind};
    let Some(type_id) = TypeId::new(raw_argument) else {
        return PreExtractedTypeIdentity::Error("activation type argument missing TypeId");
    };
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return PreExtractedTypeIdentity::Error("activation type argument missing type row");
    };
    match row.kind {
        TypeKind::Unit => PreExtractedTypeIdentity::Fixed(bare(TypeForm::Unit).into_boxed_str()),
        TypeKind::Bool => match super::boundary_boolean_identity(&context.typed.type_pool, type_id)
        {
            Some(identity) => PreExtractedTypeIdentity::Fixed(identity.into_boxed_str()),
            None => PreExtractedTypeIdentity::Error("invalid activation Boolean type argument"),
        },
        TypeKind::Int => {
            let Some(integer) = context.integer_type(type_id) else {
                return PreExtractedTypeIdentity::Error("unsupported activation integer type");
            };
            match terminal_semantics::calls::owned_activation::scalar_identity(ScalarType::Integer(
                integer,
            )) {
                Some(identity) => PreExtractedTypeIdentity::Fixed(identity.into_boxed_str()),
                None => PreExtractedTypeIdentity::Error("missing integer identity"),
            }
        }
        TypeKind::Float => match row.data_first {
            32 => PreExtractedTypeIdentity::Fixed(compiler_type_identity("f32").into_boxed_str()),
            64 => PreExtractedTypeIdentity::Fixed(compiler_type_identity("f64").into_boxed_str()),
            _ => PreExtractedTypeIdentity::Error("unsupported activation float type"),
        },
        _ => {
            let Some(record_id) = context.record_for_type(type_id).or_else(|| {
                (row.kind == TypeKind::Data)
                    .then(|| context.record_for_symbol(row.data_first))
                    .flatten()
            }) else {
                return PreExtractedTypeIdentity::Error(
                    "activation structural type argument not lowered",
                );
            };
            PreExtractedTypeIdentity::Record(record_id)
        }
    }
}

pub(super) fn pre_extract(context: &SideTableContext<'_>) -> PreExtractedActivation {
    if context.activation_applications.is_empty() {
        return PreExtractedActivation {
            storages: Vec::new(),
            lease_modes: Vec::new(),
            type_arg_identities: Vec::new(),
            app_workers: Vec::new(),
            reply_custody_entry: None,
            reply_issuers: Vec::new(),
            has_sources: context.sources.is_some(),
        };
    }
    let mut raw_args: Vec<u32> = Vec::new();
    let mut app_workers: Vec<(usize, u32, MachineId)> = Vec::new();
    for (app_index, (_, arguments)) in context.activation_applications.iter().enumerate() {
        let slice = arguments.as_slice();
        for &arg in slice {
            raw_args.push(arg);
            if let Some(worker_id) = context.callback_machine(arg, slice) {
                app_workers.push((app_index, arg, worker_id));
            }
        }
    }
    raw_args.sort_unstable();
    raw_args.dedup();
    app_workers.sort_unstable_by_key(|&(idx, arg, _)| (idx, arg));
    app_workers.dedup_by_key(|&mut (idx, arg, _)| (idx, arg));

    let mut storages = Vec::new();
    let mut lease_modes = Vec::new();
    let mut type_arg_identities = Vec::with_capacity(raw_args.len());
    for &arg in &raw_args {
        if let Some(plan) = storage(context, arg) {
            storages.push((arg, plan));
        }
        if let Some(mode) = lease_mode_name(context, arg) {
            lease_modes.push((arg, mode));
        }
        type_arg_identities.push((arg, pre_extract_type_identity(context, arg)));
    }

    let mut reply_custody_entry: Option<Vec<u8>> = None;
    let mut reply_issuers = Vec::new();
    if let Some(sources) = context.sources {
        for plan in &context.machine_plans {
            let Some(decl) = context.machine_decl(plan.source) else {
                continue;
            };
            let source_id = decl.name.source_span().source_id;
            if sources.bundled_core_file(source_id) != Some(BundledFile::CoreReply) {
                continue;
            }
            if plan.state_index != 0 {
                continue;
            }
            let (kind, args) = match (
                decl.name.as_str(context.syntax),
                context.plan_type_args(plan),
            ) {
                ("new_reply_pair", [argument]) => (
                    "new_reply_pair",
                    PreExtractedReplyIssuerArgs::Reply(pre_extract_type_identity(
                        context, *argument,
                    )),
                ),
                ("new_lease_pair", [mode, payload, reply]) => (
                    "new_lease_pair",
                    PreExtractedReplyIssuerArgs::Lease {
                        mode: lease_mode_name(context, *mode).ok_or("unknown lease issuer mode"),
                        payload: pre_extract_type_identity(context, *payload),
                        reply: pre_extract_type_identity(context, *reply),
                    },
                ),
                _ => continue,
            };
            if reply_custody_entry.is_none()
                && let Some(file) = sources.get(source_id)
                && let Ok(entry) = source_admission::source_identity::canonical_source_entry(file)
            {
                reply_custody_entry = Some(entry);
            }
            reply_issuers.push(PreExtractedReplyIssuer {
                machine_id: plan.machine_id,
                kind,
                args,
            });
        }
    }

    PreExtractedActivation {
        storages,
        lease_modes,
        type_arg_identities,
        app_workers,
        reply_custody_entry,
        reply_issuers,
        has_sources: context.sources.is_some(),
    }
}

fn storage(context: &SideTableContext<'_>, argument: u32) -> Option<Storage> {
    use syntax_trees::item::{DataMember, Item};
    let symbol = symbol_resolved_trees::side_table::SymbolId::new(
        prepared_source::side_table::decode_spec_symbol(argument)?,
    )?;
    let (owner, ordinal) = context.resolved.variant_owner(symbol)?;
    let syntax = context.syntax;
    let Item::Data(data) = syntax.items.item(context.item_for_symbol(owner.raw())?) else {
        return None;
    };
    if context
        .sources?
        .bundled_core_file(data.name.source_span().source_id)
        != Some(BundledFile::CoreTask)
        || data.name.as_str(syntax) != "ActivationStorage"
    {
        return None;
    }
    let variant = syntax
        .items
        .data_members(data.members)
        .iter()
        .filter_map(|member| match member {
            DataMember::Variant(variant) => Some(variant),
            _ => None,
        })
        .nth(ordinal as usize)?;
    if !syntax.items.data_payload_fields(variant.payload).is_empty() {
        return None;
    }
    match variant.name.as_str(syntax) {
        "Fixed" => Some(Storage::Fixed),
        "Split" => Some(Storage::Split),
        _ => None,
    }
}

fn lease_mode_name(context: &SideTableContext<'_>, argument: u32) -> Option<&'static str> {
    use syntax_trees::item::Item;
    use typed_trees::side_table::{TypeId, TypeKind};
    let value_type = TypeId::new(argument)?;
    let row = context.typed.type_pool.row(value_type)?;
    if row.kind != TypeKind::Data {
        return None;
    }
    let Item::Data(data) = context
        .syntax
        .items
        .item(context.item_for_symbol(row.data_first)?)
    else {
        return None;
    };
    if context
        .sources?
        .bundled_core_file(data.name.source_span().source_id)
        != Some(BundledFile::CoreReply)
    {
        return None;
    }
    match data.name.as_str(context.syntax) {
        "SharedLease" => Some("SharedLease"),
        "MutableLease" => Some("MutableLease"),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn activation_boolean_argument_identity_preserves_both_width_words() {
        use prepared_source::side_table::PreparedSideTable;
        use source_text::SourceId;
        use symbol_resolved_trees::side_table::ResolvedSideTable;
        use syntax_trees::SyntaxTrees;
        use typed_trees::side_table::{TypeId, TypedSideTable, TypedSideTableCounts};

        let syntax = SyntaxTrees::new(SourceId(1));
        let dense = syntax.dense_index();
        let resolved = ResolvedSideTable::from_dense_index(&dense);
        let mut typed = TypedSideTable::from_counts(TypedSideTableCounts::default());
        let byte = typed.type_pool.intern_boolean(8).unwrap();
        let wide = typed.type_pool.intern_boolean((1 << 32) + 8).unwrap();
        let prepared = PreparedSideTable::new();
        let context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);

        let PreExtractedTypeIdentity::Fixed(byte_id) =
            pre_extract_type_identity(&context, byte.raw())
        else {
            panic!("byte boolean identity must be fixed");
        };
        let PreExtractedTypeIdentity::Fixed(wide_id) =
            pre_extract_type_identity(&context, wide.raw())
        else {
            panic!("wide boolean identity must be fixed");
        };
        assert_ne!(byte_id, wide_id);
        assert!(wide_id.contains(&format!("bool{}", (1u64 << 32) + 8)));
        let _ = TypeId::BOOL;
    }
}
