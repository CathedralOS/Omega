//! Source provider policy becomes declared Terminal selections before source
//! is released. Selection is descriptive; body refinement and permissions are
//! separate ordinary judgments.

use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
use semantic_vocabulary::{MachineId, PackageKeyIdentity};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

pub(crate) use lowered_source_publication::provider_selections::{ProviderSelections, ProviderUse};

pub(crate) struct SourceProviderSelections<'source> {
    pub(crate) source: &'source crate::source_state::TypedTrees,
    pub(crate) rows: Vec<SourceProviderSelection>,
}

pub(crate) struct SourceProviderSelection {
    pub(crate) use_as: ProviderUse,
    pub(crate) members: Vec<terminal_psi::ProviderExportMember>,
    pub(crate) schema_declaration: String,
    pub(crate) schema_application: String,
    pub(crate) surface: std::sync::Arc<service_surface::ServiceSurface>,
    pub(crate) provider_declaration: SymbolHandle,
    pub(crate) provider_identity: String,
    pub(crate) provider_application: Option<String>,
    pub(crate) provider_package: Option<PackageKeyIdentity>,
    pub(crate) provider_custody: DeclarationCustody,
}

pub(crate) fn publish(
    context: MachineId,
    source: &SourceProviderSelections<'_>,
    elaboration: &mut crate::Elaboration,
) -> Checked<()> {
    use crate::publication::identity;
    if !elaboration.module.interfaces.provider_selections.is_empty()
        || !elaboration.module.interfaces.provider_exports.is_empty()
    {
        return Err(identity(
            context,
            "competing source provider-selection publication",
        ));
    }
    if source.rows.is_empty() {
        return Ok(());
    }
    let source_identities = source
        .source
        .symbols
        .toolchain_source_identities()
        .map_err(|reason| identity(context, reason))?;
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let mut rows: Vec<terminal_psi::TerminalProviderSelection> =
        Vec::with_capacity(source.rows.len());
    let mut schemas: Vec<terminal_psi::TerminalServiceSchema> = Vec::new();
    let mut exports: Vec<terminal_psi::TerminalProviderExport> = Vec::new();
    let source_owner = source.source;
    let prepared = (|| {
        for source in &source.rows {
            if source.provider_identity.is_empty()
                || !source.provider_declaration.is_valid()
                || source.schema_declaration.is_empty()
                || source.surface.root_application_identity()
                    != Some(source.schema_application.as_str())
                || source
                    .provider_application
                    .as_ref()
                    .is_some_and(String::is_empty)
            {
                return Err(identity(
                    context,
                    "source provider selection lost its exact normalized meaning",
                ));
            }
            let declaration = identities.intern(&source.schema_declaration);
            let application = identities.intern(&source.schema_application);
            match &source.use_as {
                ProviderUse::Export => {
                    if exports.iter().any(|row| {
                        row.schema_declaration == declaration
                            && row.schema_application == application
                    }) {
                        return Err(identity(
                            context,
                            "the supplier exports this requirement more than once",
                        ));
                    }
                    let provider_declaration = crate::declare::nominal(
                        source_owner,
                        source_identities,
                        source.provider_declaration,
                        &mut identities,
                    )
                    .map_err(|reason| identity(context, reason))?;
                    schemas.push(terminal_psi::TerminalServiceSchema {
                        declaration,
                        application,
                        surface: std::sync::Arc::clone(&source.surface),
                    });
                    let mut members = source.members.clone();
                    if members.len() > 1 && !members.is_sorted() {
                        members.sort_unstable();
                    }
                    exports.push(terminal_psi::TerminalProviderExport {
                        schema_declaration: declaration,
                        schema_application: application,
                        provider_declaration,
                        provider_identity: identities.intern(&source.provider_identity),
                        members,
                    });
                }
                ProviderUse::Selection {
                    target,
                    composition_mode,
                } => {
                    if rows.iter().any(|row| {
                        row.target == *target
                            && row.schema_declaration == declaration
                            && row.schema_application == application
                    }) {
                        return Err(identity(
                            context,
                            "source provider selection repeats an exact target slot",
                        ));
                    }
                    let provider_declaration = crate::declare::nominal(
                        source_owner,
                        source_identities,
                        source.provider_declaration,
                        &mut identities,
                    )
                    .map_err(|reason| identity(context, reason))?;
                    schemas.push(terminal_psi::TerminalServiceSchema {
                        declaration,
                        application,
                        surface: std::sync::Arc::clone(&source.surface),
                    });
                    rows.push(terminal_psi::TerminalProviderSelection {
                        target: target.clone(),
                        schema_declaration: declaration,
                        schema_application: application,
                        provider_declaration,
                        provider_identity: identities.intern(&source.provider_identity),
                        provider_application: source
                            .provider_application
                            .as_ref()
                            .map(|value| identities.intern(value)),
                        provider_package: source.provider_package,
                        provider_custody: source.provider_custody,
                        composition_mode: *composition_mode,
                    });
                }
            }
        }
        Ok(())
    })();
    elaboration.module.identities = identities.build();
    prepared?;
    elaboration.module.interfaces.service_schemas = terminal_psi::TerminalServiceSchema::join(
        &elaboration.module.interfaces.service_schemas,
        &schemas,
    )
    .map_err(|reason| identity(context, reason))?;
    elaboration.module.interfaces.provider_selections = rows;
    if exports.len() > 1
        && !exports.is_sorted_by_key(|row| (row.schema_declaration, row.schema_application))
    {
        exports.sort_unstable_by_key(|row| (row.schema_declaration, row.schema_application));
    }
    elaboration.module.interfaces.provider_exports = exports;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::IdTable;
    use terminal_check_tables::RefusalReason;

    #[test]
    fn competing_provider_selection_publication_refuses_as_foreign_identity() {
        let context = MachineId::new(1).expect("1 is nonzero");
        let mut bodies = IdTable::default();
        bodies.push(crate::Body {
            assembly_target_requirement: Default::default(),
            slots: Vec::new(),
            statements: vec![crate::Statement::Arm {
                guard: crate::ArmGuard::Always,
                target: crate::Target::Unit,
                source: crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            }],
        });
        let mut signatures = IdTable::default();
        signatures.push(crate::Signature::unread());
        let mut elaboration =
            crate::lower_bodies(context, &bodies, &signatures, &IdTable::default())
                .expect("trivial body lowers");
        elaboration
            .module
            .interfaces
            .provider_exports
            .push(terminal_psi::TerminalProviderExport {
                schema_declaration: terminal_psi::TerminalIdentityIndex::ABSENT,
                schema_application: terminal_psi::TerminalIdentityIndex::ABSENT,
                provider_declaration: terminal_psi::TerminalIdentityIndex::ABSENT,
                provider_identity: terminal_psi::TerminalIdentityIndex::ABSENT,
                members: Vec::new(),
            });
        let typed = crate::source_state::TypedTrees::default();
        let source = SourceProviderSelections {
            source: &typed,
            rows: Vec::new(),
        };
        let refusal = publish(context, &source, &mut elaboration)
            .expect_err("competing publication must refuse");
        assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
        assert!(
            refusal
                .detail
                .contains("competing source provider-selection publication")
        );
    }
}
