// Choose providers from resolved Build and package records. A Build override
// shadows defaults only where it covers the same applied subject. Preserve the
// first occurrence and its provenance when the same choice is seen again.
use crate::compile_product::provider_declarations::SideTableProviderSelection;
use diagnostics::{Diagnostic, DriverRefusalKind};
use symbol_resolved_trees::side_table::SymbolId;

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct SideTablePreparedProviderChoices {
    pub selections: Vec<SideTableProviderSelection>,
    pub declaration_roots: Vec<SymbolId>,
}

impl SideTablePreparedProviderChoices {
    fn record(&mut self, selection: &SideTableProviderSelection) {
        self.selections.push(selection.clone());
        for symbol in [selection.subject.symbol, selection.provider.symbol] {
            if !self.declaration_roots.contains(&symbol) {
                self.declaration_roots.push(symbol);
            }
        }
    }
}

/// Select the rows for a target, or retain distinct target scopes for a roster
/// without a primary target. Package defaults have already been rejoined.
pub fn prepare_provider_choices_from_side_tables(
    explicit: &[SideTableProviderSelection],
    defaults: &[SideTableProviderSelection],
    target: Option<&str>,
) -> Result<SideTablePreparedProviderChoices, Vec<Diagnostic>> {
    let mut choices = SideTablePreparedProviderChoices::default();
    for layer in [explicit, defaults] {
        let start = choices.selections.len();
        for selection in layer {
            if selection
                .target
                .zip(target)
                .is_some_and(|(scope, name)| scope.canonical_name() != name)
            {
                continue;
            }
            let covers = |existing: &SideTableProviderSelection| {
                existing.target.is_none() || existing.target == selection.target
            };
            if choices.selections[..start].iter().any(|existing| {
                existing.subject.same_slot(&selection.subject)
                    && (target.is_some() || covers(existing))
            }) {
                continue;
            }

            let mut already_covered = false;
            for existing in &choices.selections[start..] {
                if !existing.subject.same_slot(&selection.subject)
                    || existing
                        .target
                        .zip(selection.target)
                        .is_some_and(|(left, right)| left != right)
                {
                    continue;
                }
                if !existing.provider.same_slot(&selection.provider) {
                    let conflict_target = selection
                        .target
                        .or(existing.target)
                        .map(|choice_target| choice_target.canonical_name())
                        .or(target);
                    let message = match conflict_target {
                        Some(name) => format!(
                            "conflicting providers on target `{name}` for slot `{}`: `{}` and `{}`",
                            selection.subject.path, existing.provider.path, selection.provider.path
                        ),
                        None => format!(
                            "provider slot `{}` has conflicting selections `{}` and `{}`",
                            selection.subject.path, existing.provider.path, selection.provider.path
                        ),
                    };
                    return Err(diagnostic(DriverRefusalKind::ConflictingProviders, message));
                }
                already_covered |= covers(existing);
            }
            if !already_covered {
                choices.record(selection);
            }
        }
    }
    Ok(choices)
}

pub fn prepare_export_from_side_tables(
    exports: &[SideTableProviderSelection],
) -> Result<SideTablePreparedProviderChoices, Vec<Diagnostic>> {
    let mut choices = SideTablePreparedProviderChoices::default();
    for export in exports {
        if export.subject.application.is_some() || export.provider.application.is_some() {
            return Err(diagnostic(
                DriverRefusalKind::ProviderSelectionInvalid,
                "an applied generic provider export needs its exact closed application in Psi",
            ));
        }
        if export.target.is_some() {
            return Err(diagnostic(
                DriverRefusalKind::ProviderSelectionInvalid,
                "a supplier export does not choose its receiver or target",
            ));
        }
        if let Some(existing) = choices
            .selections
            .iter()
            .find(|existing| existing.subject.same_slot(&export.subject))
        {
            if existing.provider.symbol != export.provider.symbol {
                return Err(diagnostic(
                    DriverRefusalKind::ConflictingProviders,
                    format!(
                        "conflicting exported providers for slot `{}`: `{}` and `{}`",
                        export.subject.path, existing.provider.path, export.provider.path
                    ),
                ));
            }
            continue;
        }
        choices.record(export);
    }
    choices.declaration_roots.sort_unstable();
    Ok(choices)
}

fn diagnostic(kind: DriverRefusalKind, reason: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic::error(reason).with_refusal_kind(kind)]
}

#[cfg(test)]
mod tests {
    use super::{
        prepare_export_from_side_tables, prepare_provider_choices_from_side_tables as prepare,
    };
    use crate::compile_product::provider_declarations::{
        SideTableProviderSelection, SideTableProviderSelectionIdentity,
    };
    use semantic_vocabulary::source_selections::ProductTarget::{LinuxX86_64, WindowsX86_64};
    use symbol_resolved_trees::side_table::SymbolId;

    fn choice(id: u32) -> SideTableProviderSelection {
        let identity = |raw| SideTableProviderSelectionIdentity {
            symbol: SymbolId::new(raw).unwrap(),
            path: format!("Declaration{raw}").into_boxed_str(),
            application: None,
            application_graph: None,
        };
        SideTableProviderSelection {
            subject: identity(1),
            provider: identity(id),
            target: None,
            composition_mode: Default::default(),
            source_span: Default::default(),
        }
    }

    #[test]
    fn exported_generic_application_requires_exact_psi_identity() {
        let mut export = choice(3);
        export.subject.application = Some(Box::from("Output<u32>"));
        let refusal = prepare_export_from_side_tables(&[export]).unwrap_err();
        assert!(refusal[0].message.contains("exact closed application"));
    }

    #[test]
    fn filtered_override_shadows_competing_defaults_only_on_its_target() {
        let mut build = choice(2);
        build.target = Some(LinuxX86_64);
        let defaults = [choice(3), choice(4)];
        let overrides = [build.clone()];
        let linux = prepare(&overrides, &defaults, Some(LinuxX86_64.canonical_name())).unwrap();
        assert_eq!(
            linux.declaration_roots,
            [build.subject.symbol, build.provider.symbol]
        );
        assert_eq!(linux.selections, overrides);
        let windows = Some(WindowsX86_64.canonical_name());
        for rows in [defaults.clone(), [choice(4), choice(3)]] {
            assert!(
                prepare(&overrides, &rows, windows).unwrap_err()[0]
                    .message
                    .contains("conflicting providers")
            );
        }
        assert_eq!(
            prepare(&overrides, &defaults[..1], None)
                .unwrap()
                .selections,
            [build, choice(3)]
        );
    }

    #[test]
    fn applications_participate_in_both_slot_and_provider_equality() {
        let mut original_choice = choice(2);
        original_choice.provider.application = Some("Writer<u32>".into());
        let mut modified_choice = original_choice.clone();
        modified_choice.provider.application = Some("Writer<u64>".into());
        assert!(
            prepare(
                &[original_choice.clone(), modified_choice.clone()],
                &[],
                None
            )
            .is_err()
        );
        modified_choice.subject.application = Some("Output<u64>".into());
        let rows = [original_choice, modified_choice];
        let choices = prepare(&rows, &rows, None).unwrap();
        assert_eq!(choices.selections, rows);
        assert_eq!(choices.declaration_roots.len(), 2);
    }

    #[test]
    fn disjoint_defaults_coexist_and_duplicates_preserve_first_origin() {
        let mut linux = choice(2);
        linux.target = Some(LinuxX86_64);
        let mut alias = linux.clone();
        alias.provider.path = "OtherPath".into();
        let mut windows = choice(3);
        windows.target = Some(WindowsX86_64);
        let choices = prepare(&[], &[linux.clone(), alias, windows.clone()], None).unwrap();
        assert_eq!(choices.selections, [linux, windows]);
        assert_eq!(choices.declaration_roots.len(), 3);
    }
}
