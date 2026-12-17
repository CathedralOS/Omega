//! The declarations a Product nominates and the entry they become after preparation.
use crate::RootBinding;
use diagnostics::{Diagnostic, DriverRefusalKind};
use prepared_source::side_table::{PreparedSideTable, SpecId};
#[cfg(feature = "legacy-typed-trees")]
use prepared_source::{EntryApplication, PreparedTypedTrees};
use std::borrow::Cow;
use symbol_resolved_trees::side_table::SymbolId;
#[cfg(feature = "legacy-typed-trees")]
use typed_trees::TypedTrees;

/// Resolved root entry binding anchored to a Stage 02 [`SymbolId`] rather than
/// a legacy `TypedTrees` `SymbolHandle`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableRootBinding {
    pub slot: String,
    pub implementation: String,
    pub implementation_symbol: SymbolId,
    pub source_span: Option<source_text::SourceSpan>,
}

/// Side-table counterpart of [`CohortTestBinding`] keyed by Stage 02 [`SymbolId`]
/// and Stage 04 [`SpecId`], with zero `TypedTrees` dependency.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum SideTableCohortTestBinding {
    Direct(SideTableRootBinding),
    Applied {
        test: SideTableRootBinding,
        spec_id: SpecId,
    },
}

/// Side-table counterpart of [`ProductRoots`] reading specializations directly
/// from [`PreparedSideTable`] without `TypedTrees` or `PreparedTypedTrees`.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum SideTableProductRoots {
    Direct(Vec<SideTableRootBinding>),
    Applied {
        test: SideTableRootBinding,
        spec_id: SpecId,
    },
    Cohort {
        slots: Vec<SideTableCohortTestBinding>,
        specializations: Vec<SpecId>,
    },
}

#[allow(dead_code)]
impl SideTableProductRoots {
    /// Direct root bindings that are already executable before Stage 04 specialization.
    pub(in super::super) fn direct(&self) -> &[SideTableRootBinding] {
        match self {
            Self::Direct(bindings) => bindings,
            Self::Cohort { slots, .. } => match slots.first() {
                Some(SideTableCohortTestBinding::Direct(primary)) => std::slice::from_ref(primary),
                _ => &[],
            },
            Self::Applied { .. } => &[],
        }
    }

    /// Stage 04 specializations nominated by this Product's entry roots.
    pub(in super::super) fn specializations(&self) -> &[SpecId] {
        match self {
            Self::Direct(_) => &[],
            Self::Applied { spec_id, .. } => std::slice::from_ref(spec_id),
            Self::Cohort {
                specializations, ..
            } => specializations,
        }
    }

    /// Side-table counterpart of `ProductRoots::layout_origins`: collects all
    /// root bindings and validates applied test-adapter specializations against
    /// [`PreparedSideTable`] with zero `TypedTrees` dependency.
    pub(in super::super) fn layout_origins_from_side_tables(
        &self,
        prepared: &PreparedSideTable,
    ) -> Result<Vec<SideTableRootBinding>, Vec<Diagnostic>> {
        let lookup_adapter_symbol = |spec_id: SpecId| -> Result<SymbolId, Vec<Diagnostic>> {
            let Some(spec) = prepared.specs.get(spec_id.zero_based_index()) else {
                return Err(vec![
                    Diagnostic::error(
                        "test adapter specialization is missing from this Product's PreparedSideTable",
                    )
                    .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                ]);
            };
            SymbolId::new(spec.declaration_symbol_id).ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "test adapter specialization carries an invalid Stage 02 SymbolId",
                    )
                    .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                ]
            })
        };
        match self {
            Self::Direct(bindings) => Ok(bindings.clone()),
            Self::Applied { test, spec_id } => {
                let adapter_symbol = lookup_adapter_symbol(*spec_id)?;
                Ok(vec![
                    test.clone(),
                    SideTableRootBinding {
                        slot: test.slot.clone(),
                        implementation: test.implementation.clone(),
                        implementation_symbol: adapter_symbol,
                        source_span: test.source_span,
                    },
                ])
            }
            Self::Cohort { slots, .. } => {
                let mut origins = Vec::with_capacity(slots.len() + 2);
                let mut seen_adapters: Vec<SymbolId> = Vec::new();
                for slot in slots {
                    match slot {
                        SideTableCohortTestBinding::Direct(binding) => {
                            origins.push(binding.clone());
                        }
                        SideTableCohortTestBinding::Applied { test, spec_id } => {
                            origins.push(test.clone());
                            let adapter_symbol = lookup_adapter_symbol(*spec_id)?;
                            if !seen_adapters.contains(&adapter_symbol) {
                                seen_adapters.push(adapter_symbol);
                                origins.push(SideTableRootBinding {
                                    slot: test.slot.clone(),
                                    implementation: test.implementation.clone(),
                                    implementation_symbol: adapter_symbol,
                                    source_span: test.source_span,
                                });
                            }
                        }
                    }
                }
                Ok(origins)
            }
        }
    }

    /// Resolve applied test-adapter specializations directly against [`PreparedSideTable`]
    /// without touching `TypedTrees` or `PreparedTypedTrees`.
    pub(in super::super) fn specialized_from_side_table(
        &self,
        prepared: &PreparedSideTable,
    ) -> Result<
        Option<(
            SideTableRootBinding,
            Vec<(SideTableRootBinding, SpecId, SymbolId)>,
            Vec<SymbolId>,
        )>,
        Vec<Diagnostic>,
    > {
        let lookup_entry_symbol = |spec_id: SpecId| -> Result<SymbolId, Vec<Diagnostic>> {
            let entry = prepared.specialization(spec_id).ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "source preparation lost the selected test adapter specialization",
                    )
                    .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                ]
            })?;
            SymbolId::new(entry.declaration_symbol_id).ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "selected test adapter specialization has no Stage 02 declaration symbol",
                    )
                    .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                ]
            })
        };

        match self {
            Self::Direct(_) => Ok(None),
            Self::Applied { test, spec_id } => {
                let entry_symbol = lookup_entry_symbol(*spec_id)?;
                let binding = SideTableRootBinding {
                    slot: test.slot.clone(),
                    implementation: test.implementation.clone(),
                    implementation_symbol: entry_symbol,
                    source_span: test.source_span,
                };
                Ok(Some((
                    binding,
                    vec![(test.clone(), *spec_id, entry_symbol)],
                    vec![entry_symbol],
                )))
            }
            Self::Cohort { slots, .. } => {
                let mut primary = None;
                let mut cohort_entries = Vec::with_capacity(slots.len());
                let mut applied_checks = Vec::new();
                for slot in slots {
                    match slot {
                        SideTableCohortTestBinding::Direct(binding) => {
                            if primary.is_none() {
                                primary = Some(binding.clone());
                            }
                            cohort_entries.push(binding.implementation_symbol);
                        }
                        SideTableCohortTestBinding::Applied { test, spec_id } => {
                            let entry_symbol = lookup_entry_symbol(*spec_id)?;
                            if primary.is_none() {
                                primary = Some(SideTableRootBinding {
                                    slot: test.slot.clone(),
                                    implementation: test.implementation.clone(),
                                    implementation_symbol: entry_symbol,
                                    source_span: test.source_span,
                                });
                            }
                            applied_checks.push((test.clone(), *spec_id, entry_symbol));
                            cohort_entries.push(entry_symbol);
                        }
                    }
                }
                Ok(primary.map(|first| (first, applied_checks, cohort_entries)))
            }
        }
    }
}

#[cfg(feature = "legacy-typed-trees")]
pub(crate) enum CohortTestBinding {
    Direct(RootBinding),
    Applied {
        test: RootBinding,
        application: EntryApplication,
    },
}

#[cfg(feature = "legacy-typed-trees")]
pub(crate) enum ProductRoots {
    Direct(Vec<RootBinding>),
    Applied {
        test: RootBinding,
        application: EntryApplication,
    },
    Cohort {
        slots: Vec<CohortTestBinding>,
        applications: Vec<EntryApplication>,
    },
}

#[cfg(feature = "legacy-typed-trees")]
impl ProductRoots {
    /// An applied entry has no executable declaration until stage 04 closes it.
    pub(in super::super) fn direct(&self) -> &[RootBinding] {
        match self {
            Self::Direct(bindings) => bindings,
            Self::Cohort { slots, .. } => match slots.first() {
                Some(CohortTestBinding::Direct(primary)) => std::slice::from_ref(primary),
                _ => &[],
            },
            Self::Applied { .. } => &[],
        }
    }

    /// Both authored bodies can demand target layouts before specialization.
    pub(in super::super) fn layout_origins<'a>(
        &'a self,
        typed: &TypedTrees,
    ) -> Result<Cow<'a, [RootBinding]>, Vec<Diagnostic>> {
        match self {
            Self::Direct(bindings) => Ok(Cow::Borrowed(bindings)),
            Self::Applied { test, application } => {
                let handle = application.in_source(typed).ok_or_else(|| {
                    vec![
                        Diagnostic::error(
                            "test adapter application does not belong to this Product's typed source",
                        )
                        .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                    ]
                })?;
                let adapter = typed
                    .expression_table
                    .static_machine_application(handle)
                    .registration_operation;
                Ok(Cow::Owned(vec![
                    test.clone(),
                    binding_for(typed, &test.slot, adapter),
                ]))
            }
            Self::Cohort { slots, .. } => {
                let mut origins = Vec::with_capacity(slots.len() + 2);
                let mut adapters = Vec::new();
                for slot in slots {
                    match slot {
                        CohortTestBinding::Direct(binding) => origins.push(binding.clone()),
                        CohortTestBinding::Applied { test, application } => {
                            let handle = application.in_source(typed).ok_or_else(|| {
                                vec![
                                    Diagnostic::error(
                                        "test adapter application does not belong to this Product's typed source",
                                    )
                                    .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                                ]
                            })?;
                            let adapter = typed
                                .expression_table
                                .static_machine_application(handle)
                                .registration_operation;
                            if !adapters.contains(&adapter) {
                                adapters.push(adapter);
                                origins.push(binding_for(typed, &test.slot, adapter));
                            }
                            origins.push(test.clone());
                        }
                    }
                }
                Ok(Cow::Owned(origins))
            }
        }
    }

    pub(in super::super) fn applications(&self) -> &[EntryApplication] {
        match self {
            Self::Direct(_) => &[],
            Self::Applied { application, .. } => std::slice::from_ref(application),
            Self::Cohort { applications, .. } => applications,
        }
    }

    pub(in super::super) fn specialized(
        &self,
        prepared: &PreparedTypedTrees,
    ) -> Result<
        Option<(
            RootBinding,
            Vec<(RootBinding, EntryApplication, symbols::SymbolHandle)>,
            Vec<symbols::SymbolHandle>,
        )>,
        Vec<Diagnostic>,
    > {
        match self {
            Self::Direct(_) => Ok(None),
            Self::Applied { test, application } => {
                let entry = prepared
                    .entry_for_application(*application)
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error(
                                "source preparation lost the selected test adapter specialization",
                            )
                            .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                        ]
                    })?;
                let binding = binding_for(prepared.trees(), &test.slot, entry);
                Ok(Some((
                    binding,
                    vec![(test.clone(), *application, entry)],
                    vec![entry],
                )))
            }
            Self::Cohort { slots, .. } => {
                let mut primary = None;
                let mut cohort_entries = Vec::with_capacity(slots.len());
                let mut applied_checks = Vec::new();
                for slot in slots {
                    match slot {
                        CohortTestBinding::Direct(binding) => {
                            if primary.is_none() {
                                primary = Some(binding.clone());
                            }
                            cohort_entries.push(binding.implementation_symbol);
                        }
                        CohortTestBinding::Applied { test, application } => {
                            let entry = prepared
                                .entry_for_application(*application)
                                .ok_or_else(|| {
                                    vec![
                                        Diagnostic::error(
                                            "source preparation lost the selected test adapter specialization",
                                        )
                                        .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                                    ]
                                })?;
                            if primary.is_none() {
                                primary = Some(binding_for(prepared.trees(), &test.slot, entry));
                            }
                            applied_checks.push((test.clone(), *application, entry));
                            cohort_entries.push(entry);
                        }
                    }
                }
                Ok(primary.map(|first| (first, applied_checks, cohort_entries)))
            }
        }
    }
}

#[cfg(feature = "legacy-typed-trees")]
fn binding_for(
    typed: &TypedTrees,
    slot: &str,
    implementation: symbols::SymbolHandle,
) -> RootBinding {
    RootBinding {
        slot: slot.to_owned(),
        implementation: typed.symbols.display_path(implementation, "::"),
        implementation_symbol: implementation,
        source_span: typed.symbols.symbol_source_span(implementation),
    }
}

/// Attribute a normal return to the selected satisfier only when the checked
/// entry invokes that exact machine on every path that can return normally.
#[cfg(feature = "legacy-typed-trees")]
pub(in super::super) fn check_test_invocation(
    publication: &crate::driver::judge_lowered_source::SourcePublication,
    test: &RootBinding,
    application: EntryApplication,
    target: &str,
) -> Result<(), Vec<Diagnostic>> {
    let accepted = publication.accepted()?;
    let module = accepted.module();
    let entry = module
        .program_entry_contract(target)
        .map_err(|why| {
            vec![Diagnostic::error(why).with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid)]
        })?
        .entry;
    check_test_invocation_at_entry(publication, test, application, entry)
}

#[cfg(feature = "legacy-typed-trees")]
pub(in super::super) fn check_test_invocation_symbol(
    publication: &crate::driver::judge_lowered_source::SourcePublication,
    test: &RootBinding,
    application: EntryApplication,
    entry_symbol: symbols::SymbolHandle,
) -> Result<(), Vec<Diagnostic>> {
    let accepted = publication.accepted()?;
    let entry = accepted.machine_of(entry_symbol).ok_or_else(|| {
        vec![
            Diagnostic::error("accepted test adapter entry lost its Terminal machine")
                .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
        ]
    })?;
    check_test_invocation_at_entry(publication, test, application, entry)
}

#[cfg(feature = "legacy-typed-trees")]
fn check_test_invocation_at_entry(
    publication: &crate::driver::judge_lowered_source::SourcePublication,
    test: &RootBinding,
    application: EntryApplication,
    entry: semantic_vocabulary::MachineId,
) -> Result<(), Vec<Diagnostic>> {
    use terminal_semantics::control_graph::{InvocationOnReturn, invocation_on_return};
    let accepted = publication.accepted()?;
    let typed = accepted.source();
    let handle = application.in_source(typed).ok_or_else(|| {
        vec![
            Diagnostic::error("accepted test adapter application lost its source")
                .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
        ]
    })?;
    let adapter = typed
        .expression_table
        .static_machine_application(handle)
        .registration_operation;
    let refuse = |why| {
        let mut error = Diagnostic::error(format!(
            "test adapter `{}` {why} selected test `{}`",
            typed.symbols.display_path(adapter, "::"),
            test.implementation,
        ))
        .with_refusal_kind(DriverRefusalKind::TestAdapterInvocationUnproved);
        if let Some(span) = typed.symbols.symbol_source_span(adapter) {
            error = error.with_source_span(span);
        }
        vec![error]
    };
    let selected = accepted
        .machine_of(test.implementation_symbol)
        .ok_or_else(|| refuse("does not invoke"))?;
    let module = accepted.module();
    match invocation_on_return(module, entry, selected).map_err(|why| {
        vec![
            Diagnostic::error(format!(
                "internal compiler error: cannot verify test adapter control flow: {why:?}"
            ))
            .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
        ]
    })? {
        InvocationOnReturn::Required => Ok(()),
        InvocationOnReturn::Bypassed => Err(refuse("can return without invoking")),
        InvocationOnReturn::Unreached => Err(refuse("does not invoke")),
    }
}

#[cfg(all(test, feature = "legacy-typed-trees"))]
mod tests {
    use super::{CohortTestBinding, ProductRoots};
    use crate::RootBinding;
    use symbols::SymbolHandle;

    fn root_binding(slot: &str, symbol: SymbolHandle) -> RootBinding {
        RootBinding {
            slot: slot.to_owned(),
            implementation: format!("pkg::{slot}"),
            implementation_symbol: symbol,
            source_span: None,
        }
    }

    #[test]
    fn product_roots_direct_returns_primary_for_direct_and_direct_first_cohort() {
        let primary = root_binding("main", SymbolHandle::from_parts(1, 1));
        let secondary = root_binding("helper", SymbolHandle::from_parts(2, 1));

        let direct = ProductRoots::Direct(vec![primary.clone(), secondary.clone()]);
        assert_eq!(direct.direct().len(), 2);
        assert!(direct.applications().is_empty());

        let cohort = ProductRoots::Cohort {
            slots: vec![
                CohortTestBinding::Direct(primary.clone()),
                CohortTestBinding::Direct(secondary),
            ],
            applications: Vec::new(),
        };
        assert_eq!(cohort.direct().len(), 1);
        assert_eq!(
            cohort.direct()[0].implementation_symbol,
            primary.implementation_symbol
        );
        assert!(cohort.applications().is_empty());
    }

    #[test]
    fn side_table_product_roots_resolves_specializations_and_refuses_missing_spec() {
        use super::{SideTableCohortTestBinding, SideTableProductRoots, SideTableRootBinding};
        use diagnostics::DriverRefusalKind;
        use prepared_source::side_table::{PreparedSideTable, SpecId};
        use symbol_resolved_trees::side_table::SymbolId;

        let primary_sym = SymbolId::new(10).expect("non-zero symbol id");
        let adapter_sym = SymbolId::new(20).expect("non-zero symbol id");
        let test_binding = SideTableRootBinding {
            slot: "linux_x86_64::ProgramEntry".to_owned(),
            implementation: "pkg::test_main".to_owned(),
            implementation_symbol: primary_sym,
            source_span: None,
        };

        let mut prepared = PreparedSideTable::default();
        let spec_id = prepared
            .register_monomorphic_specialization(adapter_sym.raw(), 0, false, 0, 0)
            .expect("register monomorphic specialization");

        let direct = SideTableProductRoots::Direct(vec![test_binding.clone()]);
        assert_eq!(direct.direct().len(), 1);
        assert!(direct.specializations().is_empty());
        assert!(
            direct
                .specialized_from_side_table(&prepared)
                .expect("direct roots return None")
                .is_none()
        );

        let applied = SideTableProductRoots::Applied {
            test: test_binding.clone(),
            spec_id,
        };
        assert!(applied.direct().is_empty());
        assert_eq!(applied.specializations(), &[spec_id]);
        let (primary, checks, entries) = applied
            .specialized_from_side_table(&prepared)
            .expect("applied specialization resolves")
            .expect("applied roots yield specialization");
        assert_eq!(primary.implementation_symbol, adapter_sym);
        assert_eq!(checks.len(), 1);
        assert_eq!(entries, vec![adapter_sym]);

        let cohort = SideTableProductRoots::Cohort {
            slots: vec![
                SideTableCohortTestBinding::Direct(test_binding.clone()),
                SideTableCohortTestBinding::Applied {
                    test: test_binding.clone(),
                    spec_id,
                },
            ],
            specializations: vec![spec_id],
        };
        let (cohort_primary, cohort_checks, cohort_entries) = cohort
            .specialized_from_side_table(&prepared)
            .expect("cohort resolves")
            .expect("cohort yields primary");
        assert_eq!(cohort_primary.implementation_symbol, primary_sym);
        assert_eq!(cohort_checks.len(), 1);
        assert_eq!(cohort_entries, vec![primary_sym, adapter_sym]);

        let missing_spec = SideTableProductRoots::Applied {
            test: test_binding,
            spec_id: SpecId::new(999).expect("non-zero spec id"),
        };
        let error = missing_spec
            .specialized_from_side_table(&prepared)
            .unwrap_err();
        assert_eq!(
            error[0].refusal_kind,
            Some(DriverRefusalKind::RegisteredTestInvalid.into())
        );
    }

    #[test]
    fn side_table_product_roots_layout_origins_resolves_and_fails_closed() {
        use super::{SideTableProductRoots, SideTableRootBinding};
        use prepared_source::side_table::{PreparedSideTable, SpecId};
        use symbol_resolved_trees::side_table::SymbolId;

        let mut prepared = PreparedSideTable::default();
        let adapter_spec = prepared
            .register_monomorphic_specialization(42, 0, false, 0, 0)
            .expect("register monomorphic specialization");
        let test_binding = SideTableRootBinding {
            slot: "linux_x86_64::ProgramEntry".to_owned(),
            implementation: "run_test".to_owned(),
            implementation_symbol: SymbolId::new(7).unwrap(),
            source_span: None,
        };
        let roots = SideTableProductRoots::Applied {
            test: test_binding.clone(),
            spec_id: adapter_spec,
        };
        let origins = roots
            .layout_origins_from_side_tables(&prepared)
            .expect("valid adapter spec resolves layout origins");
        assert_eq!(origins.len(), 2);
        assert_eq!(origins[0].implementation_symbol, SymbolId::new(7).unwrap());
        assert_eq!(origins[1].implementation_symbol, SymbolId::new(42).unwrap());

        let missing = SideTableProductRoots::Applied {
            test: test_binding,
            spec_id: SpecId::from_zero_based(99),
        };
        let err = missing
            .layout_origins_from_side_tables(&prepared)
            .expect_err("missing SpecId must fail closed");
        assert!(
            err.iter().any(|d| d
                .message
                .contains("missing from this Product's PreparedSideTable")),
            "{err:?}"
        );
    }
}
