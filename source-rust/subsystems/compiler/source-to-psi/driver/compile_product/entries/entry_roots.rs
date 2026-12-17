//! The declarations a Product nominates and the entry they become after preparation.
use diagnostics::{Diagnostic, DriverRefusalKind};
use prepared_source::side_table::{PreparedSideTable, SpecId};
use symbol_resolved_trees::side_table::SymbolId;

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
