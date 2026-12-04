//! The providers that a source judgment's deployments select, as a clause
//! reads them. A selected provider's literal body is still target-dependent:
//! its dependence comes from Build selection (evaluation.md, "Target-dependent
//! applications"). A clause that names a boundary requirement therefore reads
//! the selected realization's body only when every deployment the judgment
//! covers selects that same closed realization. Any other clause keeps the
//! requirement's interface contract.

use lowered_source_publication::provider_selections::{
    ProviderSchemaInput, ProviderSelections, ProviderUse,
};
use semantic_vocabulary::MachineId;
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

use crate::read::Program;

/// One deployment's selection of one provider, as source policy chose it.
#[derive(Debug, Clone)]
struct ClauseSelection {
    target: String,
    /// The requirement a standalone selection supplies; `None` for a
    /// boundary trait selection, which supplies each of its trait's rows.
    slot: Option<SymbolHandle>,
    provider: SymbolHandle,
    /// A provider chosen through a static application, whose rows are not
    /// the declaration's own closed rows.
    applied: bool,
}

#[derive(Debug, Default)]
pub(crate) struct ClauseSelections {
    targets: Vec<String>,
    rows: Vec<ClauseSelection>,
}

impl ClauseSelections {
    pub(crate) fn new(selected: Option<ProviderSelections<'_>>) -> Self {
        let Some(selected) = selected else {
            return Self::default();
        };
        let rows = selected
            .choices
            .iter()
            .filter_map(|choice| {
                let ProviderUse::Selection { target, .. } = &choice.use_as else {
                    return None;
                };
                let slot = match &choice.schema {
                    ProviderSchemaInput::BoundaryTrait(_) => None,
                    ProviderSchemaInput::BoundaryOperator(slot)
                    | ProviderSchemaInput::BoundaryRequirement(slot) => Some(*slot),
                };
                Some(ClauseSelection {
                    target: target.clone(),
                    slot,
                    provider: choice.provider,
                    applied: choice.provider_application.is_some(),
                })
            })
            .collect();
        Self {
            targets: selected.targets.to_vec(),
            rows,
        }
    }
}

impl Program<'_> {
    /// The closed realization of the boundary requirement that `call` names,
    /// when every deployment of this judgment selects that same one and it
    /// vouches for the requirement with no reach, crash route or premise.
    pub(in crate::read) fn selected_clause_realization(
        &self,
        id: MachineId,
        call: &crate::source_state::expression::TableCallExpression,
    ) -> Checked<Option<SymbolHandle>> {
        let typed = self.typed;
        if self.mathematical
            || call.static_requirement_dispatch.is_some()
            || self.clause_selections.targets.is_empty()
            || !typed.symbols.symbols().nodes().is_valid(call.target_symbol)
        {
            return Ok(None);
        }
        let requirement = typed
            .closed_requirement_application(call.target_symbol)
            .map_or(call.target_symbol, |row| row.template);
        let declaring = typed.symbols.get(requirement).parent;
        if typed.trait_definition_by_symbol(declaring).is_none() {
            return Ok(None);
        }
        // `Endpoint::upper()` names the requirement through its own trait;
        // a receiver that names an implementation is that record's member.
        if call.receiver.is_valid()
            && typed
                .expression_table
                .name_path_node(call.receiver)
                .is_none_or(|name| name.symbol != declaring)
        {
            return Ok(None);
        }
        let mut chosen = None;
        for target in &self.clause_selections.targets {
            let mut realizations = Vec::new();
            for row in &self.clause_selections.rows {
                if row.target != *target {
                    continue;
                }
                if row.slot == Some(requirement) {
                    // A standalone requirement selection is not read here.
                    return Ok(None);
                }
                if row.slot.is_some() || !typed.symbols.symbols().nodes().is_valid(row.provider) {
                    continue;
                }
                let provider = typed.implementation_value_head(row.provider);
                let Some(conformance) = typed.conformance_by_symbol(provider) else {
                    continue;
                };
                let supplied = conformance
                    .rows
                    .iter()
                    .filter(|candidate| {
                        candidate.requirement == requirement && candidate.source.owns_realization()
                    })
                    .collect::<Vec<_>>();
                if supplied.is_empty() {
                    continue;
                }
                if row.applied
                    || supplied.len() != 1
                    || !conformance.type_parameters.is_empty()
                    || !conformance.lifetime_parameters.is_empty()
                    || supplied[0].source
                        == crate::source_state::trait_definition::ConformanceRowSource::Synthesized
                {
                    return Ok(None);
                }
                realizations.push(supplied[0].realization_machine);
            }
            let [realization] = realizations[..] else {
                return Ok(None);
            };
            if chosen.is_some_and(|chosen| chosen != realization) {
                return Ok(None);
            }
            chosen = Some(realization);
        }
        let Some(realization) = chosen else {
            return Ok(None);
        };
        if !typed
            .machine_by_symbol(realization)
            .is_some_and(|machine| machine.body_is_present)
        {
            return Ok(None);
        }
        Ok(self
            .requirement_vouches(id, requirement)?
            .then_some(realization))
    }
}
