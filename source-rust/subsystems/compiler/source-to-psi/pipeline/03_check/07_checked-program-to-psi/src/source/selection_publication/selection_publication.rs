//! Normalize the exact selections of every accepted source form. The output
//! is a question packet; only receiving execution admission grants permission.
//!
//! - [`questions`] captures Build sites, accepted forms, physical joins and consent.
//! - [`declarations`] assigns canonical declaration identities and callable scopes.
//! - [`package_callables`] collects opened-package callable contracts.

mod declarations;
mod package_callables;
mod questions;
#[cfg(test)]
mod tests;

use diagnostics::Diagnostic;
use semantic_vocabulary::source_selections::{SelectionForm, SelectionQuestions};
use semantic_vocabulary::{
    MachineId, SelectionDeclarationId, SelectionQuestionId, StructuralTypeId, TargetMachineCallable,
};
use symbols::SymbolHandle;
use terminal_psi::TerminalModule;

use crate::AcceptedTerminalSource;
use crate::source_state::FrozenTypedTrees;
use questions::Questions;

#[derive(Clone, Copy)]
pub(crate) struct SelectionSourceView<'a> {
    source: &'a FrozenTypedTrees,
    elaboration: &'a terminal_check_tables::program::Elaboration,
    correspondence: &'a lowered_source_publication::SourceCorrespondence,
}

impl<'a> SelectionSourceView<'a> {
    pub(crate) fn new(
        source: &'a FrozenTypedTrees,
        elaboration: &'a terminal_check_tables::program::Elaboration,
        correspondence: &'a lowered_source_publication::SourceCorrespondence,
    ) -> Self {
        Self {
            source,
            elaboration,
            correspondence,
        }
    }

    pub(crate) fn from_lowered(
        lowered: &'a lowered_source_publication::LoweredSourcePublication,
    ) -> Option<Self> {
        let terminal_check_tables::TerminalCompilation::Prepared(prepared) = lowered.program()
        else {
            return None;
        };
        let elaboration = prepared.closure.as_ref().ok()?;
        lowered.source().correspondence.forms.first()?.as_ref()?;
        Some(Self {
            source: lowered.source().owner.trees(),
            elaboration,
            correspondence: &lowered.source().correspondence,
        })
    }

    pub(crate) fn source(&self) -> &'a FrozenTypedTrees {
        self.source
    }

    pub(crate) fn elaboration(&self) -> &'a terminal_check_tables::program::Elaboration {
        self.elaboration
    }

    pub(crate) fn correspondence(
        &self,
    ) -> &'a lowered_source_publication::SourceFormCorrespondence {
        self.correspondence.forms[0]
            .as_ref()
            .expect("selection view requires the root source form correspondence")
    }

    pub(crate) fn selection_forms(
        &self,
    ) -> impl ExactSizeIterator<
        Item = Option<&'a lowered_source_publication::selection_questions::RawSelectionQuestions>,
    > + 'a {
        self.correspondence.forms.iter().map(|form| {
            form.as_ref()
                .and_then(|form| form.selection_questions.as_ref())
        })
    }

    pub(crate) fn dependency_calls(
        &self,
    ) -> semantic_vocabulary::dependency_reach::DependencyCallOrigins {
        crate::production::accepted::dependency_calls_for(self.source, &self.correspondence().calls)
    }
}

// The source arena bounds the slot table. Each occupied row retains the full
// handle so a reused arena slot cannot name an earlier declaration generation.
struct SymbolRows<Value> {
    positions: Vec<u32>,
    rows: Vec<(SymbolHandle, Value)>,
}

impl<Value> SymbolRows<Value> {
    fn new(symbols: usize) -> Self {
        Self {
            positions: vec![0; symbols + 1],
            rows: Vec::new(),
        }
    }

    fn get(&self, symbol: &SymbolHandle) -> Option<&Value> {
        let position = *self.positions.get(symbol.arena_index() as usize)? as usize;
        let (retained, value) = self.rows.get(position.checked_sub(1)?)?;
        (retained == symbol).then_some(value)
    }

    fn insert(&mut self, symbol: SymbolHandle, value: Value) -> Result<(), Diagnostic> {
        let position = self
            .positions
            .get_mut(symbol.arena_index() as usize)
            .filter(|_| symbol.is_valid())
            .ok_or_else(|| refused("source declaration is outside its symbol arena"))?;
        if *position == 0 {
            self.rows.push((symbol, value));
            *position = u32::try_from(self.rows.len())
                .map_err(|_| refused("source declaration table exceeded u32 index range"))?;
        } else {
            let (retained, row) = &mut self.rows[*position as usize - 1];
            if *retained != symbol {
                return Err(refused("source declaration changed its symbol generation"));
            }
            *row = value;
        }
        Ok(())
    }

    fn get_or_insert_with(
        &mut self,
        symbol: SymbolHandle,
        make: impl FnOnce() -> Value,
    ) -> Result<&mut Value, Diagnostic> {
        let slot_position = self
            .positions
            .get_mut(symbol.arena_index() as usize)
            .filter(|_| symbol.is_valid())
            .ok_or_else(|| refused("source declaration is outside its symbol arena"))?;
        if *slot_position == 0 {
            self.rows.push((symbol, make()));
            let new_position = self.rows.len();
            *slot_position = u32::try_from(new_position)
                .map_err(|_| refused("source declaration table exceeded u32 index range"))?;
            return Ok(&mut self.rows[new_position - 1].1);
        }
        let (retained, row) = &mut self.rows[*slot_position as usize - 1];
        if *retained != symbol {
            return Err(refused("source declaration changed its symbol generation"));
        }
        Ok(row)
    }
}

fn refused(detail: impl std::fmt::Display) -> Diagnostic {
    refused_with(
        diagnostics::PublicationRefusalKind::DeclarationSelectionAdmissionFailed,
        detail,
    )
}

fn refused_with(
    kind: diagnostics::PublicationRefusalKind,
    detail: impl std::fmt::Display,
) -> Diagnostic {
    Diagnostic::error(format!("source declaration-selection admission: {detail}"))
        .with_refusal_kind(kind)
}

fn selection_context(mut diagnostic: Diagnostic, context: impl std::fmt::Display) -> Diagnostic {
    diagnostic.message = format!("{}; {context}", diagnostic.message);
    diagnostic
}

pub(crate) fn prepare(
    source: &AcceptedTerminalSource,
    module: &TerminalModule,
    consent: Option<&dyn crate::source_inputs::InvocationSourceConsent>,
) -> Result<PreparedSelections, Diagnostic> {
    prepare_view(source.selection_view(), module, consent)
}

pub(crate) fn prepare_view(
    source: SelectionSourceView<'_>,
    module: &TerminalModule,
    consent: Option<&dyn crate::source_inputs::InvocationSourceConsent>,
) -> Result<PreparedSelections, Diagnostic> {
    let mut prepared = Questions::new(source, module)?;
    prepared.retain_build_sites()?;
    for (ordinal, form) in source.selection_forms().enumerate() {
        let raw = form.as_ref().ok_or_else(|| {
            refused("an accepted source form has no declaration-selection correspondence")
        })?;
        let form = if ordinal == 0 {
            SelectionForm::Published
        } else {
            SelectionForm::Semantic {
                ordinal: u32::try_from(ordinal)
                    .map_err(|_| refused("accepted form ordinal exceeds its namespace"))?,
            }
        };
        prepared
            .retain_form(form, raw)
            .map_err(|error| selection_context(error, format_args!("accepted form {form:?}")))?;
    }
    prepared
        .retain_physical_joins()
        .map_err(|error| selection_context(error, "joining emitted declarations to source"))?;
    let invocation_consent = prepared.invocation_consent(consent)?;
    let captured_entry = module.entry.filter(|&entry| {
        let TargetMachineCallable::Machine(id) = entry else {
            return false;
        };
        let Some(consent) = consent else { return false };
        let symbols = &source.source().symbols;
        let Some(span) = source
            .elaboration()
            .machines
            .get(id)
            .and_then(|symbol| symbols.symbol_provenance_source_span(*symbol))
        else {
            return false;
        };
        symbols.source_map().is_some_and(|map| {
            consent.allows_selection(&map, span, span, source_provenance::DependencyScope::Build)
        })
    });
    prepared.output.dependency_calls = source.dependency_calls();
    Ok(PreparedSelections {
        captured_entry,
        questions: prepared.output,
        invocation_consent,
    })
}

pub(crate) struct PreparedSelections {
    pub(crate) captured_entry: Option<TargetMachineCallable>,
    pub(crate) questions: SelectionQuestions,
    pub(crate) invocation_consent: Vec<SelectionQuestionId>,
}

struct CleanupSelectionBinding {
    carrier: StructuralTypeId,
    author: SelectionDeclarationId,
    question: SelectionQuestionId,
    target: MachineId,
}
