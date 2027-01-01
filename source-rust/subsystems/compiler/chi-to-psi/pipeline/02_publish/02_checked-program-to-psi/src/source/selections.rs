// Holds custody-gated `TerminalSourceSelections` and enforces invocation-local source consent for captured Build executions in the `source` module.

use psi_authorization::selection_questions::{
    InvocationSelectionConsent, SelectionAuthorities, admit_selection_questions_with_consent,
};
use semantic_vocabulary::source_selections::SelectionQuestions;
use semantic_vocabulary::{
    CallableInvocationSite, MachineId, SelectionQuestionId, TargetMachineCallable,
};
use std::sync::Arc;
use terminal_codec::{TerminalExecutionIdentity, TerminalExecutionView};

#[derive(Debug, PartialEq, Eq)]
pub struct TerminalSourceSelections {
    identity: TerminalExecutionIdentity, // Must match `artifact.custody_identity()` before exposing `questions` or consent.
    questions: Arc<SelectionQuestions>,
    invocation_consent: Vec<SelectionQuestionId>, // Sorted in ascending order for `binary_search` lookups.
    captured_entry: Option<TargetMachineCallable>,
}

impl TerminalSourceSelections {
    pub(crate) fn new(
        artifact: TerminalExecutionView<'_>,
        questions: SelectionQuestions,
        invocation_consent: Vec<SelectionQuestionId>,
        captured_entry: Option<TargetMachineCallable>,
    ) -> Self {
        Self {
            identity: artifact.custody_identity(),
            questions: Arc::new(questions),
            invocation_consent,
            captured_entry,
        }
    }

    pub fn questions_for(
        &self,
        artifact: TerminalExecutionView<'_>,
    ) -> Option<&SelectionQuestions> {
        (self.identity == artifact.custody_identity()).then_some(self.questions.as_ref())
    }

    /// Discharge the captured-source choices made reachable by the installed
    /// Build providers. A direct call needs its own source occurrence. A machine
    /// value needs an actual descriptor constructed by that caller for that body.
    pub fn admit_captured_execution(
        &self,
        artifact: TerminalExecutionView<'_>,
        entry: Option<TargetMachineCallable>,
        calls: &[(
            MachineId,
            Option<CallableInvocationSite>,
            TargetMachineCallable,
        )],
    ) -> Result<(), String> {
        use semantic_vocabulary::source_selections::{
            SelectionCallTarget, SelectionJoin, SelectionReference,
        };
        let packet = self
            .questions_for(artifact)
            .ok_or("captured Build selections belong to another invocation")?;
        if entry.is_some() && (entry != self.captured_entry || entry != artifact.module().entry) {
            return Err("Build entry has no consent from this source capture".into());
        }
        if calls.is_empty() {
            return Ok(());
        }
        // Single-call fast path avoids allocating and sorting `admitted` when
        // checking one captured Build call.
        let single_target = (calls.len() == 1).then_some(calls[0]);
        let mut found_single = false;
        let mut admitted = Vec::new();
        for join in &packet.joins {
            let (question, caller, site, target) = match join {
                SelectionJoin::Invocation {
                    question,
                    machine,
                    site,
                    target: SelectionCallTarget::Declared(target),
                    ..
                } => (*question, *machine, Some(*site), *target),
                SelectionJoin::Descriptor {
                    question,
                    machine,
                    descriptor,
                    ..
                } => {
                    let value = artifact
                        .module()
                        .execution
                        .callables
                        .descriptor(*descriptor)
                        .ok_or("captured Build descriptor has no emitted declaration")?;
                    (
                        *question,
                        *machine,
                        None,
                        TargetMachineCallable::Machine(value.machine),
                    )
                }
                SelectionJoin::Machine { .. }
                | SelectionJoin::Boundary { .. }
                | SelectionJoin::Invocation { .. }
                | SelectionJoin::FoldedCall { .. }
                | SelectionJoin::Structure { .. } => continue,
            };
            let row = packet
                .questions
                .get(question)
                .ok_or("captured Build call lost its source question")?;
            if matches!(row.selected, SelectionReference::Declaration(_))
                && !self.invocation_consent.is_empty()
                && self.invocation_consent.binary_search(&question).is_ok()
            {
                let entry = (caller, site, target);
                if let Some(wanted) = single_target {
                    if entry == wanted {
                        found_single = true;
                    }
                } else {
                    admitted.push(entry);
                }
            }
        }
        if let Some(wanted) = single_target {
            if !found_single {
                return Err(format!(
                    "captured Build call has no source consent for its exact occurrence and selected declaration: {wanted:?}"
                ));
            }
            return Ok(());
        }
        if admitted.is_empty() {
            let missing = &calls[0];
            return Err(format!(
                "captured Build call has no source consent for its exact occurrence and selected declaration: {missing:?}"
            ));
        }
        if admitted.len() > 1 && !admitted.is_sorted() {
            admitted.sort_unstable();
        }
        if let Some(missing) = calls
            .iter()
            .find(|call| admitted.binary_search(call).is_err())
        {
            return Err(format!(
                "captured Build call has no source consent for its exact occurrence and selected declaration: {missing:?}"
            ));
        }
        Ok(())
    }

    pub fn admit(
        &self,
        artifact: TerminalExecutionView<'_>,
        authorities: &SelectionAuthorities<'_>,
    ) -> Result<(), String> {
        let questions = self
            .questions_for(artifact)
            .ok_or("source selections belong to a different program or invocation")?;
        admit_selection_questions_with_consent(artifact, questions, authorities, Some(self))
    }
}

impl InvocationSelectionConsent for TerminalSourceSelections {
    fn allows_question(
        &self,
        artifact: TerminalExecutionView<'_>,
        question: SelectionQuestionId,
    ) -> bool {
        self.identity == artifact.custody_identity()
            && !self.invocation_consent.is_empty()
            && self.invocation_consent.binary_search(&question).is_ok()
    }

    fn allows_supplied_library(
        &self,
        artifact: TerminalExecutionView<'_>,
        packet: &SelectionQuestions,
        question: SelectionQuestionId,
    ) -> bool {
        // `std::ptr::eq` pins `packet` to the exact `Arc<SelectionQuestions>`
        // owned by this struct so a caller cannot pass a different packet whose
        // `SelectionQuestionId` indices happen to match `invocation_consent`.
        // An owned target enters this list only after the source producer checked
        // the actual requester and selected declaration against a supplied library.
        std::ptr::eq(self.questions.as_ref(), packet)
            && self.allows_question(artifact, question)
            && self.questions.questions.get(question).is_some_and(|row| {
                let semantic_vocabulary::source_selections::SelectionReference::Declaration(target) = &row.selected else { return false; };
                self.questions.declarations.get(*target).is_some_and(|target| matches!(target.custody, semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(_)))
            })
    }
}
