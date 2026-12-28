// Named compiler coverage forms and exceeded resource provisions for `Incomplete` diagnostics.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExceededProvision {
    pub resource: &'static str, // Canonical resource name matching `CoverageForm::resource()`.
    pub limit: u64, // Budget selected for this use (may differ from `CoverageForm::limit()`).
    pub requested: u64, // Measured demand; saturates at `u64::MAX` on overflow.
    pub coordinate: u64, // First byte of a refused source row, or obligation ID for proof provisions.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, record_storage::Record)]
pub enum CoverageForm {
    MachineHeader,
    EntrySignature,
    StateSignature,
    StatementForm,
    CallForm,
    ExpressionForm,
    TransitionForm,
    /// A required proof goal whose form the prover has no rule for (code 36,
    /// `wiki/spec/build/compiler_request.md`, "Unproved goal form
    /// publication"). Its coordinate is the obligation's identity.
    ProofGoalForm,
    /// A required proof goal whose search ran out of its step budget
    /// (code 37). Its coordinate is the obligation's identity.
    ProofGoalSteps,
    /// Summands needed by a record-index expansion, under the root Build's grant.
    ProofIndexExpansionTerms,
}

impl CoverageForm {
    pub fn from_resource(resource: &str) -> Option<Self> {
        match resource {
            "coverage_machine_headers" => Some(Self::MachineHeader),
            "coverage_entry_signatures" => Some(Self::EntrySignature),
            "coverage_state_signatures" => Some(Self::StateSignature),
            "coverage_statement_forms" => Some(Self::StatementForm),
            "coverage_call_forms" => Some(Self::CallForm),
            "coverage_expression_forms" => Some(Self::ExpressionForm),
            "coverage_transition_forms" => Some(Self::TransitionForm),
            "coverage_proof_goal_forms" => Some(Self::ProofGoalForm),
            "proof_search_goal_steps" => Some(Self::ProofGoalSteps),
            "proof_index_expansion_terms" => Some(Self::ProofIndexExpansionTerms),
            _ => None,
        }
    }

    pub const fn resource(self) -> &'static str {
        match self {
            Self::MachineHeader => "coverage_machine_headers",
            Self::EntrySignature => "coverage_entry_signatures",
            Self::StateSignature => "coverage_state_signatures",
            Self::StatementForm => "coverage_statement_forms",
            Self::CallForm => "coverage_call_forms",
            Self::ExpressionForm => "coverage_expression_forms",
            Self::TransitionForm => "coverage_transition_forms",
            Self::ProofGoalForm => "coverage_proof_goal_forms",
            Self::ProofGoalSteps => "proof_search_goal_steps",
            Self::ProofIndexExpansionTerms => "proof_index_expansion_terms",
        }
    }

    /// The specified scalar-resource code of the form's provision.
    pub const fn code(self) -> u16 {
        match self {
            Self::MachineHeader => 17,
            Self::EntrySignature => 18,
            Self::StateSignature => 19,
            Self::StatementForm => 20,
            Self::CallForm => 21,
            Self::ExpressionForm => 22,
            Self::TransitionForm => 23,
            Self::ProofGoalForm => 36,
            Self::ProofGoalSteps => 37,
            Self::ProofIndexExpansionTerms => 38,
        }
    }

    /// The default allowance. The root Build can change its summand grant.
    pub const fn limit(self) -> u64 {
        match self {
            Self::ProofGoalSteps => 100_000,
            Self::ProofIndexExpansionTerms => 64,
            Self::MachineHeader
            | Self::EntrySignature
            | Self::StateSignature
            | Self::StatementForm
            | Self::CallForm
            | Self::ExpressionForm
            | Self::TransitionForm
            | Self::ProofGoalForm => 0,
        }
    }

    /// The provision exceeded at its specified limit. `coordinate` is the
    /// first byte of a refused source row, or for a proof provision the
    /// identity of the obligation left unproved.
    pub const fn exceeded(self, coordinate: u64) -> ExceededProvision {
        self.exceeded_at(coordinate, self.limit())
    }

    /// The provision exceeded at `limit`, the limit the compiler selected
    /// for this use, which may be below the specified one: the request asked
    /// for one more than it.
    pub const fn exceeded_at(self, coordinate: u64, limit: u64) -> ExceededProvision {
        self.requested_at(coordinate, limit, limit.saturating_add(1))
    }

    /// Preserve the measured demand when one operation needs several more units.
    pub const fn requested_at(
        self,
        coordinate: u64,
        limit: u64,
        requested: u64,
    ) -> ExceededProvision {
        ExceededProvision {
            resource: self.resource(),
            limit,
            requested,
            coordinate,
        }
    }
}

impl record_storage::Record for ExceededProvision {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            output.sequence(self.resource.len())?;
            output.extend(self.resource.as_bytes())?;
            self.limit.write(output)?;
            self.requested.write(output)?;
            self.coordinate.write(output)
        })
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let resource_length = input.sequence::<u8>()?;
            let resource = std::str::from_utf8(input.take(resource_length)?)
                .map_err(|_| input.error("invalid UTF-8"))?;
            let limit = u64::read(input)?;
            let requested = u64::read(input)?;
            let coordinate = u64::read(input)?;
            let form = CoverageForm::from_resource(resource).ok_or_else(|| {
                input.error(format!("unknown retained provision resource `{resource}`"))
            })?;
            // The root Build can raise the summand grant above the default 64 and a single
            // expansion can demand multiple terms at once; all other forms stop one unit past their cap.
            if form == CoverageForm::ProofIndexExpansionTerms {
                // An overflowing demand is retained at u64::MAX.
                if limit == 0 || requested <= limit && requested != u64::MAX {
                    return Err(input.error("retained expansion does not exceed its summand grant"));
                }
            } else if limit > form.limit() || requested != limit.saturating_add(1) {
                return Err(input.error("retained provision has inconsistent limit or demand"));
            }
            Ok(form.requested_at(coordinate, limit, requested))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_goal_step_budget_asks_for_one_more_step_than_its_limit() {
        let full = CoverageForm::ProofGoalSteps.exceeded(9);
        assert_eq!(
            (full.resource, full.limit, full.requested, full.coordinate),
            ("proof_search_goal_steps", 100_000, 100_001, 9)
        );
        let reduced = CoverageForm::ProofGoalSteps.exceeded_at(9, 8_192);
        assert_eq!((reduced.limit, reduced.requested), (8_192, 8_193));
        assert_eq!(CoverageForm::ProofGoalSteps.code(), 37);
    }

    #[test]
    fn expansion_records_retain_the_measured_demand_and_selected_grant() {
        use record_storage::{RecordLimits, decode, encode};

        let form = CoverageForm::ProofIndexExpansionTerms;
        assert_eq!(form.code(), 38);
        for (limit, requested) in [(1, 4), (128, 192), (64, u64::MAX)] {
            let provision = form.requested_at(11, limit, requested);
            let bytes = encode(&provision, RecordLimits::default()).unwrap();
            assert_eq!(
                decode::<ExceededProvision>(&bytes, RecordLimits::default()).unwrap(),
                provision
            );
        }
        for (limit, requested) in [(0, 4), (4, 4), (5, 4)] {
            let bytes = encode(
                &form.requested_at(11, limit, requested),
                RecordLimits::default(),
            )
            .unwrap();
            assert!(decode::<ExceededProvision>(&bytes, RecordLimits::default()).is_err());
        }
    }

    #[test]
    fn a_coverage_form_has_no_capacity() {
        let goal_form = CoverageForm::ProofGoalForm.exceeded(9);
        assert_eq!((goal_form.limit, goal_form.requested), (0, 1));
        assert_eq!(CoverageForm::ProofGoalForm.code(), 36);
        assert_eq!(
            CoverageForm::from_resource("proof_search_goal_steps"),
            Some(CoverageForm::ProofGoalSteps)
        );
    }
}
