//! Keep source completion costs joined to the published invocation and its typed caller.
#![forbid(unsafe_code)]

use std::sync::Arc;

use build_model::values::BuildTimeValue;
use published_source_invocation::{
    CheckedSourceCall, PublishedInvocationProgram, PublishedSourceInvocation, SourceInvocationSite,
};
use typed_trees::source_state;

use build_time_evaluation::scalars::PURE_PSI_WORK_BUDGET;
pub use build_time_evaluation::scalars::{
    CanonicalScalarEvaluationReceipt, PureTerminalEvaluationOutcome,
};

/// Only actual canonical-artifact execution contributes an evaluation receipt.
#[derive(Debug, Clone)]
pub enum PureEvaluationRecord {
    CanonicalScalar(Arc<CanonicalScalarEvaluationReceipt>),
    Invocation(Arc<PureTerminalEvaluationReceipt>),
}

impl PureEvaluationRecord {
    // A transient ordering of actual immutable occurrences, never a semantic
    // cache key. Output order remains the incoming account's own order.
    fn occurrence(&self) -> (u8, usize) {
        match self {
            Self::CanonicalScalar(receipt) => (0, Arc::as_ptr(receipt) as usize),
            Self::Invocation(receipt) => (1, Arc::as_ptr(receipt) as usize),
        }
    }
    fn has_complete_usage(&self) -> bool {
        match self {
            Self::CanonicalScalar(receipt) => receipt.returned(),
            Self::Invocation(receipt) => {
                matches!(
                    receipt.outcome,
                    PureTerminalEvaluationOutcome::Materialized { .. }
                )
            }
        }
    }
    fn validate_charge(&self) -> Result<(), String> {
        match self {
            Self::CanonicalScalar(receipt) => receipt.validate_charge(),
            Self::Invocation(receipt) => receipt.validate_charge(),
        }
    }
}

/// A completed invocation keeps its checked source site and execution charge.
/// Receipt consumers cannot issue the publisher's checked call and program pair.
///
/// ```compile_fail,E0432
/// use source_invocation_issuer::PUBLICATION;
/// ```
#[derive(Debug, Clone)]
pub struct PureTerminalEvaluationReceipt {
    site: CheckedSourceCall,
    requested_by_constant: bool,
    arguments: Arc<[BuildTimeValue]>,
    inputs: Arc<[BuildTimeValue]>,
    admission: build_model::admission::AdmittedCompilerEvaluation,
    execution: Option<build_time_evaluation::invocations::InvocationReceipt>,
    account: build_model::accounting::EvaluationInvocationAccount,
    outcome: PureTerminalEvaluationOutcome,
    usage: terminal_work::WorkUsage,
}

/// The source site and both argument lists used to set up this invocation.
pub struct SourceInvocationInputs<'a> {
    pub site: SourceInvocationSite<'a>,
    pub arguments: &'a Arc<[BuildTimeValue]>,
    pub inputs: &'a Arc<[BuildTimeValue]>,
}

/// The interpreter's result and the evidence of the work it actually performed.
pub struct RecordedSourceInvocation {
    value: Result<build_time_evaluation::invocations::InvocationValue, String>,
    receipt: PureTerminalEvaluationReceipt,
    constant_input: Option<Arc<source_state::TypedTrees>>,
}

impl RecordedSourceInvocation {
    pub fn record(
        call: SourceInvocationInputs<'_>,
        published: PublishedSourceInvocation<'_>,
        admission: build_model::admission::AdmittedCompilerEvaluation,
        meter: &build_model::work::EvaluationWorkMeter,
        run: Result<build_time_evaluation::invocations::InvocationOutcome, String>,
    ) -> Result<Self, String> {
        let (checked, program) = published.into_parts();
        checked.require_site(&call.site)?;
        let account = meter
            .payment()
            .invocation()
            .ok_or("source invocation requires its actual sponsor")?
            .clone();
        let usage = meter.usage().clone();
        let (value, execution) = match run {
            Ok(run) => {
                let (value, receipt) = run.into_parts();
                (value, Some(receipt))
            }
            Err(reason) => (Err(reason), None),
        };
        let outcome = match &value {
            Ok((value, _)) => {
                let snapshot = account
                    .snapshot()
                    .map_err(|error| format!("source invocation usage: {error:?}"))?;
                PureTerminalEvaluationOutcome::Materialized {
                    value: value.clone(),
                    usage: *snapshot.record(),
                }
            }
            Err(reason) => PureTerminalEvaluationOutcome::Failed {
                reason: reason.clone(),
            },
        };
        let constant_source = call
            .site
            .request_source
            .const_declaration_by_symbol(call.site.requester)
            .map(|_| Arc::clone(call.site.request_source));
        let receipt = PureTerminalEvaluationReceipt {
            site: checked,
            requested_by_constant: constant_source.is_some(),
            arguments: Arc::clone(call.arguments),
            inputs: Arc::clone(call.inputs),
            admission,
            execution,
            account,
            outcome,
            usage,
        };
        receipt.require_program(program)?;
        receipt.validate_charge()?;
        Ok(Self {
            value,
            receipt,
            constant_input: constant_source,
        })
    }

    /// Keep the work that ran even when its caller refuses the returned observations.
    pub fn finish<T>(
        mut self,
        accounting: &mut SourceCompletionAccounting,
        complete: impl FnOnce(build_time_evaluation::invocations::InvocationValue) -> Result<T, String>,
    ) -> Result<T, String> {
        let result = self.value.and_then(complete);
        if let Err(reason) = &result {
            self.receipt.outcome = PureTerminalEvaluationOutcome::Failed {
                reason: reason.clone(),
            };
        }
        if let Some(source) = self.constant_input {
            upsert_sorted(
                Arc::make_mut(&mut accounting.constant_inputs),
                Arc::as_ptr(&source) as usize,
                source,
            );
        }
        Arc::make_mut(&mut accounting.receipts)
            .push(PureEvaluationRecord::Invocation(Arc::new(self.receipt)));
        result
    }
}

impl PureTerminalEvaluationReceipt {
    pub const fn machine(&self) -> symbols::SymbolHandle {
        self.site.machine()
    }
    pub const fn requester(&self) -> symbols::SymbolHandle {
        self.site.requester()
    }
    pub const fn caller(&self) -> symbols::SymbolHandle {
        self.site.caller()
    }
    pub const fn machine_template(&self) -> Option<symbols::SymbolHandle> {
        self.site.machine_template()
    }
    pub const fn emitted_site(
        &self,
    ) -> Option<(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::InvocationSite,
    )> {
        self.site.emitted_site()
    }
    pub fn require_site(&self, current: &SourceInvocationInputs<'_>) -> Result<(), String> {
        self.site.require_site(&current.site)?;
        if !Arc::ptr_eq(&self.arguments, current.arguments)
            || !Arc::ptr_eq(&self.inputs, current.inputs)
        {
            return Err("evaluation receipt belongs to another call's inputs".into());
        }
        Ok(())
    }
    pub fn require_program(&self, program: PublishedInvocationProgram<'_>) -> Result<(), String> {
        let code = program.view();
        let entry = semantic_vocabulary::TargetMachineCallable::Machine(self.site.entry());
        self.admission
            .require_invocation(code, self.admission.target(), entry)?;
        if let Some(execution) = &self.execution {
            execution.require_admission(code, &self.admission)?;
        }
        Ok(())
    }
    pub fn arguments(&self) -> &[BuildTimeValue] {
        &self.arguments
    }
    pub fn admission(&self) -> &build_model::admission::AdmittedCompilerEvaluation {
        &self.admission
    }
    pub fn outcome(&self) -> &PureTerminalEvaluationOutcome {
        &self.outcome
    }
    pub fn usage(&self) -> &terminal_work::WorkUsage {
        &self.usage
    }

    pub fn validate_charge(&self) -> Result<(), String> {
        if let Some(execution) = &self.execution {
            execution.require_inputs(&self.arguments, &self.inputs, Some(&self.account))?;
            if execution.usage() != &self.usage {
                return Err(
                    "source invocation receipt changed its actual execution charges".into(),
                );
            }
        } else if matches!(
            self.outcome,
            PureTerminalEvaluationOutcome::Materialized { .. }
        ) {
            return Err("source invocation result has no actual artifact execution receipt".into());
        }
        if self.usage.schedule() != terminal_work::WorkSchedule::CURRENT.identity()
            || self.usage.total_units() > PURE_PSI_WORK_BUDGET
        {
            return Err("source invocation work policy changed".into());
        }
        let total = self
            .usage
            .attribution()
            .values()
            .try_fold(0_u64, |total, row| total.checked_add(row.units()));
        if total != Some(self.usage.total_units()) {
            return Err("source invocation attribution is inconsistent".into());
        }
        match &self.outcome {
            PureTerminalEvaluationOutcome::Materialized { usage, .. } => {
                usage
                    .validate()
                    .map_err(|error| format!("source invocation storage usage: {error:?}"))?;
                if usage.work_units != self.usage.total_units() {
                    return Err("source invocation work and storage measurements differ".into());
                }
            }
            PureTerminalEvaluationOutcome::Failed { .. } => {}
            PureTerminalEvaluationOutcome::Returned { .. } => {
                return Err(
                    "source invocation requires its materialized result measurement".into(),
                );
            }
        }
        Ok(())
    }
}

/// Actual costs incurred before preparation refused its request.
#[derive(Debug)]
pub struct SourcePreparationFailure {
    pub diagnostics: Vec<diagnostics::Diagnostic>,
    pub accounting: SourceCompletionAccounting,
}

#[derive(Debug, Clone, Default)]
pub struct SourceCompletionAccounting {
    receipts: Arc<Vec<PureEvaluationRecord>>,
    // Materializing a named constant must also check the original expressions.
    // Keep those inputs only until the source preparation finishes.
    constant_inputs: Arc<Vec<(usize, Arc<source_state::TypedTrees>)>>,
    constant_reaches: Arc<Vec<((u32, u32), Vec<symbols::SymbolHandle>)>>,
}

fn lookup_sorted<'a, K: Ord, V>(table: &'a [(K, V)], key: &K) -> Option<&'a V> {
    table
        .binary_search_by(|(existing, _)| existing.cmp(key))
        .ok()
        .map(|index| &table[index].1)
}

fn upsert_sorted<K: Ord, V>(table: &mut Vec<(K, V)>, key: K, value: V) {
    if let Some((last_key, last_value)) = table.last_mut() {
        match (*last_key).cmp(&key) {
            std::cmp::Ordering::Less => {
                table.push((key, value));
                return;
            }
            std::cmp::Ordering::Equal => {
                *last_value = value;
                return;
            }
            std::cmp::Ordering::Greater => {}
        }
    }
    match table.binary_search_by(|(existing, _)| existing.cmp(&key)) {
        Ok(index) => table[index].1 = value,
        Err(index) => table.insert(index, (key, value)),
    }
}

fn merge_sorted_owned<K: Ord, V>(dst: &mut Vec<(K, V)>, other: Vec<(K, V)>) {
    let mut left = std::mem::take(dst).into_iter().peekable();
    let mut right = other.into_iter().peekable();
    let mut merged = Vec::with_capacity(left.len() + right.len());
    while let (Some((lk, _)), Some((rk, _))) = (left.peek(), right.peek()) {
        match lk.cmp(rk) {
            std::cmp::Ordering::Less => merged.push(left.next().expect("checked peek")),
            std::cmp::Ordering::Greater => merged.push(right.next().expect("checked peek")),
            std::cmp::Ordering::Equal => {
                let _ = left.next();
                merged.push(right.next().expect("checked peek"));
            }
        }
    }
    merged.extend(left);
    merged.extend(right);
    *dst = merged;
}

fn merge_sorted_cloned<K: Ord + Clone, V: Clone>(dst: &mut Vec<(K, V)>, other: &[(K, V)]) {
    let mut left = std::mem::take(dst).into_iter().peekable();
    let mut right = other.iter().peekable();
    let mut merged = Vec::with_capacity(left.len() + right.len());
    while let (Some((lk, _)), Some((rk, _))) = (left.peek(), right.peek()) {
        match lk.cmp(rk) {
            std::cmp::Ordering::Less => merged.push(left.next().expect("checked peek")),
            std::cmp::Ordering::Greater => merged.push(right.next().expect("checked peek").clone()),
            std::cmp::Ordering::Equal => {
                let _ = left.next();
                merged.push(right.next().expect("checked peek").clone());
            }
        }
    }
    merged.extend(left);
    merged.extend(right.cloned());
    *dst = merged;
}

impl SourceCompletionAccounting {
    /// Constant materialization uses the exact source of the checked call. The
    /// pointer is local to this account and the table keeps that allocation alive.
    pub fn constant_input(
        &self,
        receipt: &PureTerminalEvaluationReceipt,
    ) -> Result<Option<&Arc<source_state::TypedTrees>>, String> {
        if !receipt.requested_by_constant {
            return Ok(None);
        }
        let key = receipt.site.requesting_source().as_ptr() as usize;
        lookup_sorted(&self.constant_inputs, &key)
            .map(Some)
            .ok_or_else(|| "constant validation requires its original source input".into())
    }

    pub fn record_constant_reaches(
        &mut self,
        rows: impl IntoIterator<Item = (symbols::SymbolHandle, Vec<symbols::SymbolHandle>)>,
    ) {
        let mut iter = rows.into_iter().peekable();
        if iter.peek().is_some() {
            let reaches = Arc::make_mut(&mut self.constant_reaches);
            for (symbol, reached) in iter {
                upsert_sorted(
                    reaches,
                    (symbol.arena_index(), symbol.generation()),
                    reached,
                );
            }
        }
    }

    pub fn constant_reach(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<&[symbols::SymbolHandle]> {
        lookup_sorted(
            &self.constant_reaches,
            &(symbol.arena_index(), symbol.generation()),
        )
        .map(Vec::as_slice)
    }

    /// Once preparation returns its result or diagnostics, only the charges travel on.
    pub fn release_constant_inputs(&mut self) {
        if !self.constant_inputs.is_empty() {
            self.constant_inputs = Arc::default();
        }
        if !self.constant_reaches.is_empty() {
            self.constant_reaches = Arc::default();
        }
    }

    pub fn has_complete_usage(&self) -> bool {
        self.receipts
            .iter()
            .all(PureEvaluationRecord::has_complete_usage)
    }

    pub fn receipts(&self) -> &[PureEvaluationRecord] {
        &self.receipts
    }

    pub fn validate_charges(&self) -> Result<(), String> {
        for receipt in self.receipts() {
            receipt.validate_charge()?;
        }
        Ok(())
    }
}

impl Extend<CanonicalScalarEvaluationReceipt> for SourceCompletionAccounting {
    fn extend<I: IntoIterator<Item = CanonicalScalarEvaluationReceipt>>(&mut self, receipts: I) {
        let mut receipts = receipts.into_iter().peekable();
        if receipts.peek().is_some() {
            Arc::make_mut(&mut self.receipts).extend(
                receipts.map(|receipt| PureEvaluationRecord::CanonicalScalar(Arc::new(receipt))),
            );
        }
    }
}

impl SourceCompletionAccounting {
    pub fn append(&mut self, other: Self) {
        if self.constant_inputs.is_empty() {
            self.constant_inputs = other.constant_inputs;
        } else if !other.constant_inputs.is_empty()
            && !Arc::ptr_eq(&self.constant_inputs, &other.constant_inputs)
        {
            let dst = Arc::make_mut(&mut self.constant_inputs);
            match Arc::try_unwrap(other.constant_inputs) {
                Ok(owned) => merge_sorted_owned(dst, owned),
                Err(shared) => merge_sorted_cloned(dst, &shared),
            }
        }
        if self.constant_reaches.is_empty() {
            self.constant_reaches = other.constant_reaches;
        } else if !other.constant_reaches.is_empty()
            && !Arc::ptr_eq(&self.constant_reaches, &other.constant_reaches)
        {
            let dst = Arc::make_mut(&mut self.constant_reaches);
            match Arc::try_unwrap(other.constant_reaches) {
                Ok(owned) => merge_sorted_owned(dst, owned),
                Err(shared) => merge_sorted_cloned(dst, &shared),
            }
        }
        if self.receipts.is_empty() {
            self.receipts = other.receipts;
        } else if !other.receipts.is_empty() && !Arc::ptr_eq(&self.receipts, &other.receipts) {
            if other.receipts.len() == 1 {
                let occurrence = other.receipts[0].occurrence();
                if !self
                    .receipts
                    .iter()
                    .any(|existing| existing.occurrence() == occurrence)
                {
                    let receipt = match Arc::try_unwrap(other.receipts) {
                        Ok(mut owned) => owned.pop().expect("checked single receipt"),
                        Err(shared) => shared[0].clone(),
                    };
                    Arc::make_mut(&mut self.receipts).push(receipt);
                }
                return;
            }
            // Prepare membership over these actual occurrences, not the
            // universe of possible IDs. Tag 0 sorts before any incoming
            // position (position + 1), so an existing occurrence always wins.
            let mut occurrences = Vec::with_capacity(self.receipts.len() + other.receipts.len());
            occurrences.extend(
                self.receipts
                    .iter()
                    .map(|receipt| (receipt.occurrence(), 0_usize)),
            );
            occurrences.extend(
                other
                    .receipts
                    .iter()
                    .enumerate()
                    .map(|(position, receipt)| (receipt.occurrence(), position + 1)),
            );
            occurrences.sort_unstable();
            occurrences.dedup_by_key(|(occurrence, _)| *occurrence);
            occurrences.retain(|(_, tag)| *tag != 0);
            if !occurrences.is_empty() {
                occurrences.sort_unstable_by_key(|(_, tag)| *tag);
                let target = Arc::make_mut(&mut self.receipts);
                target.reserve(occurrences.len());
                for (_, tag) in occurrences {
                    target.push(other.receipts[tag - 1].clone());
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sym(index: u32, gen_num: u32) -> symbols::SymbolHandle {
        symbols::SymbolHandle::from_parts(index, gen_num)
    }

    #[test]
    fn sorted_constant_reaches_insert_lookup_merge_and_release() {
        let mut left = SourceCompletionAccounting::default();
        left.record_constant_reaches([
            (sym(5, 1), vec![sym(10, 1)]),
            (sym(2, 1), vec![sym(20, 1)]),
        ]);
        assert_eq!(
            left.constant_reach(sym(2, 1)),
            Some([sym(20, 1)].as_slice())
        );
        assert_eq!(
            left.constant_reach(sym(5, 1)),
            Some([sym(10, 1)].as_slice())
        );
        assert_eq!(left.constant_reach(sym(3, 1)), None);

        // Overwrite existing key via record_constant_reaches.
        left.record_constant_reaches([(sym(5, 1), vec![sym(11, 1), sym(12, 1)])]);
        assert_eq!(
            left.constant_reach(sym(5, 1)),
            Some([sym(11, 1), sym(12, 1)].as_slice())
        );

        let mut right = SourceCompletionAccounting::default();
        right.record_constant_reaches([
            (sym(1, 1), vec![sym(30, 1)]),
            (sym(5, 1), vec![sym(99, 1)]),
            (sym(8, 1), vec![sym(40, 1)]),
        ]);

        // Self-append (ptr_eq) is a no-op; merging right overwrites sym(5,1) and inserts 1 and 8.
        let cloned_left = left.clone();
        left.append(cloned_left);
        left.append(right);
        assert_eq!(
            left.constant_reach(sym(1, 1)),
            Some([sym(30, 1)].as_slice())
        );
        assert_eq!(
            left.constant_reach(sym(2, 1)),
            Some([sym(20, 1)].as_slice())
        );
        assert_eq!(
            left.constant_reach(sym(5, 1)),
            Some([sym(99, 1)].as_slice())
        );
        assert_eq!(
            left.constant_reach(sym(8, 1)),
            Some([sym(40, 1)].as_slice())
        );

        left.release_constant_inputs();
        assert_eq!(left.constant_reach(sym(5, 1)), None);
    }

    #[test]
    fn merge_sorted_owned_and_cloned_agree_on_order_and_overwrites() {
        let mut owned_dst = vec![(1_u32, "a"), (3, "b"), (5, "c")];
        merge_sorted_owned(&mut owned_dst, vec![(2, "x"), (3, "b2"), (6, "y")]);
        assert_eq!(
            owned_dst,
            vec![(1, "a"), (2, "x"), (3, "b2"), (5, "c"), (6, "y")]
        );

        let mut cloned_dst = vec![(1_u32, "a"), (3, "b"), (5, "c")];
        merge_sorted_cloned(&mut cloned_dst, &[(2, "x"), (3, "b2"), (6, "y")]);
        assert_eq!(cloned_dst, owned_dst);
    }
}
