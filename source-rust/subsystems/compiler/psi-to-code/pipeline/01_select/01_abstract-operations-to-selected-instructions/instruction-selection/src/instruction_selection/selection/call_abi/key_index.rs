// Flat sorted lookup index over a target register environment's canonical call
// constraint banks. Replaces per-call linear scans over `call_aggregate`,
// `call_scalar`, `call_unit`, and `call_unit_mixed` with a single binary search
// while preserving exact fail-closed uniqueness checks for ambiguous rows.

use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterConstraintKey, RegisterOperandAccess, RegisterViewId};
use selected_instructions::SelectedConstraintKeys;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum CallKeyFamily {
    Aggregate,
    Scalar,
    Unit,
    TailCall,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EntryResolution {
    Unique(RegisterConstraintKey),
    Ambiguous,
}

#[derive(Debug, Clone, Copy)]
struct CallKeyEntry {
    family: CallKeyFamily,
    inputs: usize,
    views_start: usize,
    views_len: usize,
    resolution: EntryResolution,
}

#[derive(Debug)]
struct BankIndex {
    bank_ptr: usize,
    entries: Box<[CallKeyEntry]>,
    views: Box<[RegisterViewId]>,
    invoke_no_normal: Box<[RegisterConstraintKey]>,
}

impl BankIndex {
    fn build(
        keys: &SelectedConstraintKeys,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Self {
        struct DraftRow {
            family: CallKeyFamily,
            inputs: usize,
            views_start: usize,
            views_len: usize,
            key: RegisterConstraintKey,
        }

        let estimated = keys.call_aggregate.len()
            + keys.call_scalar.len()
            + (keys.call_unit.len() + keys.call_unit_mixed.len()) * 2;
        let mut drafts: Vec<DraftRow> = Vec::with_capacity(estimated);
        let mut flat_views: Vec<RegisterViewId> = Vec::with_capacity(estimated * 4);

        let mut push_invocation = |family: CallKeyFamily, key: RegisterConstraintKey| {
            let Some(row) = environment.constraint(key) else {
                return;
            };
            let views_start = flat_views.len();
            let mut inputs = 0usize;
            let mut seen_def = false;
            for operand in &row.operands {
                let Some(view) = operand.fixed_view else {
                    flat_views.truncate(views_start);
                    return;
                };
                match operand.access {
                    RegisterOperandAccess::Use if !seen_def => {
                        inputs += 1;
                    }
                    RegisterOperandAccess::Def => {
                        seen_def = true;
                    }
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef => {
                        flat_views.truncate(views_start);
                        return;
                    }
                }
                flat_views.push(view);
            }
            let views_len = flat_views.len() - views_start;
            drafts.push(DraftRow {
                family,
                inputs,
                views_start,
                views_len,
                key,
            });
        };

        for &key in &keys.call_aggregate {
            push_invocation(CallKeyFamily::Aggregate, key);
        }
        for &key in &keys.call_scalar {
            push_invocation(CallKeyFamily::Scalar, key);
        }
        for &key in keys.call_unit.iter().chain(&keys.call_unit_mixed) {
            push_invocation(CallKeyFamily::Unit, key);
        }
        drop(push_invocation);
        for &key in keys.call_unit.iter().chain(&keys.call_unit_mixed) {
            let Some(row) = environment.constraint(key) else {
                continue;
            };
            let views_start = flat_views.len();
            let mut valid_tail = true;
            for operand in &row.operands {
                match (operand.access, operand.fixed_view) {
                    (RegisterOperandAccess::Use, Some(view)) => flat_views.push(view),
                    (RegisterOperandAccess::Def | RegisterOperandAccess::UseDef, _)
                    | (RegisterOperandAccess::Use, None) => {
                        valid_tail = false;
                        break;
                    }
                }
            }
            if !valid_tail {
                flat_views.truncate(views_start);
                continue;
            }
            let views_len = flat_views.len() - views_start;
            drafts.push(DraftRow {
                family: CallKeyFamily::TailCall,
                inputs: views_len,
                views_start,
                views_len,
                key,
            });
        }

        drafts.sort_unstable_by(|left, right| {
            let left_views = &flat_views[left.views_start..left.views_start + left.views_len];
            let right_views = &flat_views[right.views_start..right.views_start + right.views_len];
            (left.family, left.inputs, left.views_len, left_views).cmp(&(
                right.family,
                right.inputs,
                right.views_len,
                right_views,
            ))
        });

        let mut entries: Vec<CallKeyEntry> = Vec::with_capacity(drafts.len());
        let mut compacted_views: Vec<RegisterViewId> = Vec::with_capacity(flat_views.len());
        for draft in drafts {
            let view_slice = &flat_views[draft.views_start..draft.views_start + draft.views_len];
            if let Some(previous) = entries.last_mut()
                && previous.family == draft.family
                && previous.inputs == draft.inputs
                && previous.views_len == draft.views_len
                && &compacted_views[previous.views_start..previous.views_start + previous.views_len]
                    == view_slice
            {
                previous.resolution = EntryResolution::Ambiguous;
                continue;
            }
            let views_start = compacted_views.len();
            compacted_views.extend_from_slice(view_slice);
            entries.push(CallKeyEntry {
                family: draft.family,
                inputs: draft.inputs,
                views_start,
                views_len: draft.views_len,
                resolution: EntryResolution::Unique(draft.key),
            });
        }

        let mut invoke_no_normal = keys.invoke_no_normal.clone();
        invoke_no_normal.sort_unstable();
        invoke_no_normal.dedup();

        Self {
            bank_ptr: keys as *const SelectedConstraintKeys as usize,
            entries: entries.into_boxed_slice(),
            views: compacted_views.into_boxed_slice(),
            invoke_no_normal: invoke_no_normal.into_boxed_slice(),
        }
    }

    fn lookup(
        &self,
        family: CallKeyFamily,
        inputs: usize,
        views: &[RegisterViewId],
        require_no_normal: bool,
    ) -> Option<RegisterConstraintKey> {
        let index = self
            .entries
            .binary_search_by(|entry| {
                let entry_views =
                    &self.views[entry.views_start..entry.views_start + entry.views_len];
                (entry.family, entry.inputs, entry.views_len, entry_views).cmp(&(
                    family,
                    inputs,
                    views.len(),
                    views,
                ))
            })
            .ok()?;
        let EntryResolution::Unique(key) = self.entries[index].resolution else {
            return None;
        };
        if require_no_normal && self.invoke_no_normal.binary_search(&key).is_err() {
            return None;
        }
        Some(key)
    }
}

#[derive(Debug)]
pub(crate) struct CallKeyIndex {
    banks: [Option<BankIndex>; 2],
}

impl CallKeyIndex {
    pub(crate) fn new(environment: &ValidatedTargetRegisterEnvironment) -> Self {
        if environment.target() == target::NativeTarget::windows_x64() {
            let microsoft =
                environment.call_keys(calling_conventions::CallingPolicy::MicrosoftX64, false);
            let system_v =
                environment.call_keys(calling_conventions::CallingPolicy::SystemVAMD64, true);
            Self {
                banks: [
                    microsoft.map(|keys| BankIndex::build(keys, environment)),
                    system_v.map(|keys| BankIndex::build(keys, environment)),
                ],
            }
        } else {
            let native_policy =
                calling_conventions::CallingPolicy::native_for_target(environment.target());
            let bank = environment
                .call_keys(native_policy, true)
                .map(|keys| BankIndex::build(keys, environment));
            Self {
                banks: [bank, None],
            }
        }
    }

    pub(crate) fn lookup(
        &self,
        keys: &SelectedConstraintKeys,
        family: CallKeyFamily,
        inputs: usize,
        views: &[RegisterViewId],
        require_no_normal: bool,
    ) -> Option<RegisterConstraintKey> {
        let target_pointer = keys as *const SelectedConstraintKeys as usize;
        for bank in self.banks.iter().flatten() {
            if bank.bank_ptr == target_pointer {
                return bank.lookup(family, inputs, views, require_no_normal);
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::{RegisterInstructionConstraint, RegisterOperandConstraint};

    fn linear_lookup(
        keys: &SelectedConstraintKeys,
        environment: &ValidatedTargetRegisterEnvironment,
        family: CallKeyFamily,
        inputs: usize,
        views: &[RegisterViewId],
        require_no_normal: bool,
    ) -> Option<RegisterConstraintKey> {
        let (primary, secondary): (&[RegisterConstraintKey], &[RegisterConstraintKey]) =
            match family {
                CallKeyFamily::Aggregate => (keys.call_aggregate.as_slice(), &[]),
                CallKeyFamily::Scalar => (keys.call_scalar.as_slice(), &[]),
                CallKeyFamily::Unit | CallKeyFamily::TailCall => {
                    (keys.call_unit.as_slice(), keys.call_unit_mixed.as_slice())
                }
            };
        let mut matches = primary.iter().chain(secondary).filter(|key| {
            environment.constraint(**key).is_some_and(|row| {
                row.operands.len() == views.len()
                    && row.operands.iter().zip(views).enumerate().all(
                        |(position, (operand, view))| {
                            let expected_access = match family {
                                CallKeyFamily::TailCall => RegisterOperandAccess::Use,
                                CallKeyFamily::Aggregate
                                | CallKeyFamily::Scalar
                                | CallKeyFamily::Unit => {
                                    if position < inputs {
                                        RegisterOperandAccess::Use
                                    } else {
                                        RegisterOperandAccess::Def
                                    }
                                }
                            };
                            operand.access == expected_access && operand.fixed_view == Some(*view)
                        },
                    )
            })
        });
        let result = *matches.next()?;
        (matches.next().is_none()
            && (!require_no_normal || keys.invoke_no_normal.contains(&result)))
        .then_some(result)
    }

    #[test]
    fn indexed_lookup_matches_linear_scan_on_baseline_environment() {
        let target = target::NativeTarget::macos_arm64();
        let environment =
            register_environment::baseline_target_register_environment(target).expect("env");
        let index = CallKeyIndex::new(&environment);
        let keys = environment.selected_keys_ref();
        for (family, slice) in [
            (CallKeyFamily::Aggregate, keys.call_aggregate.as_slice()),
            (CallKeyFamily::Scalar, keys.call_scalar.as_slice()),
            (CallKeyFamily::Unit, keys.call_unit.as_slice()),
            (CallKeyFamily::Unit, keys.call_unit_mixed.as_slice()),
            (CallKeyFamily::TailCall, keys.call_unit.as_slice()),
        ] {
            for &key in slice.iter().take(64) {
                let row: &RegisterInstructionConstraint =
                    environment.constraint(key).expect("constraint row");
                let views: Vec<RegisterViewId> = row
                    .operands
                    .iter()
                    .filter_map(|operand: &RegisterOperandConstraint| operand.fixed_view)
                    .collect();
                if views.len() != row.operands.len() {
                    continue;
                }
                let inputs = match family {
                    CallKeyFamily::TailCall => views.len(),
                    CallKeyFamily::Aggregate | CallKeyFamily::Scalar | CallKeyFamily::Unit => row
                        .operands
                        .iter()
                        .take_while(|operand| operand.access == RegisterOperandAccess::Use)
                        .count(),
                };
                for require_no_normal in [false, true] {
                    let expected = linear_lookup(
                        keys,
                        &environment,
                        family,
                        inputs,
                        &views,
                        require_no_normal,
                    );
                    let actual = index.lookup(keys, family, inputs, &views, require_no_normal);
                    assert_eq!(
                        actual, expected,
                        "mismatch for key {key:?} family {family:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn duplicate_row_fails_closed_as_ambiguous() {
        let target = target::NativeTarget::macos_arm64();
        let base_env =
            register_environment::baseline_target_register_environment(target).expect("env");
        let mut keys = base_env.selected_keys();
        let duplicated = *keys.call_unit.first().expect("at least one call_unit key");
        keys.call_unit.push(duplicated);
        let env = base_env.with_selected_keys_for_test(keys);
        let index = CallKeyIndex::new(&env);
        let row = env.constraint(duplicated).expect("row");
        let views: Vec<RegisterViewId> = row
            .operands
            .iter()
            .filter_map(|operand| operand.fixed_view)
            .collect();
        let inputs = row
            .operands
            .iter()
            .take_while(|operand| operand.access == RegisterOperandAccess::Use)
            .count();
        assert_eq!(
            index.lookup(
                env.selected_keys_ref(),
                CallKeyFamily::Unit,
                inputs,
                &views,
                false,
            ),
            None
        );
    }
}
