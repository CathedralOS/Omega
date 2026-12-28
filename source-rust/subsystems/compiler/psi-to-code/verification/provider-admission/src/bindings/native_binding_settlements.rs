// Support module settling Build-owned direct imports, function-table fields,
// and syscalls reached by the current execution scope.

use build_providers::plans::EvaluatedNativeBinding;
use native_binding_admission::CheckedNativeBinding;

const LINEAR_LOOKUP_THRESHOLD: usize = 8;

// Avoid sorting or allocating an index when there is only one binding row or at
// most `LINEAR_LOOKUP_THRESHOLD` calling applications; `find_unique` always
// fails closed (`None`) if two rows share the same key.
enum UniqueKeyLookup<'a, T, K> {
    Linear(&'a [T], fn(&T) -> &K),
    SortedSlice(&'a [T], fn(&T) -> &K),
    SortedRefs(Vec<&'a T>, fn(&T) -> &K),
}

impl<'a, T, K: Ord> UniqueKeyLookup<'a, T, K> {
    fn new(items: &'a [T], multiple_lookups: bool, key: fn(&T) -> &K) -> Self {
        if !multiple_lookups || items.len() <= LINEAR_LOOKUP_THRESHOLD {
            Self::Linear(items, key)
        } else if items.is_sorted_by_key(&key) {
            Self::SortedSlice(items, key)
        } else {
            let mut refs: Vec<&T> = items.iter().collect();
            refs.sort_unstable_by_key(|item| key(item));
            Self::SortedRefs(refs, key)
        }
    }

    fn find_unique(&self, target: &K) -> Option<&'a T> {
        match self {
            Self::Linear(items, key) => {
                let mut matches = items.iter().filter(|item| key(item) == target);
                matches.next().filter(|_| matches.next().is_none())
            }
            Self::SortedSlice(items, key) => {
                let start = items.partition_point(|item| key(item) < target);
                if start < items.len()
                    && key(&items[start]) == target
                    && (start + 1 == items.len() || key(&items[start + 1]) != target)
                {
                    Some(&items[start])
                } else {
                    None
                }
            }
            Self::SortedRefs(refs, key) => {
                let start = refs.partition_point(|item| key(item) < target);
                if start < refs.len()
                    && key(refs[start]) == target
                    && (start + 1 == refs.len() || key(refs[start + 1]) != target)
                {
                    Some(refs[start])
                } else {
                    None
                }
            }
        }
    }
}

pub(crate) fn settle<'execution>(
    input: &crate::AdmissionSource<'_>,
    request: &crate::ProviderAdmissionRequest<'_, 'execution>,
    compiler_builtins: &[&target_bound_program::builtins::SelectedCompilerBuiltin],
) -> Result<
    (
        Vec<crate::AdmittedBoundarySettlement<'execution>>,
        Vec<crate::AdmittedTerminalMechanism>,
    ),
    Vec<diagnostics::Diagnostic>,
> {
    use crate::AdmittedBoundaryExecution;
    use target_vocabulary::{
        BoundarySettlementRealization, NormalizedForeignCallBinding,
        NormalizedForeignCallMechanism, NormalizedForeignExecution, NormalizedSystemCallBinding,
    };
    let retained = request.native_bindings;
    if retained.rows.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let refuse = |reason: String| {
        vec![
            diagnostics::Diagnostic::error(format!("native Build binding admission: {reason}"))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
        ]
    };
    let mut settlements = Vec::with_capacity(retained.rows.len());
    let mut mechanisms = Vec::with_capacity(retained.rows.len());
    let multiple_rows = retained.rows.len() > 1;
    if multiple_rows {
        let mut seen_boundaries = arena::IdSet::default();
        for row in retained.rows.iter() {
            if !seen_boundaries.insert(row.boundary) {
                return Err(refuse("duplicate exact boundary supply".into()));
            }
        }
    }
    let builtin_boundaries = (multiple_rows && compiler_builtins.len() > LINEAR_LOOKUP_THRESHOLD)
        .then(|| {
            let mut set = arena::IdSet::default();
            for builtin in compiler_builtins {
                set.insert(builtin.boundary());
            }
            set
        });
    let calling_lookup =
        UniqueKeyLookup::new(request.installed_calling, multiple_rows, |app| &app.abi);
    let target_native_policy =
        calling_conventions::CallingPolicy::native_for_target(request.target());
    let target_syscall_policy =
        calling_conventions::CallingPolicy::native_syscall_for_target(request.target());
    let module = input.module();
    for row in retained.rows.iter() {
        let contract =
            CheckedNativeBinding::admit(row, retained, module, request.profile).map_err(refuse)?;
        let requirement = module
            .identities
            .text(contract.boundary().identity)
            .ok_or_else(|| refuse("boundary has no terminal identity".into()))?;
        let competes_with_builtin = match &builtin_boundaries {
            Some(set) => set.contains(row.boundary),
            None => compiler_builtins
                .iter()
                .any(|builtin| builtin.boundary() == row.boundary),
        };
        if request
            .selected_provider_plans
            .selected_requirement_row(requirement)
            .is_some()
            || competes_with_builtin
        {
            return Err(refuse(
                "boundary has competing native and provider executions".into(),
            ));
        }
        // The module may retain choices for other roots. Only the actual
        // admitted execution scope produces a physical settlement here.
        if input.plan().boundary_machine(row.boundary).is_none() {
            continue;
        }
        let abi = module.calling_abi_identity(row.boundary).map_err(refuse)?;
        let application = calling_lookup
            .find_unique(&abi)
            .ok_or_else(|| refuse("binding has no unique exact calling application".into()))?;
        let execution = contract.execution(application).map_err(refuse)?;
        let receipt = row.binding.receipt().identity_digest();
        let entry = application.plan.plan().clone();
        let (mechanism, physical) = match &row.binding {
            EvaluatedNativeBinding::Import(import) => {
                if entry.call.policy != target_native_policy {
                    return Err(refuse("import has another target calling policy".into()));
                }
                let physical = crate::normalized_foreign_terminal_mechanism(
                    import.locator(),
                    &entry,
                    application
                        .callback_context_closed
                        .then_some(&application.callback_context),
                )
                .map_err(refuse)?;
                (
                    NormalizedForeignCallMechanism::BuildImport {
                        stack: contract.caller_stack(execution).map_err(refuse)?,
                        locator: import.locator().clone(),
                        receipt,
                        requirement_identity: requirement.into(),
                    },
                    physical,
                )
            }
            EvaluatedNativeBinding::FunctionField(field) => {
                let dispatch = native_binding_admission::function_field_dispatch(
                    module,
                    contract.boundary(),
                    field,
                    application,
                )
                .map_err(refuse)?;
                let source = target_vocabulary::TableBindingSource::BuildBinding {
                    stack: contract.caller_stack(execution).map_err(refuse)?,
                    receipt,
                    requirement_identity: requirement.into(),
                };
                (
                    NormalizedForeignCallMechanism::Table {
                        target: request.profile,
                        byte_offset: dispatch.byte_offset,
                        table_operand: dispatch.table_operand,
                        dispatch_only: dispatch.dispatch_only,
                        source,
                    },
                    terminal_authority_receipts::TerminalMechanismIdentity::Table {
                        target: request.profile,
                        authority: terminal_authority_receipts::TableBindingAuthority::Build(
                            receipt,
                        ),
                        calling: build_providers::plans::BoundaryCallingPlanCommitment::from_digest(
                            entry.contract_commitment_digest(),
                        ),
                        byte_offset: dispatch.byte_offset,
                        table_operand: dispatch.table_operand,
                        dispatch_only: dispatch.dispatch_only,
                    },
                )
            }
            EvaluatedNativeBinding::Syscall(syscall) => {
                let policy = target_syscall_policy
                    .ok_or_else(|| refuse("syscall target is unsupported".into()))?;
                let signature = calling_conventions::CallSignature::of_placements(
                    &entry.call.parameters,
                    entry.call.result.as_ref(),
                );
                if calling_conventions::evaluate_call_plan(policy, &signature).as_ref()
                    != Ok(&entry.call)
                {
                    return Err(refuse(
                        "syscall has another exact kernel calling policy".into(),
                    ));
                }
                let physical = crate::conservative_syscall_terminal_mechanism(
                    request.profile,
                    syscall.number(),
                    input.plan(),
                    row.boundary,
                    input.closed_module(),
                )
                .map_err(refuse)?;
                (
                    NormalizedForeignCallMechanism::SystemCall(NormalizedSystemCallBinding {
                        target: request.profile,
                        number: syscall.number(),
                        requirement_identity: requirement.into(),
                        execution: NormalizedForeignExecution::NativeBinding(receipt),
                    }),
                    physical,
                )
            }
        };
        let foreign = NormalizedForeignCallBinding {
            boundary_entry_plan: entry,
            mechanism,
        };
        if !foreign.has_valid_entry_mechanism() {
            return Err(refuse(
                "binding has an invalid physical entry mechanism".into(),
            ));
        }
        settlements.push(crate::AdmittedBoundarySettlement {
            boundary: row.boundary,
            execution: AdmittedBoundaryExecution::NativeBinding {
                execution,
                schema: row.schema.identity_digest(),
            },
            realization: BoundarySettlementRealization::NormalizedForeignCall(foreign),
        });
        mechanisms.push(crate::AdmittedTerminalMechanism {
            boundary: row.boundary,
            mechanism: physical,
        });
    }
    Ok((settlements, mechanisms))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug, PartialEq, Eq)]
    struct Entry {
        key: u32,
        value: u32,
    }

    #[test]
    fn unique_key_lookup_matches_across_linear_sorted_and_unsorted_modes() {
        let sorted: Vec<Entry> = (0u32..16)
            .map(|entry_index| Entry {
                key: entry_index * 2,
                value: entry_index + 100,
            })
            .collect();
        let mut unsorted: Vec<Entry> = sorted
            .iter()
            .rev()
            .map(|entry| Entry {
                key: entry.key,
                value: entry.value,
            })
            .collect();
        unsorted.push(Entry { key: 6, value: 999 });

        let linear = UniqueKeyLookup::new(&sorted[..4], true, |entry| &entry.key);
        assert!(matches!(linear, UniqueKeyLookup::Linear(..)));
        assert_eq!(linear.find_unique(&4).map(|entry| entry.value), Some(102));
        assert_eq!(linear.find_unique(&5), None);

        let sorted_mode = UniqueKeyLookup::new(&sorted, true, |entry| &entry.key);
        assert!(matches!(sorted_mode, UniqueKeyLookup::SortedSlice(..)));
        for entry_index in 0u32..16 {
            assert_eq!(
                sorted_mode
                    .find_unique(&(entry_index * 2))
                    .map(|entry| entry.value),
                Some(entry_index + 100)
            );
            assert_eq!(sorted_mode.find_unique(&(entry_index * 2 + 1)), None);
        }

        let unsorted_mode = UniqueKeyLookup::new(&unsorted, true, |entry| &entry.key);
        assert!(matches!(unsorted_mode, UniqueKeyLookup::SortedRefs(..)));
        assert_eq!(
            unsorted_mode.find_unique(&0).map(|entry| entry.value),
            Some(100)
        );
        assert_eq!(
            unsorted_mode.find_unique(&30).map(|entry| entry.value),
            Some(115)
        );
        // Duplicate key 6 must fail closed (None).
        assert_eq!(unsorted_mode.find_unique(&6), None);
        assert_eq!(unsorted_mode.find_unique(&99), None);
    }
}
