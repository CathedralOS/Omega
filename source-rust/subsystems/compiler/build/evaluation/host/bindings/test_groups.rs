// Support module for `host::bindings` that registers test groups, lends mutable
// `disabled`/`private_filesystem` configuration cells to the guest, and records
// tags and per-target engine policies.

use super::*;
use build_model::accounting::EvaluationStorageLease;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ScalarType, StructuralFieldId, StructuralTypeId,
};
use source_compiler::registered_tests::{TestEnginePolicy, TestTargetEngines};
use source_compiler::representations::declaration_selection::TestGroupConfiguration;
use terminal_interpreter::{
    TerminalAggregateValue, TerminalInvocationScalar, TerminalReferencePayload,
    TerminalReferenceResult, TerminalReferenceScalarBacking, TerminalScalarBacking,
    TerminalScalarBackingHandle,
};

pub(super) struct RegisteredTestGroup {
    selection: ExecutedProductSelection,
    tags: Vec<(std::sync::Arc<str>, Option<EvaluationStorageLease>)>,
    providers: Vec<ExecutedProductSelection>,
    engines: Vec<(
        TestTargetEngines,
        Option<build_model::accounting::EvaluationStorageLease>,
    )>, // Sorted ascending by `target.code()`.
    pub(super) fixture: super::test_fixtures::TestFixture,
    disabled: TerminalInvocationScalar, // Lent to guest; its backing identity also authenticates group calls.
    private_filesystem: TerminalInvocationScalar, // Lent to guest under `inputs.private_filesystem`.
    _storage: Option<build_model::accounting::EvaluationStorageLease>,
}

impl RegisteredTestGroup {
    // Authenticate a mutable `TestGroup` borrow by checking that its `disabled`
    // field points to the exact scalar cell we lent when registering this group.
    pub(super) fn owns_settings(&self, backing: &TerminalScalarBackingHandle) -> bool {
        self.disabled.shares_storage(backing)
    }

    pub(super) fn select_provider(
        &mut self,
        provider: ExecutedProductSelection,
    ) -> Result<(), TerminalEffectRejection> {
        self.providers.try_reserve(1).map_err(|_| {
            TerminalEffectRejection::new("cannot retain test group provider selection")
        })?;
        self.providers.push(provider);
        Ok(())
    }

    pub(super) fn finish(
        mut self,
        account: Option<&build_model::accounting::EvaluationInvocationAccount>,
    ) -> Result<ExecutedBuildSelection, String> {
        let boolean = |cell: &TerminalInvocationScalar| match cell
            .read()
            .map_err(|error| error.reason.to_string())?
        {
            TerminalScalarValue::BooleanBits(value, _) => Ok(value),
            TerminalScalarValue::Integer { .. }
            | TerminalScalarValue::WideInteger { .. }
            | TerminalScalarValue::IeeeFloat(_)
            | TerminalScalarValue::Callable { .. }
            | TerminalScalarValue::HostAddress { .. }
            | TerminalScalarValue::UndeterminedNaN(_) => {
                Err(String::from("test group lost its boolean setting"))
            }
        };
        let (inputs, expected) = self
            .fixture
            .finish(boolean(&self.private_filesystem)?, account)?;
        if let Some(account) = account {
            let rows = self.engines.len() as u64;
            account
                .charge_result_custody(rows, rows * std::mem::size_of::<TestTargetEngines>() as u64)
                .map_err(|error| error.to_string())?;
            for (tag, _) in &self.tags {
                account
                    .charge_result_custody(1, tag.len() as u64)
                    .map_err(|error| error.to_string())?;
            }
        }
        self.selection.test_group = Some(TestGroupConfiguration {
            tags: self
                .tags
                .into_iter()
                .map(|(tag, _lease)| tag.to_string().into_boxed_str())
                .collect(),
            engines: self.engines.into_iter().map(|(row, _lease)| row).collect(),
            expected,
            disabled: boolean(&self.disabled)?,
            inputs,
            providers: self.providers,
        });
        Ok(ExecutedBuildSelection::Declaration(self.selection))
    }
}

pub(super) struct GroupShape {
    referent: StructuralTypeId,
    disabled: StructuralFieldId,
    inputs: StructuralFieldId,
    private_filesystem: StructuralFieldId,
}

impl GroupShape {
    pub(super) fn from_boundary(
        module: &terminal_psi::TerminalModule,
        site: &TerminalBuildBindingCall,
    ) -> Option<Self> {
        let result = &module.boundary_machine(site.site.boundary)?.result;
        let terminal_psi::BoundaryMachineResult::Structural(result) = result else {
            return None;
        };
        let terminal_psi::StructuralTypeShape::Reference {
            referent,
            access: terminal_psi::StructuralAccess::MutableBorrow,
        } = module.structural_type(result.structural_type)?.shape
        else {
            return None;
        };
        let [disabled, inputs] = module.structural_type(referent)?.shape.record_fields()? else {
            return None;
        };
        let input_type = inputs.field_type.as_structural()?;
        let [filesystem] = module.structural_type(input_type)?.shape.record_fields()? else {
            return None;
        };
        let boolean = terminal_psi::StructuralFieldType::Scalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        ));
        (module.identities.text(disabled.identity) == Some("disabled")
            && disabled.field_type == boolean
            && module.identities.text(inputs.identity) == Some("inputs")
            && module.identities.text(filesystem.identity) == Some("private_filesystem")
            && filesystem.field_type == boolean)
            .then_some(Self {
                referent,
                disabled: disabled.id,
                inputs: inputs.id,
                private_filesystem: filesystem.id,
            })
    }

    pub(super) fn referent(&self) -> StructuralTypeId {
        self.referent
    }

    pub(super) fn disabled_path(&self) -> [CanonicalStructuralPathSegment; 1] {
        [CanonicalStructuralPathSegment::Field(self.disabled)]
    }

    fn issue(
        &self,
        disabled: TerminalInvocationScalar,
        private_filesystem: TerminalInvocationScalar,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        use CanonicalStructuralPathSegment::Field;
        let mut values = Vec::with_capacity(2);
        let mut scalars = Vec::with_capacity(2);
        for (path, cell) in [
            (self.disabled_path().to_vec(), disabled),
            (
                vec![Field(self.inputs), Field(self.private_filesystem)],
                private_filesystem,
            ),
        ] {
            values.push((path.clone(), cell.read()?));
            scalars.push(TerminalReferenceScalarBacking {
                path,
                backing: TerminalScalarBackingHandle::invocation(cell),
            });
        }
        Ok(TerminalEffectResult::Reference(TerminalReferenceResult {
            referent: TerminalReferencePayload::Resident {
                aggregate: TerminalAggregateValue::from_scalars(self.referent, None, values),
                scalars,
            },
            references: Vec::new(),
        }))
    }
}

impl TerminalBuildBindingHost {
    pub(super) fn register_test_group(
        &self,
        state: &mut BindingState,
        call: &TerminalBuildBindingCall,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let refuse = TerminalEffectRejection::new;
        let BuildSelectionRequest::Declaration(request) = &call.request else {
            return Err(refuse("test group registration lost its declaration"));
        };
        if request.operation != BuildOperation::TestGroupRegistration {
            return Err(refuse(
                "test group registration has another ticket's operation",
            ));
        }
        let selecting_machine = call
            .selecting_machine
            .ok_or_else(|| refuse("test group lost its selecting machine"))?;
        let shape = self
            .group_shape
            .as_ref()
            .ok_or_else(|| refuse("test group lost its declared configuration"))?;
        state
            .executed
            .try_reserve(1)
            .map_err(|_| refuse("cannot retain registered test group"))?;
        let storage = self
            .account
            .as_ref()
            .map(|account| account.reserve_storage(2, 2))
            .transpose()
            .map_err(|error| {
                TerminalEffectRejection::new(format!("test group configuration storage: {error}"))
            })?;
        let disabled = TerminalInvocationScalar::new(TerminalScalarValue::BooleanBits(
            false,
            semantic_vocabulary::BooleanWidth::BYTE,
        ))?;
        let private_filesystem = TerminalInvocationScalar::new(TerminalScalarValue::BooleanBits(
            false,
            semantic_vocabulary::BooleanWidth::BYTE,
        ))?;
        let result = shape.issue(disabled.clone(), private_filesystem.clone())?;
        if let Some(account) = &self.account {
            account.charge_result_custody(2, 2).map_err(|error| {
                TerminalEffectRejection::new(format!("test group configuration result: {error}"))
            })?;
        }
        state
            .executed
            .push(ActivationSelection::TestGroup(RegisteredTestGroup {
                selection: ExecutedProductSelection {
                    request: Arc::clone(request),
                    selecting_machine: Some(selecting_machine),
                    static_environment: call.static_environment.clone(),
                    test_group: None,
                    target: None,
                    composition: None,
                },
                providers: Vec::new(),
                tags: Vec::new(),
                engines: Vec::new(),
                fixture: Default::default(),
                disabled,
                private_filesystem,
                _storage: storage,
            }));
        Ok(result)
    }
}

// @Volatile: engine (0=psi, 1=native) and policy (0=IfAvailable, 1=Required, 2=Disabled)
// codes must match the Build stdlib test-engine enum discriminants.
fn decode_test_engine_config(
    target_code: u64,
    engine_code: u64,
    policy_code: u64,
) -> Result<
    (
        semantic_vocabulary::source_selections::ProductTarget,
        bool,
        TestEnginePolicy,
    ),
    &'static str,
> {
    let target = semantic_vocabulary::source_selections::ProductTarget::from_code(target_code)
        .ok_or("unknown test target")?;
    let policy = match policy_code {
        0 => TestEnginePolicy::IfAvailable,
        1 => TestEnginePolicy::Required,
        2 => TestEnginePolicy::Disabled,
        _ => return Err("unknown test engine policy"),
    };
    let native = match engine_code {
        0 => false,
        1 => true,
        _ => return Err("unknown test engine"),
    };
    Ok((target, native, policy))
}

impl TerminalBuildBindingAdapter {
    pub(super) fn configure_test_tag(
        &mut self,
        registration: usize,
        effect: &TerminalEffect,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let refuse = TerminalEffectRejection::new;
        let TerminalEffect::BoundaryCall {
            arguments,
            byte_sequence_arguments,
            result,
            ..
        } = effect
        else {
            return Err(refuse("test tag configuration requires a boundary call"));
        };
        let [None, Some(bytes)] = byte_sequence_arguments.as_slice() else {
            return Err(refuse("test tag configuration lost its group or tag"));
        };
        if !arguments.is_empty() || *result != terminal_psi::BoundaryMachineResult::Unit {
            return Err(refuse(
                "test tag configuration requires only a group and tag and must return to the Build",
            ));
        }
        let tag = std::str::from_utf8(bytes).map_err(|_| refuse("test tag must be UTF-8"))?;
        if tag.is_empty() || tag.contains('\0') {
            return Err(refuse("test tag must be nonempty and cannot contain NUL"));
        }
        let mut state = lock_state(&self.host.state).map_err(refuse)?;
        let Some(ActivationSelection::TestGroup(group)) = state.executed.get_mut(registration)
        else {
            return Err(refuse("test tag configuration lost its registered group"));
        };
        if !group.tags.iter().any(|(existing, _)| &**existing == tag) {
            let storage = self
                .host
                .account
                .as_ref()
                .map(|account| account.reserve_storage(1, tag.len() as u64))
                .transpose()
                .map_err(|error| {
                    TerminalEffectRejection::new(format!("test tag storage: {error}"))
                })?;
            group
                .tags
                .try_reserve(1)
                .map_err(|_| refuse("cannot retain test tag"))?;
            let mut retained = String::new();
            retained
                .try_reserve_exact(tag.len())
                .map_err(|_| refuse("cannot retain test tag bytes"))?;
            retained.push_str(tag);
            group.tags.push((retained.into(), storage));
        }
        Ok(TerminalEffectResult::Unit)
    }

    pub(super) fn configure_test_engine(
        &mut self,
        registration: usize,
        effect: &TerminalEffect,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        use semantic_vocabulary::IntegerValue;
        let refuse = TerminalEffectRejection::new;
        let TerminalEffect::BoundaryCall {
            arguments,
            byte_sequence_arguments,
            result,
            ..
        } = effect
        else {
            return Err(refuse("test engine configuration requires a boundary call"));
        };
        let [target, engine, policy] = arguments.as_slice() else {
            return Err(refuse(
                "test engine configuration lost its target, engine or policy",
            ));
        };
        if byte_sequence_arguments.as_slice() != [None]
            || *result != terminal_psi::BoundaryMachineResult::Unit
        {
            return Err(refuse(
                "test engine configuration lost its group or unit result",
            ));
        }
        let number = |value: &TerminalScalarValue| match value {
            TerminalScalarValue::Integer {
                value: IntegerValue::Unsigned(value),
                ..
            } => u64::try_from(*value).map_err(|_| refuse("test engine selector is too large")),
            TerminalScalarValue::BooleanBits(_, _)
            | TerminalScalarValue::Integer { .. }
            | TerminalScalarValue::WideInteger { .. }
            | TerminalScalarValue::IeeeFloat(_)
            | TerminalScalarValue::Callable { .. }
            | TerminalScalarValue::HostAddress { .. }
            | TerminalScalarValue::UndeterminedNaN(_) => {
                Err(refuse("test engine selector must be an unsigned integer"))
            }
        };
        let (target, native, policy) =
            decode_test_engine_config(number(target)?, number(engine)?, number(policy)?)
                .map_err(refuse)?;
        let mut state = lock_state(&self.host.state).map_err(refuse)?;
        let Some(ActivationSelection::TestGroup(group)) = state.executed.get_mut(registration)
        else {
            return Err(refuse(
                "test engine configuration lost its registered group",
            ));
        };
        let target_code = target.code();
        let lookup = lookup_sorted_tail_first_by_key(&group.engines, &target_code, |(row, _)| {
            row.target.code()
        });
        let index = match lookup {
            Ok(index) => index,
            Err(index) => {
                let lease = self
                    .host
                    .account
                    .as_ref()
                    .map(|account| {
                        account.reserve_storage(1, std::mem::size_of::<TestTargetEngines>() as u64)
                    })
                    .transpose()
                    .map_err(|error| TerminalEffectRejection::new(error.to_string()))?;
                group
                    .engines
                    .try_reserve(1)
                    .map_err(|_| refuse("cannot retain test engine configuration"))?;
                let row = (
                    TestTargetEngines {
                        target,
                        selection: Default::default(),
                    },
                    lease,
                );
                if index == group.engines.len() {
                    group.engines.push(row);
                } else {
                    group.engines.insert(index, row);
                }
                index
            }
        };
        let selection = &mut group.engines[index].0.selection;
        if native {
            selection.native = policy;
        } else {
            selection.psi = policy;
        }
        Ok(TerminalEffectResult::Unit)
    }
}

fn lookup_sorted_tail_first_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    let Some(last) = slice.last() else {
        return Err(0);
    };
    let last_index = slice.len() - 1;
    match key(last).cmp(target) {
        std::cmp::Ordering::Less => return Err(slice.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match key(&slice[0]).cmp(target) {
        std::cmp::Ordering::Greater => Err(0),
        std::cmp::Ordering::Equal => Ok(0),
        std::cmp::Ordering::Less => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by_key(target, key) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::decode_test_engine_config;
    use semantic_vocabulary::source_selections::ProductTarget;
    use source_compiler::registered_tests::TestEnginePolicy;

    #[test]
    fn decode_test_engine_config_validates_target_engine_and_policy() {
        let target_code = ProductTarget::MacosArm64.code();
        assert_eq!(
            decode_test_engine_config(target_code, 0, 1),
            Ok((ProductTarget::MacosArm64, false, TestEnginePolicy::Required))
        );
        assert_eq!(
            decode_test_engine_config(target_code, 1, 2),
            Ok((ProductTarget::MacosArm64, true, TestEnginePolicy::Disabled))
        );
        assert!(decode_test_engine_config(u64::MAX, 0, 0).is_err());
        assert!(decode_test_engine_config(target_code, 2, 0).is_err());
        assert!(decode_test_engine_config(target_code, 0, 3).is_err());
    }
}
