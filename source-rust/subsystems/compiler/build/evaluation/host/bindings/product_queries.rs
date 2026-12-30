// Support module for `host::bindings` that handles `Build.declarations` product
// queries, activation suspension, and opaque description handle custody.

use super::{BindingState, TerminalBuildBindingHost, lock_state};
use build_model::accounting::EvaluationStorageLease;
use source_compiler::publication::{TerminalBuildQueryCall, TerminalBuildQueryOperation};
use source_compiler::representations::declaration_selection::DescribedProductEntry;
use source_compiler::representations::declaration_selection::DescribedProductProvider;
use source_compiler::representations::declaration_selection::DescribedProductSchema;
use std::sync::Arc;
use terminal_interpreter::{
    TerminalEffect, TerminalEffectRejection, TerminalEffectResult, TerminalStructuralValue,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildProductQuery {
    pub operation: TerminalBuildQueryOperation,
    pub occurrence: source_text::SourceSpan,
    pub path: Vec<u8>,
    pub slot: Option<Vec<u8>>,
    pub selecting_machine: Option<source_text::SourceSpan>,
    pub static_environment: Option<Arc<source_compiler::representations::declaration_selection::product_operands::ProductStaticEnvironment>>,
    pub selection: Option<
        Arc<source_compiler::representations::declaration_selection::ProductDeclarationRequest>,
    >,
}

#[derive(Debug, Clone)]
pub enum BuildProductDescription {
    Entry(DescribedProductEntry),
    Schema(DescribedProductSchema),
    Provider(DescribedProductProvider),
    Parameter(semantic_vocabulary::ParameterDescription),
    Field(semantic_vocabulary::FieldInfoDescription),
    Case(semantic_vocabulary::CaseInfoDescription),
}

pub(super) struct PendingQuery {
    request: Arc<BuildProductQuery>,
    answer: Option<BuildProductDescription>, // `None` while suspended; populated by coordinator via `answer_query`.
    _request_storage: Option<EvaluationStorageLease>,
    answer_storage: Option<EvaluationStorageLease>, // Transferred to `IssuedDescription` when the query completes.
}

pub(super) struct IssuedDescription {
    pub(super) value: TerminalStructuralValue, // Minted with a descending host marker identity matching its slot in `BindingState::descriptions`.
    description: BuildProductDescription,
    _storage: Option<EvaluationStorageLease>,
}

struct QueryArguments<'effect> {
    path: &'effect [u8],
    slot: Option<&'effect [u8]>,
}

impl QueryArguments<'_> {
    fn matches(&self, call: &TerminalBuildQueryCall, request: &BuildProductQuery) -> bool {
        request.operation == call.action
            && request.occurrence == call.occurrence
            && request.path == self.path
            && request.slot.as_deref() == self.slot
            && request.selecting_machine == call.selecting_machine
            && request.selection == call.request
            && request.static_environment == call.static_environment
    }
}

impl BindingState {
    pub(super) fn issued_description(
        &self,
        value: &TerminalStructuralValue,
    ) -> Option<&IssuedDescription> {
        let slot =
            crate::build_execution::host::descending_host_marker_position(value.opaque_identity)?;
        self.descriptions
            .get(slot)
            .filter(|description| &description.value == value)
    }

    pub(super) fn entry_description(
        &self,
        value: &TerminalStructuralValue,
    ) -> Result<DescribedProductEntry, TerminalEffectRejection> {
        let selected = self.issued_description(value);
        match selected.map(|selected| &selected.description) {
            Some(BuildProductDescription::Entry(entry)) => Ok(entry.clone()),
            _ => Err(TerminalEffectRejection::new(
                "root binding operand is not a compiler-issued product entry description",
            )),
        }
    }
}

impl TerminalBuildBindingHost {
    pub(crate) fn awaiting_query(&self) -> Result<Option<Arc<BuildProductQuery>>, String> {
        let state = lock_state(&self.state)?;
        Ok(state
            .query
            .as_ref()
            .filter(|query| query.answer.is_none())
            .map(|query| Arc::clone(&query.request)))
    }

    pub(crate) fn answer_query(
        &self,
        request: &BuildProductQuery,
        answer: BuildProductDescription,
    ) -> Result<(), String> {
        let mut state = lock_state(&self.state)?;
        let query = state
            .query
            .as_mut()
            .ok_or("Build has no pending Product query")?;
        if query.request.as_ref() != request || query.answer.is_some() {
            return Err("Product answer belongs to another query or was already installed".into());
        }
        if !answer_role_matches(request.operation, &answer) {
            return Err("Product answer has the wrong description role".into());
        }
        let payload = description_payload_bytes(&answer)
            .ok_or("Product description payload size overflowed")?;
        query.answer_storage = self
            .account
            .as_ref()
            .map(|account| account.reserve_storage(1, payload))
            .transpose()
            .map_err(|error| format!("Product description storage: {error}"))?;
        query.answer = Some(answer);
        Ok(())
    }

    pub(super) fn poll_query(
        &self,
        call: &TerminalBuildQueryCall,
        effect: &TerminalEffect,
    ) -> Result<bool, TerminalEffectRejection> {
        if matches!(
            call.action,
            TerminalBuildQueryOperation::SchemaPath | TerminalBuildQueryOperation::ProviderPath
        ) {
            return Ok(true);
        }
        let request = self.query_arguments(call, effect)?;
        let mut state = lock_state(&self.state).map_err(TerminalEffectRejection::new)?;
        if let Some(pending) = &state.query {
            if !request.matches(call, &pending.request) {
                return Err(TerminalEffectRejection::new(
                    "Build activation already awaits another Product query",
                ));
            }
            return Ok(pending.answer.is_some());
        }
        let payload = request
            .path
            .len()
            .checked_add(request.slot.map_or(0, <[u8]>::len))
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or_else(|| TerminalEffectRejection::new("Product query payload size overflowed"))?;
        let storage = self
            .account
            .as_ref()
            .map(|account| account.reserve_storage(1, payload))
            .transpose()
            .map_err(|error| {
                TerminalEffectRejection::new(format!("Product query storage: {error}"))
            })?;
        let copy = |bytes: &[u8]| {
            let mut owned = Vec::new();
            owned
                .try_reserve_exact(bytes.len())
                .map_err(|_| TerminalEffectRejection::new("cannot retain Product query bytes"))?;
            owned.extend_from_slice(bytes);
            Ok::<_, TerminalEffectRejection>(owned)
        };
        state.query = Some(PendingQuery {
            request: Arc::new(BuildProductQuery {
                operation: call.action,
                occurrence: call.occurrence,
                path: copy(request.path)?,
                slot: request.slot.map(copy).transpose()?,
                selecting_machine: call.selecting_machine,
                selection: call.request.clone(),
                static_environment: call.static_environment.clone(),
            }),
            answer: None,
            _request_storage: storage,
            answer_storage: None,
        });
        Ok(false)
    }

    pub(super) fn complete_query(
        &self,
        call: &TerminalBuildQueryCall,
        effect: &TerminalEffect,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        if matches!(
            call.action,
            TerminalBuildQueryOperation::SchemaPath | TerminalBuildQueryOperation::ProviderPath
        ) {
            return self.inspect_description(call.action, effect);
        }
        let refuse = TerminalEffectRejection::new;
        let request = self.query_arguments(call, effect)?;
        let TerminalEffect::BoundaryCall {
            result: terminal_psi::BoundaryMachineResult::Structural(result),
            ..
        } = effect
        else {
            return Err(refuse(
                "Product query result is not its structural description",
            ));
        };
        let mut state = lock_state(&self.state).map_err(refuse)?;
        let pending = state
            .query
            .take()
            .ok_or_else(|| refuse("Product query has no pending request"))?;
        if !request.matches(call, &pending.request) {
            return Err(refuse(
                "Product query completion belongs to another request",
            ));
        }
        let description = pending.answer.ok_or_else(|| {
            refuse("internal compiler error: Product query has no recorded answer")
        })?;
        if call.action.declaration_operation().is_some() {
            return description_contents(call, result.structural_type, description);
        }
        let identity = crate::build_execution::host::descending_host_marker_identity(
            u64::try_from(state.descriptions.len())
                .map_err(|_| refuse("Product description identity overflow"))?,
        )
        .ok_or_else(|| refuse("Product description identity space exhausted"))?;
        state
            .descriptions
            .try_reserve(1)
            .map_err(|_| refuse("cannot retain Product description"))?;
        let value = TerminalStructuralValue::minted(identity, result.structural_type, Vec::new());
        state.descriptions.push(IssuedDescription {
            value: value.clone(),
            description,
            _storage: pending.answer_storage,
        });
        Ok(TerminalEffectResult::Structural(value))
    }

    fn query_arguments<'effect>(
        &self,
        call: &'effect TerminalBuildQueryCall,
        effect: &'effect TerminalEffect,
    ) -> Result<QueryArguments<'effect>, TerminalEffectRejection> {
        let refuse = TerminalEffectRejection::new;
        let TerminalEffect::BoundaryCall {
            arguments,
            structural_arguments,
            byte_sequence_arguments,
            ..
        } = effect
        else {
            return Err(refuse("not a Product query effect"));
        };
        if let Some(expected) = call.action.declaration_operation() {
            let selected = call
                .request
                .as_ref()
                .ok_or_else(|| refuse("declaration query has no compiler-selected operand"))?;
            selected
                .validate_shape()
                .map_err(TerminalEffectRejection::new)?;
            if selected.operation != expected
                || call.selecting_machine.is_none()
                || call.result_shape.is_none()
                || !arguments.is_empty()
                || !structural_arguments.is_empty()
                || !byte_sequence_arguments.is_empty()
            {
                return Err(refuse(
                    "declaration query changed its selected role or argument roster",
                ));
            }
            let [operand] = selected.operands.as_ref() else {
                return Err(refuse("declaration query has no exact operand"));
            };
            return Ok(QueryArguments {
                path: operand.path.as_bytes(),
                slot: None,
            });
        }
        if call.request.is_some() || call.selecting_machine.is_some() || call.result_shape.is_some()
        {
            return Err(refuse(
                "value query carries another operation's designated operands",
            ));
        }
        if !arguments.is_empty()
            || structural_arguments.first() != self.declarations_facet.as_ref()
            || self.declarations_facet.is_none()
            || byte_sequence_arguments.first() != Some(&None)
        {
            return Err(refuse(
                "product selection requires the compiler-issued Build.declarations facet",
            ));
        }
        let arity = match call.action {
            TerminalBuildQueryOperation::Entry => 3,
            TerminalBuildQueryOperation::Schema | TerminalBuildQueryOperation::Provider => 2,
            TerminalBuildQueryOperation::Parameter
            | TerminalBuildQueryOperation::Field
            | TerminalBuildQueryOperation::Case => {
                unreachable!("designated queries returned above")
            }
            TerminalBuildQueryOperation::SchemaPath | TerminalBuildQueryOperation::ProviderPath => {
                return Err(refuse("description inspection is not a source query"));
            }
        };
        if structural_arguments.len() != arity || byte_sequence_arguments.len() != arity {
            return Err(refuse("Product query has an invalid argument roster"));
        }
        let bytes = |position| {
            byte_sequence_arguments
                .get(position)
                .and_then(Option::as_ref)
                .ok_or_else(|| refuse("Product query lost an evaluated byte argument"))
        };
        Ok(QueryArguments {
            path: bytes(1)?,
            slot: if arity == 3 { Some(bytes(2)?) } else { None },
        })
    }

    fn inspect_description(
        &self,
        action: TerminalBuildQueryOperation,
        effect: &TerminalEffect,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let refuse = TerminalEffectRejection::new;
        let TerminalEffect::BoundaryCall {
            arguments,
            structural_arguments,
            byte_sequence_arguments,
            ..
        } = effect
        else {
            return Err(refuse("not a description inspection effect"));
        };
        let [value] = structural_arguments.as_slice() else {
            return Err(refuse(
                "description inspection requires one explicit description",
            ));
        };
        if !arguments.is_empty() || byte_sequence_arguments.as_slice() != [None] {
            return Err(refuse(
                "description inspection has an invalid argument roster",
            ));
        }
        let state = lock_state(&self.state).map_err(refuse)?;
        let issued = state.issued_description(value);
        let path = match (action, issued.map(|issued| &issued.description)) {
            (
                TerminalBuildQueryOperation::SchemaPath,
                Some(BuildProductDescription::Schema(schema)),
            ) => &schema.canonical_path,
            (
                TerminalBuildQueryOperation::ProviderPath,
                Some(BuildProductDescription::Provider(provider)),
            ) => &provider.canonical_path,
            (TerminalBuildQueryOperation::SchemaPath, _) => {
                return Err(refuse(
                    "product-schema path access requires a compiler-issued ProductTypeSchema",
                ));
            }
            _ => {
                return Err(refuse(
                    "product-provider path access requires a compiler-issued ProductProviderRef",
                ));
            }
        };
        terminal_interpreter::TerminalByteSequenceValue::copy(
            path.as_bytes(),
            self.account.as_ref(),
        )
        .map(TerminalEffectResult::ByteSequence)
        .map_err(|error| TerminalEffectRejection::new(format!("description path storage: {error}")))
    }
}

fn answer_role_matches(
    operation: TerminalBuildQueryOperation,
    answer: &BuildProductDescription,
) -> bool {
    matches!(
        (operation, answer),
        (
            TerminalBuildQueryOperation::Entry,
            BuildProductDescription::Entry(_)
        ) | (
            TerminalBuildQueryOperation::Schema,
            BuildProductDescription::Schema(_)
        ) | (
            TerminalBuildQueryOperation::Provider,
            BuildProductDescription::Provider(_)
        ) | (
            TerminalBuildQueryOperation::Parameter,
            BuildProductDescription::Parameter(_)
        ) | (
            TerminalBuildQueryOperation::Field,
            BuildProductDescription::Field(_)
        ) | (
            TerminalBuildQueryOperation::Case,
            BuildProductDescription::Case(_)
        )
    )
}

fn description_payload_bytes(answer: &BuildProductDescription) -> Option<u64> {
    let total = match answer {
        BuildProductDescription::Entry(entry) => {
            entry.machine_name.len().checked_add(entry.slot.len())
        }
        BuildProductDescription::Schema(schema) => Some(schema.canonical_path.len()),
        BuildProductDescription::Provider(provider) => Some(provider.canonical_path.len()),
        BuildProductDescription::Parameter(value) => value
            .requirement_identity
            .len()
            .checked_add(value.requirement_application.len())?
            .checked_add(value.parameter_identity.len())?
            .checked_add(value.qualified_type.len())?
            .checked_add(value.source_revision.len()),
        BuildProductDescription::Case(value) => value
            .member_identity
            .len()
            .checked_add(value.owner_identity.len())?
            .checked_add(value.owner_application.len())?
            .checked_add(value.name.len()),
        BuildProductDescription::Field(value) => value
            .member_identity
            .len()
            .checked_add(value.case_identity.len())?
            .checked_add(value.owner_identity.len())?
            .checked_add(value.owner_application.len())?
            .checked_add(value.name.len())?
            .checked_add(value.qualified_type.len())?
            .checked_add(value.source_revision.len()),
    }?;
    u64::try_from(total).ok()
}

fn description_contents(
    call: &TerminalBuildQueryCall,
    structural_type: semantic_vocabulary::StructuralTypeId,
    answer: BuildProductDescription,
) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment as Path, IntegerType, IntegerValue, ScalarType,
    };
    use source_compiler::publication::TerminalBuildValueShape;
    use terminal_interpreter::{
        TerminalAggregateValue, TerminalBoundaryStorageValue, TerminalScalarValue,
        TerminalStorageContents,
    };
    let refuse = TerminalEffectRejection::new;
    let expected_field_count = match &answer {
        BuildProductDescription::Parameter(_) => 6,
        BuildProductDescription::Case(_) => 7,
        BuildProductDescription::Field(_) => 11,
        BuildProductDescription::Entry(_)
        | BuildProductDescription::Schema(_)
        | BuildProductDescription::Provider(_) => {
            return Err(refuse("record query received another description role"));
        }
    };
    let Some(TerminalBuildValueShape::Record { fields }) = call.result_shape.as_deref() else {
        return Err(refuse("declaration query lost its checked record shape"));
    };
    if fields.len() != expected_field_count {
        return Err(refuse("declaration query has another result field roster"));
    }
    let word_type = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
        .expect("u64 is a supported carrier");
    let word_scalar = ScalarType::Integer(word_type);
    let bytes = |value: Vec<u8>| Some(TerminalStorageContents::Bytes(Arc::from(value)));
    let word = |value: u64| {
        Some(TerminalStorageContents::Scalar {
            value: TerminalScalarValue::Integer {
                scalar_type: word_type,
                value: IntegerValue::Unsigned(u128::from(value)),
            },
            stored_scalar: word_scalar,
        })
    };
    let boolean = |value: bool| {
        Some(TerminalStorageContents::Scalar {
            value: TerminalScalarValue::BooleanBits(value, semantic_vocabulary::BooleanWidth::BYTE),
            stored_scalar: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        })
    };
    let mut values = match answer {
        BuildProductDescription::Parameter(value) => vec![
            ("requirement_identity", bytes(value.requirement_identity)),
            (
                "requirement_application",
                bytes(value.requirement_application),
            ),
            ("parameter_identity", bytes(value.parameter_identity)),
            ("qualified_type", bytes(value.qualified_type)),
            ("declaration_position", word(value.declaration_position)),
            ("source_revision", bytes(value.source_revision)),
        ],
        BuildProductDescription::Case(value) => vec![
            ("member_identity", bytes(value.member_identity)),
            ("owner_identity", bytes(value.owner_identity)),
            ("owner_application", bytes(value.owner_application)),
            ("name", bytes(value.name)),
            ("declaration_position", word(value.declaration_position)),
            ("has_stable_number", boolean(value.has_stable_number)),
            ("stable_number", word(value.stable_number)),
        ],
        BuildProductDescription::Field(value) => vec![
            ("member_identity", bytes(value.member_identity)),
            ("case_identity", bytes(value.case_identity)),
            ("owner_identity", bytes(value.owner_identity)),
            ("owner_application", bytes(value.owner_application)),
            ("name", bytes(value.name)),
            ("qualified_type", bytes(value.qualified_type)),
            ("declaration_position", word(value.declaration_position)),
            ("has_stable_number", boolean(value.has_stable_number)),
            ("is_erased", boolean(value.is_erased)),
            ("stable_number", word(value.stable_number)),
            ("source_revision", bytes(value.source_revision)),
        ],
        BuildProductDescription::Entry(_)
        | BuildProductDescription::Schema(_)
        | BuildProductDescription::Provider(_) => unreachable!("checked description role above"),
    };
    let mut contents = Vec::with_capacity(fields.len());
    // All three description schemas have at most 11 fields, so a `u16` bitmask
    // tracks duplicate result fields without heap allocation.
    let mut used_mask: u16 = 0;
    for field in fields {
        let Some(index) = values
            .iter()
            .position(|(name, _)| *name == field.name.as_ref())
        else {
            return Err(refuse("declaration query has an unknown result field"));
        };
        let slot_bit = 1u16 << index;
        if (used_mask & slot_bit) != 0 {
            return Err(refuse("declaration query repeats a result field"));
        }
        used_mask |= slot_bit;
        let value = values[index]
            .1
            .take()
            .ok_or_else(|| refuse("declaration query repeats a result field"))?;
        let matches = match (field.shape.as_ref(), &value) {
            (TerminalBuildValueShape::Bytes, TerminalStorageContents::Bytes(_)) => true,
            (
                TerminalBuildValueShape::Scalar(expected),
                TerminalStorageContents::Scalar { stored_scalar, .. },
            ) => expected == stored_scalar,
            _ => false,
        };
        if !matches {
            return Err(refuse("declaration query changed its result field type"));
        }
        contents.push(TerminalBoundaryStorageValue {
            path: vec![Path::Field(field.id)],
            contents: value,
        });
    }
    Ok(TerminalEffectResult::Aggregate(TerminalAggregateValue {
        structural_type,
        result_case: None,
        fields: contents,
    }))
}

#[cfg(test)]
mod tests {
    use super::{BuildProductDescription, answer_role_matches, description_payload_bytes};
    use semantic_vocabulary::ParameterDescription;
    use source_compiler::publication::TerminalBuildQueryOperation;

    #[test]
    fn answer_role_and_payload_bytes_match_description_kind() {
        let parameter = BuildProductDescription::Parameter(ParameterDescription {
            requirement_identity: b"req".to_vec(),
            requirement_application: b"app".to_vec(),
            parameter_identity: b"param".to_vec(),
            qualified_type: b"u64".to_vec(),
            declaration_position: 2,
            source_revision: b"v1".to_vec(),
        });
        assert!(answer_role_matches(
            TerminalBuildQueryOperation::Parameter,
            &parameter
        ));
        assert!(!answer_role_matches(
            TerminalBuildQueryOperation::Provider,
            &parameter
        ));
        assert_eq!(description_payload_bytes(&parameter), Some(16));
    }

    #[test]
    fn issued_description_resolves_descending_marker_slots_and_rejects_mismatches() {
        use super::{BindingState, IssuedDescription};
        use semantic_vocabulary::StructuralTypeId;
        use terminal_interpreter::TerminalStructuralValue;

        let first_parameter_type = StructuralTypeId::new(1).expect("non-zero");
        let second_parameter_type = StructuralTypeId::new(2).expect("non-zero");
        let first_parameter_marker =
            crate::build_execution::host::descending_host_marker_identity(0).unwrap();
        let second_parameter_marker =
            crate::build_execution::host::descending_host_marker_identity(1).unwrap();
        let first_parameter_value = TerminalStructuralValue::minted(
            first_parameter_marker,
            first_parameter_type,
            Vec::new(),
        );
        let second_parameter_value = TerminalStructuralValue::minted(
            second_parameter_marker,
            second_parameter_type,
            Vec::new(),
        );
        let first_parameter_description =
            BuildProductDescription::Parameter(ParameterDescription {
                requirement_identity: b"r0".to_vec(),
                requirement_application: b"a0".to_vec(),
                parameter_identity: b"p0".to_vec(),
                qualified_type: b"u8".to_vec(),
                declaration_position: 0,
                source_revision: b"v0".to_vec(),
            });
        let second_parameter_description =
            BuildProductDescription::Parameter(ParameterDescription {
                requirement_identity: b"r1".to_vec(),
                requirement_application: b"a1".to_vec(),
                parameter_identity: b"p1".to_vec(),
                qualified_type: b"u16".to_vec(),
                declaration_position: 1,
                source_revision: b"v1".to_vec(),
            });
        let state = BindingState {
            descriptions: vec![
                IssuedDescription {
                    value: first_parameter_value.clone(),
                    description: first_parameter_description,
                    _storage: None,
                },
                IssuedDescription {
                    value: second_parameter_value.clone(),
                    description: second_parameter_description,
                    _storage: None,
                },
            ],
            ..BindingState::default()
        };

        assert_eq!(
            state
                .issued_description(&first_parameter_value)
                .map(|issued_description| &issued_description.value),
            Some(&first_parameter_value)
        );
        assert_eq!(
            state
                .issued_description(&second_parameter_value)
                .map(|issued_description| &issued_description.value),
            Some(&second_parameter_value)
        );
        let wrong_type = TerminalStructuralValue::minted(
            first_parameter_marker,
            second_parameter_type,
            Vec::new(),
        );
        assert!(state.issued_description(&wrong_type).is_none());
        let out_of_bounds = TerminalStructuralValue::minted(
            second_parameter_marker - 1,
            first_parameter_type,
            Vec::new(),
        );
        assert!(state.issued_description(&out_of_bounds).is_none());
        let fabricated = TerminalStructuralValue::minted(0, first_parameter_type, Vec::new());
        assert!(state.issued_description(&fabricated).is_none());
    }
}
