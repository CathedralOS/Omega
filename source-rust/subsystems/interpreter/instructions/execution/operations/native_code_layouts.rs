// Materializes a native code layout record (entry address plus an immutable view of `(base, length)` region records) from `TerminalNativeCodeLayoutEnvironment`.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalScalarValue,
    TerminalStructuralValue,
};
use crate::engine::execution::TerminalExecution;
use crate::storage::element_views::{ElementView, immutable_sequence::ImmutableStructuralSequence};
use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
use crate::storage::record::storage::ConstructorStorage;
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, MachineId, ScalarType};
use terminal_psi::{
    Operation, StructuralAccess, StructuralFieldType, StructuralMultiplicity,
    StructuralPathSegment, StructuralTypeShape,
};

fn number(integer: IntegerType, value: u64) -> Result<TerminalScalarValue, TerminalInterpretError> {
    let value = IntegerValue::Unsigned(u128::from(value));
    if !integer.admits(value) {
        return Err(malformed());
    }
    Ok(TerminalScalarValue::Integer {
        scalar_type: integer,
        value,
    })
}

impl TerminalExecution<'_> {
    pub(crate) fn execute_native_code_layout(
        &mut self,
        operation: &Operation,
        machine: MachineId,
    ) -> Result<(), TerminalInterpretError> {
        let environment = self.native_code_layouts.clone().ok_or(
            TerminalInterpretError::UnsupportedCapability(
                crate::TerminalUnsupportedCapability::NativeCodeLayout { machine },
            ),
        )?;
        let layout =
            environment
                .layout(machine)
                .ok_or(TerminalInterpretError::UnsupportedCapability(
                    crate::TerminalUnsupportedCapability::NativeCodeLayout { machine },
                ))?;
        let result = operation.result.structural().ok_or(malformed())?;
        if !matches!(
            result.multiplicity,
            StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
        ) || !result.claims.is_empty()
            || !result.qualifications.is_empty()
            || !result.projected_qualifications.is_empty()
            || !result.qualification_establishments.is_empty()
            || self.structural_values.contains_key(&result.place)
            || self.scalar_array_values.contains_key(&result.place)
            || self.live_affine_discard_at(result.place).is_some()
        {
            return Err(malformed());
        }
        let StructuralTypeShape::Record { fields, .. } =
            &self.structural_declaration(result.structural_type)?.shape
        else {
            return Err(malformed());
        };
        let [entry, regions] = fields.as_slice() else {
            return Err(malformed());
        };
        if entry.relevance.is_erased() || regions.relevance.is_erased() {
            return Err(malformed());
        }
        let StructuralFieldType::Scalar(ScalarType::Integer(entry_type)) = entry.field_type else {
            return Err(malformed());
        };
        if !entry_type.is_address() {
            return Err(malformed());
        }
        let StructuralFieldType::Structural(view_type) = regions.field_type else {
            return Err(malformed());
        };
        let entry_field = entry.id;
        let regions_identity = regions.identity;
        let StructuralTypeShape::ElementView { element, access } =
            self.structural_declaration(view_type)?.shape
        else {
            return Err(malformed());
        };
        if access.is_some_and(|access| access != StructuralAccess::SharedBorrow) {
            return Err(malformed());
        }
        let element_type = element;
        let StructuralTypeShape::Record { fields, .. } =
            &self.structural_declaration(element_type)?.shape
        else {
            return Err(malformed());
        };
        let [base, length] = fields.as_slice() else {
            return Err(malformed());
        };
        if base.relevance.is_erased() || length.relevance.is_erased() {
            return Err(malformed());
        }
        let StructuralFieldType::Scalar(ScalarType::Integer(base_type)) = base.field_type else {
            return Err(malformed());
        };
        let StructuralFieldType::Scalar(ScalarType::Integer(length_type)) = length.field_type
        else {
            return Err(malformed());
        };
        if !base_type.is_address()
            || length_type.is_address()
            || length_type.sign() != IntegerSign::Unsigned
            || length_type.bits() != Some(64)
        {
            return Err(malformed());
        }
        let base_field = base.id;
        let length_field = length.id;
        // Stage identities, scalar fields, the element view, and the result row
        // before publishing so an identity, value-range, or storage-budget failure
        // leaves no partial layout record.
        let mut identity_cursor = self.local_structural_identities.cursor();
        let value = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut identity_cursor)?,
            result.structural_type,
            Vec::new(),
        );
        let root = StructuralRuntimePlace::from(&value);
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        storage.stage_scalar_endpoint(
            &PrimitiveStorageEndpoint::ScalarField(StructuralScalarRuntimeField::member(
                root,
                entry_field,
            )),
            number(entry_type, layout.entry)?,
        )?;
        let account = self.account.clone();
        let elements =
            ImmutableStructuralSequence::from_values(
                layout.regions.len(),
                layout.regions.iter().map(|region| {
                    let element = TerminalStructuralValue::minted(
                        self.local_structural_identities
                            .allocate_staged(&mut identity_cursor)?,
                        element_type,
                        Vec::new(),
                    );
                    let element_root = StructuralRuntimePlace::from(&element);
                    storage.stage_scalar_endpoint(
                        &PrimitiveStorageEndpoint::ScalarField(
                            StructuralScalarRuntimeField::member(element_root.clone(), base_field),
                        ),
                        number(base_type, region.base)?,
                    )?;
                    storage.stage_scalar_endpoint(
                        &PrimitiveStorageEndpoint::ScalarField(
                            StructuralScalarRuntimeField::member(element_root, length_field),
                        ),
                        number(length_type, region.length)?,
                    )?;
                    Ok(element)
                }),
                account.as_ref(),
            )?;
        let mut descriptor = value.clone();
        descriptor.structural_type = view_type;
        descriptor
            .path
            .push(StructuralPathSegment::Field(regions_identity));
        let descriptor_place = StructuralRuntimePlace::from(&descriptor);
        let view = ElementView::immutable_sequence(elements, descriptor, result.place);
        storage.stage_element_view(descriptor_place, view)?;
        let mut value_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
            self.local_account.as_ref(),
            [(result.place, value)],
        )?;
        self.structural_values.validate_append(&value_row)?;
        storage.publish(self)?;
        self.structural_values.append(&mut value_row)?;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        self.track_affine_result(result);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use crate::boundary::errors::TerminalInterpretError;
    use crate::boundary::native_code_layouts::{
        TerminalNativeCodeLayout, TerminalNativeCodeLayoutEnvironment, TerminalNativeCodeRegion,
    };
    use crate::engine::calls::frames::tests::empty_program;
    use crate::engine::execution::TerminalExecution;
    use build_model::accounting::BuildEvaluationSponsor;
    use build_model::contracts::{
        BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity,
        TerminalStorageScheduleIdentity,
    };
    use semantic_vocabulary::{
        IntegerSign, IntegerType, MachineId, OperationId, PlaceId, ScalarType, StructuralFieldId,
        StructuralPlaceKind, StructuralTypeId,
    };
    use std::sync::Arc;
    use terminal_psi::{
        BindingRelevance, Operation, OperationKind, OperationResult, StructuralAccess,
        StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralOperationResult, StructuralPlaceDeclaration, StructuralRecordStorage,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };

    struct LayoutShapeConfig {
        entry_type: IntegerType,
        base_type: IntegerType,
        length_type: IntegerType,
        view_access: Option<StructuralAccess>,
        entry_erased: bool,
        length_erased: bool,
    }

    impl Default for LayoutShapeConfig {
        fn default() -> Self {
            Self {
                entry_type: IntegerType::address(64).unwrap(),
                base_type: IntegerType::address(64).unwrap(),
                length_type: IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                view_access: Some(StructuralAccess::SharedBorrow),
                entry_erased: false,
                length_erased: false,
            }
        }
    }

    fn build_execution(
        config: LayoutShapeConfig,
        layout: TerminalNativeCodeLayout,
        cell_limit: u64,
    ) -> (
        BuildEvaluationSponsor,
        TerminalExecution<'static>,
        Operation,
    ) {
        let measurement = EvaluationMeasurementIdentity::TerminalPsi {
            work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
            storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
        };
        let sponsor = BuildEvaluationSponsor::new_with_measurement(
            BuildEvaluationSponsorLimits::new(100, 8, 2, 2, cell_limit, 100, 100, 100).unwrap(),
            measurement,
        )
        .unwrap();
        let account = sponsor.begin_invocation(measurement, 100).unwrap();

        let region_type = StructuralTypeId::new(1).unwrap();
        let view_type = StructuralTypeId::new(2).unwrap();
        let layout_type = StructuralTypeId::new(3).unwrap();
        let destination_place = PlaceId::new(1).unwrap();
        let op_id = OperationId::new(1).unwrap();
        let target_machine = layout.machine;

        let mut program = empty_program();
        let identity = program.identity.semantic();
        let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
        let make_field = |id, field_type, erased| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            relevance: if erased {
                BindingRelevance::Erased
            } else {
                BindingRelevance::Relevant
            },
            field_type,
            storage: None,
        };
        let make_type = |id, shape| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id,
            identity: TerminalIdentityIndex(id.get() as u32),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        };
        module.types.structural_types.push(make_type(
            region_type,
            StructuralTypeShape::Record {
                fields: vec![
                    make_field(
                        1,
                        StructuralFieldType::Scalar(ScalarType::Integer(config.base_type)),
                        false,
                    ),
                    make_field(
                        2,
                        StructuralFieldType::Scalar(ScalarType::Integer(config.length_type)),
                        config.length_erased,
                    ),
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ));
        module.types.structural_types.push(make_type(
            view_type,
            StructuralTypeShape::ElementView {
                element: region_type,
                access: config.view_access,
            },
        ));
        module.types.structural_types.push(make_type(
            layout_type,
            StructuralTypeShape::Record {
                fields: vec![
                    make_field(
                        3,
                        StructuralFieldType::Scalar(ScalarType::Integer(config.entry_type)),
                        config.entry_erased,
                    ),
                    make_field(4, StructuralFieldType::Structural(view_type), false),
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ));
        module.machines[0]
            .structural_places
            .push(StructuralPlaceDeclaration {
                id: destination_place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: op_id,
                    structural_type: layout_type,
                },
            });

        let env = TerminalNativeCodeLayoutEnvironment::linked_image(
            identity,
            "aarch64-apple-darwin",
            [7; 32],
            vec![layout],
        )
        .unwrap();
        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            Some(account),
        )
        .unwrap();
        execution.native_code_layouts = Some(Arc::new(env));

        let operation = Operation::unsuspended(
            op_id,
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place: destination_place,
                structural_type: layout_type,
                multiplicity: StructuralMultiplicity::Affine,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            })),
            OperationKind::EstablishNativeCodeLayout {
                machine: target_machine,
            },
        );
        (sponsor, execution, operation)
    }

    fn sample_layout(entry: u64, base: u64, length: u64) -> TerminalNativeCodeLayout {
        TerminalNativeCodeLayout {
            machine: MachineId::new(1).unwrap(),
            entry,
            regions: vec![TerminalNativeCodeRegion { base, length }],
        }
    }

    #[test]
    fn execute_native_code_layout_validates_schema_range_and_rolls_back_atomically() {
        let machine = MachineId::new(1).unwrap();
        let valid = sample_layout(0x1010, 0x1000, 64);

        // Positive: canonical address/u64 shared-view layout succeeds.
        let (sponsor, mut execution, operation) =
            build_execution(LayoutShapeConfig::default(), valid.clone(), 64);
        let baseline = sponsor.live_storage_cells();
        execution
            .execute_native_code_layout(&operation, machine)
            .expect("valid native code layout succeeds");
        assert_eq!(execution.structural_scalar_fields.len(), 3);
        assert_eq!(execution.structural_element_view_fields.len(), 1);
        assert_eq!(execution.structural_values.len(), 1);
        let full_cells = sponsor.live_storage_cells();
        assert!(full_cells > baseline);

        // Negative 1: mutable element view authority is rejected.
        let (_, mut execution, operation) = build_execution(
            LayoutShapeConfig {
                view_access: Some(StructuralAccess::MutableBorrow),
                ..Default::default()
            },
            valid.clone(),
            64,
        );
        assert!(matches!(
            execution.execute_native_code_layout(&operation, machine),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));

        // Negative 2: non-address entry/base, non-u64 length, and erased fields are rejected.
        for bad_config in [
            LayoutShapeConfig {
                entry_type: IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                ..Default::default()
            },
            LayoutShapeConfig {
                base_type: IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                ..Default::default()
            },
            LayoutShapeConfig {
                length_type: IntegerType::new(IntegerSign::Signed, 64).unwrap(),
                ..Default::default()
            },
            LayoutShapeConfig {
                length_type: IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
                ..Default::default()
            },
            LayoutShapeConfig {
                length_type: IntegerType::address(64).unwrap(),
                ..Default::default()
            },
            LayoutShapeConfig {
                entry_erased: true,
                ..Default::default()
            },
            LayoutShapeConfig {
                length_erased: true,
                ..Default::default()
            },
        ] {
            let (_, mut execution, operation) = build_execution(bad_config, valid.clone(), 64);
            assert!(matches!(
                execution.execute_native_code_layout(&operation, machine),
                Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
            ));
        }

        // Negative 3: 64-bit address outside a 32-bit address field fails closed without mutating state.
        let wide_address = sample_layout(0x1_0000_0010, 0x1_0000_0000, 64);
        let (sponsor, mut execution, operation) = build_execution(
            LayoutShapeConfig {
                entry_type: IntegerType::address(32).unwrap(),
                base_type: IntegerType::address(32).unwrap(),
                ..Default::default()
            },
            wide_address,
            64,
        );
        let cursor_before = execution.local_structural_identities.cursor();
        assert!(matches!(
            execution.execute_native_code_layout(&operation, machine),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert!(execution.structural_scalar_fields.is_empty());
        assert!(execution.structural_element_view_fields.is_empty());
        assert!(execution.structural_values.is_empty());
        assert_eq!(
            execution.local_structural_identities.cursor(),
            cursor_before
        );
        assert_eq!(sponsor.live_storage_cells(), baseline);

        // Negative 4: storage budget exhaustion leaves no partial scalar/view rows or leaked identities.
        let (sponsor, mut execution, operation) =
            build_execution(LayoutShapeConfig::default(), valid, full_cells - 1);
        let cursor_before = execution.local_structural_identities.cursor();
        assert!(
            execution
                .execute_native_code_layout(&operation, machine)
                .is_err()
        );
        assert!(execution.structural_scalar_fields.is_empty());
        assert!(execution.structural_element_view_fields.is_empty());
        assert!(execution.structural_values.is_empty());
        assert!(execution.live_affine_frontier.is_empty());
        assert_eq!(
            execution.local_structural_identities.cursor(),
            cursor_before
        );
        assert_eq!(sponsor.live_storage_cells(), baseline);
    }
}
