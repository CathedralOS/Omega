// Support module for `host::filesystem` that admits checked filesystem sum
// result types, extracts `File.handle` operands, and constructs `Ok`/`Error`
// aggregate results.

use package_compilation::build_execution::BuildFileError;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Path, IntegerSign, IntegerType, IntegerValue, ScalarType,
    StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use source_compiler::publication::TerminalBuildFilesystemOperation as Operation;
use std::io::ErrorKind;
use terminal_interpreter::{
    TerminalAggregateValue, TerminalBoundaryStorageBuffer, TerminalBoundaryStorageValue,
    TerminalEffectResult, TerminalScalarValue, TerminalStorageContents, TerminalStructuralValue,
};
use terminal_psi::{
    StructuralCaseDeclaration, StructuralFieldType, StructuralTypeShape, TerminalModule,
};

#[derive(Clone, Copy)]
enum SuccessPath {
    Unit,
    WordField(StructuralFieldId),
    FileHandle {
        file_field: StructuralFieldId,
        handle_field: StructuralFieldId,
    },
}

#[derive(Clone, Copy)]
struct FileErrorCases {
    not_found: StructuralCaseId,
    already_exists: StructuralCaseId,
    invalid_input: StructuralCaseId,
    is_a_directory: StructuralCaseId,
    permission_denied: StructuralCaseId,
    would_block: StructuralCaseId,
    unsupported: StructuralCaseId,
    write_zero: StructuralCaseId,
    bad_descriptor: StructuralCaseId,
    other: StructuralCaseId,
}

impl FileErrorCases {
    fn for_error(&self, error: BuildFileError) -> StructuralCaseId {
        match error {
            BuildFileError::BadDescriptor => self.bad_descriptor,
            BuildFileError::Io(ErrorKind::NotFound) => self.not_found,
            BuildFileError::Io(ErrorKind::AlreadyExists) => self.already_exists,
            BuildFileError::Io(ErrorKind::InvalidInput) => self.invalid_input,
            BuildFileError::Io(ErrorKind::IsADirectory) => self.is_a_directory,
            BuildFileError::Io(ErrorKind::PermissionDenied) => self.permission_denied,
            BuildFileError::Io(ErrorKind::WouldBlock) => self.would_block,
            BuildFileError::Io(ErrorKind::Unsupported) => self.unsupported,
            BuildFileError::Io(ErrorKind::WriteZero) => self.write_zero,
            BuildFileError::Io(_) => self.other,
        }
    }
}

pub(super) struct FileResult {
    result: StructuralTypeId,
    ok: StructuralCaseId,
    success_path: SuccessPath,
    operand: Option<(StructuralTypeId, StructuralFieldId)>, // Present for `ReadFile`/`CloseFile` to extract `File.handle`.
    error: StructuralCaseId,
    kind: StructuralFieldId,
    error_cases: FileErrorCases,
}

fn sum_cases(
    module: &TerminalModule,
    structural_type: StructuralTypeId,
) -> Result<&[StructuralCaseDeclaration], String> {
    let row = terminal_psi::find_structural_type(&module.types.structural_types, structural_type)
        .ok_or("missing filesystem result type")?;
    let StructuralTypeShape::Sum { cases } = &row.shape else {
        return Err("filesystem result must be a sum".into());
    };
    Ok(cases.as_slice())
}

impl FileResult {
    // Resolve `Ok`, `Error`, `File.handle`, and all 10 `ErrorKind` case IDs once
    // during host construction so runtime dispatch only tags pre-validated IDs.
    pub(super) fn admit(
        module: &TerminalModule,
        result: StructuralTypeId,
        operation: Operation,
        boundary: &terminal_psi::BoundaryMachineDeclaration,
    ) -> Result<Self, String> {
        Self::admit_with_parameters(module, result, operation, &boundary.structural_parameters)
    }

    fn admit_with_parameters(
        module: &TerminalModule,
        result: StructuralTypeId,
        operation: Operation,
        structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
    ) -> Result<Self, String> {
        let result_cases = sum_cases(module, result)?;
        if result_cases.len() != 2 {
            return Err("filesystem result has an incompatible case declaration".into());
        }
        let mut ok_case = None;
        let mut error_case = None;
        for candidate in result_cases {
            match module.identities.text(candidate.identity) {
                Some("Ok") if ok_case.is_none() => ok_case = Some(candidate),
                Some("Error") if error_case.is_none() => error_case = Some(candidate),
                _ => {
                    return Err("filesystem result has an incompatible case declaration".into());
                }
            }
        }
        let ok = ok_case.ok_or_else(|| String::from("missing filesystem result case Ok"))?;
        let error =
            error_case.ok_or_else(|| String::from("missing filesystem result case Error"))?;
        let file_handle = |ty| {
            let row = terminal_psi::find_structural_type(&module.types.structural_types, ty)?;
            let StructuralTypeShape::Record { fields, .. } = &row.shape else {
                return None;
            };
            let [field] = fields.as_slice() else {
                return None;
            };
            (module.identities.text(field.identity) == Some("handle")
                && field.field_type == word_field())
            .then_some(field.id)
        };
        let success_path = match (operation, ok.fields.as_slice()) {
            (Operation::ReadFile | Operation::ReadAll | Operation::MemoryRead, [count])
                if count.field_type == word_field() =>
            {
                SuccessPath::WordField(count.id)
            }
            (Operation::OpenFile, [file]) => {
                let StructuralFieldType::Structural(ty) = file.field_type else {
                    return Err("OpenResult::Ok requires a File".into());
                };
                let handle = file_handle(ty).ok_or("File requires its checked u64 handle")?;
                SuccessPath::FileHandle {
                    file_field: file.id,
                    handle_field: handle,
                }
            }
            (
                Operation::WriteAll
                | Operation::CreateDirectory
                | Operation::CloseFile
                | Operation::MemoryWrite,
                [],
            ) => SuccessPath::Unit,
            _ => return Err("filesystem result has the wrong success payload".into()),
        };
        let operand = if matches!(operation, Operation::ReadFile | Operation::CloseFile) {
            let parameter = structural_parameters
                .iter()
                .find(|parameter| {
                    parameter.position == 0
                        && parameter.access == terminal_psi::StructuralAccess::Owned
                })
                .ok_or("missing checked File operand")?;
            Some((
                parameter.structural_type,
                file_handle(parameter.structural_type).ok_or("invalid File operand declaration")?,
            ))
        } else {
            None
        };
        let [kind] = error.fields.as_slice() else {
            return Err("filesystem result must carry an error kind".into());
        };
        let StructuralFieldType::Structural(kind_type) = kind.field_type else {
            return Err("filesystem error lost its ErrorKind".into());
        };
        let kind_cases = sum_cases(module, kind_type)?;
        let mut found_cases: [Option<StructuralCaseId>; 10] = [None; 10];
        for candidate in kind_cases {
            if !candidate.fields.is_empty() {
                return Err("filesystem ErrorKind cases must not carry fields".into());
            }
            let Some(name) = module.identities.text(candidate.identity) else {
                return Err("filesystem ErrorKind has an unnamed case".into());
            };
            let slot_index = match name {
                "NotFound" => 0,
                "AlreadyExists" => 1,
                "InvalidInput" => 2,
                "IsADirectory" => 3,
                "PermissionDenied" => 4,
                "WouldBlock" => 5,
                "Unsupported" => 6,
                "WriteZero" => 7,
                "BadDescriptor" => 8,
                "Other" => 9,
                _ => continue,
            };
            if found_cases[slot_index].is_some() {
                return Err("filesystem ErrorKind has duplicate cases".into());
            }
            found_cases[slot_index] = Some(candidate.id);
        }
        const CASE_NAMES: [&str; 10] = [
            "NotFound",
            "AlreadyExists",
            "InvalidInput",
            "IsADirectory",
            "PermissionDenied",
            "WouldBlock",
            "Unsupported",
            "WriteZero",
            "BadDescriptor",
            "Other",
        ];
        for (slot_index, case_name) in CASE_NAMES.iter().enumerate() {
            if found_cases[slot_index].is_none() {
                return Err(format!("missing filesystem result case {case_name}"));
            }
        }
        let error_cases = FileErrorCases {
            not_found: found_cases[0].unwrap(),
            already_exists: found_cases[1].unwrap(),
            invalid_input: found_cases[2].unwrap(),
            is_a_directory: found_cases[3].unwrap(),
            permission_denied: found_cases[4].unwrap(),
            would_block: found_cases[5].unwrap(),
            unsupported: found_cases[6].unwrap(),
            write_zero: found_cases[7].unwrap(),
            bad_descriptor: found_cases[8].unwrap(),
            other: found_cases[9].unwrap(),
        };
        Ok(Self {
            result,
            ok: ok.id,
            success_path,
            operand,
            error: error.id,
            kind: kind.id,
            error_cases,
        })
    }

    pub(super) fn needs_file(&self) -> bool {
        self.operand.is_some()
    }

    pub(super) fn handle(
        &self,
        values: &[TerminalStructuralValue],
        buffers: &[TerminalBoundaryStorageBuffer],
    ) -> Result<u64, String> {
        let (value_type, field) = self.operand.ok_or("filesystem call has no File operand")?;
        let [TerminalBoundaryStorageBuffer::Structural(buffer)] = buffers else {
            return Err("missing File storage operand".into());
        };
        if values.first().map(|value| value.structural_type) != Some(value_type)
            || buffer.argument_index() != 0
            || buffer.structural_type() != value_type
            || buffer.access() != terminal_psi::StructuralAccess::Owned
        {
            return Err("filesystem operand differs from its checked File".into());
        }
        let [stored] = buffer.values() else {
            return Err("invalid File contents".into());
        };
        let TerminalStorageContents::Scalar {
            value:
                TerminalScalarValue::Integer {
                    value: IntegerValue::Unsigned(value),
                    scalar_type,
                },
            stored_scalar,
        } = &stored.contents
        else {
            return Err("File.handle has no integer contents".into());
        };
        if stored.path != [Path::Field(field)]
            || *stored_scalar != ScalarType::Integer(word())
            || *scalar_type != word()
        {
            return Err("invalid File.handle projection".into());
        }
        u64::try_from(*value).map_err(|_| "File.handle exceeds u64".into())
    }

    pub(super) fn finish(
        &self,
        result: Result<Option<u64>, BuildFileError>,
    ) -> Result<TerminalEffectResult, String> {
        let value = match (result, self.success_path) {
            (Ok(None), SuccessPath::Unit) => {
                TerminalAggregateValue::from_scalars(self.result, Some(self.ok), Vec::new())
            }
            (Ok(Some(count)), SuccessPath::WordField(field)) => {
                TerminalAggregateValue::from_scalars(
                    self.result,
                    Some(self.ok),
                    vec![(
                        vec![Path::Field(field)],
                        TerminalScalarValue::Integer {
                            scalar_type: word(),
                            value: IntegerValue::Unsigned(count.into()),
                        },
                    )],
                )
            }
            (
                Ok(Some(count)),
                SuccessPath::FileHandle {
                    file_field,
                    handle_field,
                },
            ) => TerminalAggregateValue::from_scalars(
                self.result,
                Some(self.ok),
                vec![(
                    vec![Path::Field(file_field), Path::Field(handle_field)],
                    TerminalScalarValue::Integer {
                        scalar_type: word(),
                        value: IntegerValue::Unsigned(count.into()),
                    },
                )],
            ),
            (Ok(_), _) => {
                return Err("filesystem success payload disagrees with its declaration".into());
            }
            (Err(error), _) => {
                let kind = self.error_cases.for_error(error);
                TerminalAggregateValue {
                    structural_type: self.result,
                    result_case: Some(self.error),
                    fields: vec![TerminalBoundaryStorageValue {
                        path: vec![Path::Field(self.kind)],
                        contents: TerminalStorageContents::Case(kind),
                    }],
                }
            }
        };
        Ok(TerminalEffectResult::Aggregate(value))
    }
}

fn word() -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is a supported carrier")
}

fn word_field() -> StructuralFieldType {
    StructuralFieldType::Scalar(ScalarType::Integer(word()))
}

#[cfg(test)]
mod tests {
    use super::{FileErrorCases, FileResult, SuccessPath};
    use package_compilation::build_execution::BuildFileError;
    use semantic_vocabulary::{StructuralCaseId, StructuralFieldId, StructuralTypeId};
    use std::io::ErrorKind;
    use terminal_interpreter::{TerminalEffectResult, TerminalStorageContents};

    fn case_id(raw: u64) -> StructuralCaseId {
        StructuralCaseId::new(raw).expect("non-zero case id")
    }

    fn field_id(raw: u64) -> StructuralFieldId {
        StructuralFieldId::new(raw).expect("non-zero field id")
    }

    fn type_id(raw: u64) -> StructuralTypeId {
        StructuralTypeId::new(raw).expect("non-zero type id")
    }

    fn sample_error_cases() -> FileErrorCases {
        FileErrorCases {
            not_found: case_id(10),
            already_exists: case_id(11),
            invalid_input: case_id(12),
            is_a_directory: case_id(13),
            permission_denied: case_id(14),
            would_block: case_id(15),
            unsupported: case_id(16),
            write_zero: case_id(17),
            bad_descriptor: case_id(18),
            other: case_id(19),
        }
    }

    #[test]
    fn file_error_cases_map_known_kinds_bad_descriptor_and_other() {
        let cases = sample_error_cases();
        assert_eq!(cases.for_error(BuildFileError::BadDescriptor), case_id(18));
        assert_eq!(
            cases.for_error(BuildFileError::Io(ErrorKind::NotFound)),
            case_id(10)
        );
        assert_eq!(
            cases.for_error(BuildFileError::Io(ErrorKind::WriteZero)),
            case_id(17)
        );
        assert_eq!(
            cases.for_error(BuildFileError::Io(ErrorKind::BrokenPipe)),
            case_id(19)
        );
    }

    #[test]
    fn file_result_finish_builds_expected_payloads() {
        let file_result = FileResult {
            result: type_id(1),
            ok: case_id(2),
            success_path: SuccessPath::FileHandle {
                file_field: field_id(3),
                handle_field: field_id(4),
            },
            operand: None,
            error: case_id(5),
            kind: field_id(6),
            error_cases: sample_error_cases(),
        };
        assert!(file_result.finish(Ok(None)).is_err());
        let ok = file_result
            .finish(Ok(Some(42)))
            .expect("valid handle payload");
        let TerminalEffectResult::Aggregate(aggregate) = ok else {
            panic!("expected aggregate result");
        };
        assert_eq!(aggregate.result_case, Some(case_id(2)));
        assert_eq!(aggregate.fields.len(), 1);
        assert_eq!(aggregate.fields[0].path.len(), 2);

        let error = file_result
            .finish(Err(BuildFileError::Io(ErrorKind::PermissionDenied)))
            .expect("valid error payload");
        let TerminalEffectResult::Aggregate(err_aggregate) = error else {
            panic!("expected aggregate error");
        };
        assert_eq!(err_aggregate.result_case, Some(case_id(5)));
        assert_eq!(
            err_aggregate.fields[0].contents,
            TerminalStorageContents::Case(case_id(14))
        );
    }

    #[test]
    fn file_result_admit_rejects_extra_cases_and_payloaded_error_kinds() {
        use super::{Operation, word_field};
        use terminal_psi::{
            BindingRelevance, StructuralCaseDeclaration, StructuralFieldDeclaration,
            StructuralFieldType, StructuralMultiplicity, StructuralTypeDeclaration,
            StructuralTypeShape, TerminalIdentityTableBuilder, TerminalModule,
        };

        fn build_module(
            extra_result_case: bool,
            duplicate_kind_case: bool,
            payload_on_kind: bool,
        ) -> (TerminalModule, StructuralTypeId) {
            let mut identities = TerminalIdentityTableBuilder::default();
            let result_ty = type_id(1);
            let kind_ty = type_id(2);
            let result_name = identities.intern("UnitResult");
            let kind_name = identities.intern("ErrorKind");
            let ok_name = identities.intern("Ok");
            let error_name = identities.intern("Error");
            let kind_field_name = identities.intern("kind");
            let extra_name = identities.intern("Extra");
            let broken_pipe_name = identities.intern("BrokenPipe");

            let mut kind_cases = Vec::new();
            for (index, name) in [
                "NotFound",
                "AlreadyExists",
                "InvalidInput",
                "IsADirectory",
                "PermissionDenied",
                "WouldBlock",
                "Unsupported",
                "WriteZero",
                "BadDescriptor",
                "Other",
            ]
            .into_iter()
            .enumerate()
            {
                let mut fields = Vec::new();
                if payload_on_kind && index == 0 {
                    fields.push(StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: field_id(99),
                        identity: extra_name,
                        relevance: BindingRelevance::Relevant,
                        field_type: word_field(),
                        storage: None,
                    });
                }
                kind_cases.push(StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: case_id((index + 10) as u64),
                    identity: identities.intern(name),
                    fields,
                });
            }
            // Extended unit cases such as `{system}/filesystem`'s `BrokenPipe` remain valid.
            kind_cases.push(StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: case_id(29),
                identity: broken_pipe_name,
                fields: Vec::new(),
            });
            if duplicate_kind_case {
                kind_cases.push(StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: case_id(30),
                    identity: identities.intern("NotFound"),
                    fields: Vec::new(),
                });
            }

            let mut result_cases = vec![
                StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: case_id(1),
                    identity: ok_name,
                    fields: Vec::new(),
                },
                StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: case_id(2),
                    identity: error_name,
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: field_id(1),
                        identity: kind_field_name,
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Structural(kind_ty),
                        storage: None,
                    }],
                },
            ];
            if extra_result_case {
                result_cases.push(StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: case_id(3),
                    identity: extra_name,
                    fields: Vec::new(),
                });
            }

            let mut module = TerminalModule::declarations();
            module.identities = identities.build();
            module
                .types
                .structural_types
                .push(StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: result_ty,
                    identity: result_name,
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: false,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::Sum {
                        cases: result_cases,
                    },
                    scalar_restriction: None,
                    requires: Vec::new(),
                });
            module
                .types
                .structural_types
                .push(StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: kind_ty,
                    identity: kind_name,
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: false,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::Sum { cases: kind_cases },
                    scalar_restriction: None,
                    requires: Vec::new(),
                });
            (module, result_ty)
        }

        let (valid, valid_ty) = build_module(false, false, false);
        assert!(
            FileResult::admit_with_parameters(&valid, valid_ty, Operation::WriteAll, &[]).is_ok()
        );
        let (extra_res, extra_res_ty) = build_module(true, false, false);
        assert!(
            FileResult::admit_with_parameters(&extra_res, extra_res_ty, Operation::WriteAll, &[])
                .is_err()
        );
        let (extra_kind, extra_kind_ty) = build_module(false, true, false);
        assert!(
            FileResult::admit_with_parameters(&extra_kind, extra_kind_ty, Operation::WriteAll, &[])
                .is_err()
        );
        let (payload_kind, payload_kind_ty) = build_module(false, false, true);
        assert!(
            FileResult::admit_with_parameters(
                &payload_kind,
                payload_kind_ty,
                Operation::WriteAll,
                &[]
            )
            .is_err()
        );
    }
}
