// Catalogs and validates Windows `kernel32.dll` and `ntdll.dll` filesystem
// entry contracts and their native calling plans before execution.

use super::super::super::native_provider::IntegerRecordField;
use super::super::super::{admit_exact_foreign_call, matches_c_library_symbol};
use super::super::{matches_parameters, scalar_matches};
use super::{Effect, Formal, TerminalRuntimeError};
use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::IntegerSign;
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{TerminalImportSignature, TerminalProgram};
use terminal_psi::{BoundaryMachineDeclaration, BoundaryMachineResult, StructuralAccess};

pub(super) struct Contract {
    pub effect: Effect,
    pub symbol: &'static [u8],
    #[cfg_attr(not(windows), allow(dead_code))]
    pub parameters: &'static [Formal],
}

fn matches_optional_result(
    program: &TerminalProgram,
    declaration: &BoundaryMachineDeclaration,
    expected: &[Formal],
    result: Option<Formal>,
    layouts: &[NativeBorrowedStorageLayout],
) -> bool {
    matches_parameters(program, declaration, expected, layouts)
        && match result {
            Some(expected_result) => matches!(
                declaration.result,
                BoundaryMachineResult::Scalar(value) if scalar_matches(value.scalar_type, expected_result)
            ),
            None => declaration.result.is_unit(),
        }
}

pub(super) fn select(
    program: &TerminalProgram,
    declaration: &BoundaryMachineDeclaration,
    binding: &NormalizedForeignCallBinding,
    layouts: &[NativeBorrowedStorageLayout],
    include_confined_helpers: bool,
) -> Result<Option<Contract>, TerminalRuntimeError> {
    use Formal::{ByteView, IntegerRecord, IntegerReference, Signed, Unsigned, UnsignedArray};
    use IntegerRecordField::{Array, ReferenceArray, ReferenceRecord, Scalar};
    use IntegerSign::{Signed as I, Unsigned as U};
    use StructuralAccess::{MutableBorrow, SharedBorrow};
    // A path is any borrowed WCHAR array: the import declares its own length,
    // and `Call::validate_path` requires the terminator inside that length
    // before the native call, so no domain on the caller's carrier is trusted.
    const PATH: Formal = Formal::UnsignedWindow {
        bits: 16,
        minimum: 1,
        access: StructuralAccess::SharedBorrow,
    };
    let rows: &[(&[u8], &[u8], &[Formal], Option<Formal>, Effect, bool)] = &[
        (
            b"kernel32.dll",
            b"CreateFileW",
            &[
                PATH,
                Unsigned(32),
                Unsigned(32),
                Unsigned(64),
                Unsigned(32),
                Unsigned(32),
                Unsigned(64),
            ],
            Some(Signed(64)),
            Effect::Acquire,
            false,
        ),
        (
            b"kernel32.dll",
            b"ReOpenFile",
            &[Signed(64), Unsigned(32), Unsigned(32), Unsigned(32)],
            Some(Signed(64)),
            Effect::Reopen,
            false,
        ),
        (
            b"ntdll.dll",
            b"NtQueryObject",
            &[
                Signed(64),
                Unsigned(32),
                IntegerRecord {
                    fields: &[
                        Scalar(U, 32),
                        Scalar(U, 32),
                        Scalar(U, 32),
                        Scalar(U, 32),
                        Array(U, 64, 5),
                    ],
                    access: MutableBorrow,
                },
                Unsigned(32),
                IntegerReference(U, 32, MutableBorrow),
            ],
            Some(Signed(32)),
            Effect::Use,
            false,
        ),
        (
            b"kernel32.dll",
            b"CloseHandle",
            &[Signed(64)],
            Some(Signed(32)),
            Effect::Close,
            false,
        ),
        (
            b"kernel32.dll",
            b"CloseHandle",
            &[Unsigned(64)],
            Some(Signed(32)),
            Effect::Close,
            false,
        ),
        (
            b"kernel32.dll",
            b"DuplicateHandle",
            &[
                Signed(64),
                Signed(64),
                Signed(64),
                IntegerReference(IntegerSign::Signed, 64, MutableBorrow),
                Unsigned(32),
                Signed(32),
                Unsigned(32),
            ],
            Some(Signed(32)),
            Effect::Duplicate,
            false,
        ),
        (
            b"kernel32.dll",
            b"WriteFile",
            &[
                Signed(64),
                ByteView(SharedBorrow),
                IntegerReference(IntegerSign::Unsigned, 32, MutableBorrow),
                Unsigned(64),
            ],
            Some(Signed(32)),
            Effect::Use,
            false,
        ),
        (
            b"ntdll.dll",
            b"NtQueryInformationFile",
            &[
                Signed(64),
                IntegerRecord {
                    fields: &[
                        IntegerRecordField::Scalar(IntegerSign::Signed, 64),
                        IntegerRecordField::Scalar(IntegerSign::Unsigned, 64),
                    ],
                    access: MutableBorrow,
                },
                IntegerReference(IntegerSign::Unsigned, 32, MutableBorrow),
                Unsigned(32),
                Unsigned(32),
            ],
            Some(Signed(32)),
            Effect::Use,
            false,
        ),
        (
            b"kernel32.dll",
            b"SetFileTime",
            &[
                Signed(64),
                Unsigned(64),
                UnsignedArray(2, 32, SharedBorrow),
                UnsignedArray(2, 32, SharedBorrow),
            ],
            Some(Signed(32)),
            Effect::Use,
            false,
        ),
        (
            b"kernel32.dll",
            b"GetFileTime",
            &[
                Signed(64),
                Unsigned(64),
                IntegerReference(IntegerSign::Unsigned, 64, MutableBorrow),
                IntegerReference(IntegerSign::Unsigned, 64, MutableBorrow),
            ],
            Some(Signed(32)),
            Effect::Use,
            false,
        ),
        (
            b"kernel32.dll",
            b"DeleteFileW",
            &[PATH],
            Some(Signed(32)),
            Effect::Path { count: 1 },
            false,
        ),
        (
            b"kernel32.dll",
            b"CreatePipe",
            &[
                IntegerReference(U, 64, MutableBorrow),
                IntegerReference(U, 64, MutableBorrow),
                Unsigned(64),
                Unsigned(32),
            ],
            Some(Signed(32)),
            Effect::Pipe,
            false,
        ),
        (
            b"kernel32.dll",
            b"GetFileType",
            &[Signed(64)],
            Some(Unsigned(32)),
            Effect::Use,
            false,
        ),
        (
            b"kernel32.dll",
            b"GetFileInformationByHandleEx",
            &[
                Signed(64),
                Unsigned(32),
                IntegerRecord {
                    fields: &[Scalar(U, 64), Array(U, 8, 1016)],
                    access: MutableBorrow,
                },
                Unsigned(32),
            ],
            Some(Signed(32)),
            Effect::Query {
                class: 14,
                bytes: 1024,
            },
            false,
        ),
        (
            b"kernel32.dll",
            b"GetFileInformationByHandleEx",
            &[
                Signed(64),
                Unsigned(32),
                IntegerRecord {
                    fields: &[
                        Scalar(U, 64),
                        Scalar(U, 64),
                        Scalar(U, 64),
                        Scalar(U, 64),
                        Scalar(U, 32),
                        Scalar(U, 32),
                    ],
                    access: MutableBorrow,
                },
                Unsigned(32),
            ],
            Some(Signed(32)),
            Effect::Query {
                class: 0,
                bytes: 40,
            },
            false,
        ),
        (
            b"kernel32.dll",
            b"GetFileInformationByHandleEx",
            &[
                Signed(64),
                Unsigned(32),
                IntegerRecord {
                    fields: &[
                        Scalar(I, 64),
                        Scalar(I, 64),
                        Scalar(U, 32),
                        Scalar(U, 8),
                        Scalar(U, 8),
                        Array(U, 8, 2),
                    ],
                    access: MutableBorrow,
                },
                Unsigned(32),
            ],
            Some(Signed(32)),
            Effect::Query {
                class: 1,
                bytes: 24,
            },
            false,
        ),
        (
            b"kernel32.dll",
            b"GetFileInformationByHandleEx",
            &[
                Signed(64),
                Unsigned(32),
                IntegerRecord {
                    fields: &[Scalar(U, 32), Scalar(U, 32)],
                    access: MutableBorrow,
                },
                Unsigned(32),
            ],
            Some(Signed(32)),
            Effect::Query { class: 9, bytes: 8 },
            false,
        ),
        (
            b"kernel32.dll",
            b"GetFileInformationByHandleEx",
            &[
                Signed(64),
                Unsigned(32),
                IntegerRecord {
                    fields: &[Scalar(U, 64), Scalar(U, 64), Scalar(U, 64)],
                    access: MutableBorrow,
                },
                Unsigned(32),
            ],
            Some(Signed(32)),
            Effect::Query {
                class: 18,
                bytes: 24,
            },
            false,
        ),
        (
            b"kernel32.dll",
            b"ReadFile",
            &[
                Signed(64),
                ByteView(MutableBorrow),
                IntegerReference(U, 32, MutableBorrow),
                Unsigned(64),
            ],
            Some(Signed(32)),
            Effect::Use,
            false,
        ),
        (
            b"kernel32.dll",
            b"SetFileInformationByHandle",
            &[
                Signed(64),
                Unsigned(32),
                IntegerRecord {
                    fields: &[
                        Scalar(U, 64),
                        Scalar(U, 64),
                        Scalar(U, 64),
                        Scalar(U, 64),
                        Scalar(U, 32),
                        Scalar(U, 32),
                    ],
                    access: SharedBorrow,
                },
                Unsigned(32),
            ],
            Some(Signed(32)),
            Effect::SetInformation {
                class: 0,
                bytes: 40,
            },
            false,
        ),
        (
            b"kernel32.dll",
            b"SetFileInformationByHandle",
            &[
                Signed(64),
                Unsigned(32),
                IntegerRecord {
                    fields: &[Scalar(I, 64)],
                    access: SharedBorrow,
                },
                Unsigned(32),
            ],
            Some(Signed(32)),
            Effect::SetInformation { class: 6, bytes: 8 },
            false,
        ),
        (
            b"kernel32.dll",
            b"SetFilePointerEx",
            &[
                Signed(64),
                Signed(64),
                IntegerReference(I, 64, MutableBorrow),
                Unsigned(32),
            ],
            Some(Signed(32)),
            Effect::Use,
            false,
        ),
        (
            b"kernel32.dll",
            b"CreateDirectoryW",
            &[PATH, Unsigned(64)],
            Some(Signed(32)),
            Effect::Path { count: 1 },
            false,
        ),
        (
            b"kernel32.dll",
            b"RemoveDirectoryW",
            &[PATH],
            Some(Signed(32)),
            Effect::Path { count: 1 },
            false,
        ),
        (
            b"kernel32.dll",
            b"FlushFileBuffers",
            &[Signed(64)],
            Some(Signed(32)),
            Effect::Use,
            false,
        ),
        (
            b"kernel32.dll",
            b"GetFinalPathNameByHandleW",
            &[
                Signed(64),
                Formal::UnsignedWindow {
                    bits: 16,
                    minimum: 1,
                    access: MutableBorrow,
                },
                Unsigned(32),
                Unsigned(32),
            ],
            Some(Unsigned(32)),
            Effect::Use,
            false,
        ),
        (
            b"kernel32.dll",
            b"SetFileAttributesW",
            &[PATH, Unsigned(32)],
            Some(Signed(32)),
            Effect::Path { count: 1 },
            false,
        ),
        (
            b"kernel32.dll",
            b"MoveFileExW",
            &[PATH, PATH, Unsigned(32)],
            Some(Signed(32)),
            Effect::Path { count: 2 },
            false,
        ),
        (
            b"ntdll.dll",
            b"NtQueryDirectoryFile",
            &[
                Signed(64),
                Unsigned(64),
                Unsigned(64),
                Unsigned(64),
                IntegerRecord {
                    fields: &[Scalar(I, 64), Scalar(U, 64)],
                    access: MutableBorrow,
                },
                IntegerRecord {
                    fields: &[Scalar(U, 64), Scalar(U, 32), Array(U, 16, 4096)],
                    access: MutableBorrow,
                },
                Unsigned(32),
                Unsigned(32),
                Unsigned(8),
                Unsigned(64),
                Unsigned(8),
            ],
            Some(Signed(32)),
            Effect::Directory {
                class: 12,
                bytes: 8208,
            },
            false,
        ),
        (
            b"ntdll.dll",
            b"NtQueryDirectoryFile",
            &[
                Signed(64),
                Unsigned(64),
                Unsigned(64),
                Unsigned(64),
                IntegerRecord {
                    fields: &[Scalar(I, 64), Scalar(U, 64)],
                    access: MutableBorrow,
                },
                IntegerRecord {
                    fields: &[
                        Scalar(U, 64),
                        Scalar(U, 64),
                        Scalar(U, 64),
                        Scalar(U, 64),
                        Scalar(U, 64),
                        Scalar(I, 64),
                        Scalar(I, 64),
                        Scalar(U, 32),
                        Scalar(U, 32),
                        Array(U, 16, 4096),
                    ],
                    access: MutableBorrow,
                },
                Unsigned(32),
                Unsigned(32),
                Unsigned(8),
                Unsigned(64),
                Unsigned(8),
            ],
            Some(Signed(32)),
            Effect::Directory {
                class: 1,
                bytes: 8256,
            },
            false,
        ),
        (
            b"ntdll.dll",
            b"NtOpenFile",
            &[
                IntegerReference(I, 64, MutableBorrow),
                Unsigned(32),
                IntegerRecord {
                    fields: &[
                        Scalar(U, 32),
                        Scalar(U, 32),
                        Scalar(I, 64),
                        ReferenceRecord(
                            &[
                                Scalar(U, 16),
                                Scalar(U, 16),
                                Scalar(U, 32),
                                ReferenceArray(U, 16, 4096, SharedBorrow),
                            ],
                            SharedBorrow,
                        ),
                        Scalar(U, 32),
                        Scalar(U, 32),
                        Scalar(U, 64),
                        Scalar(U, 64),
                    ],
                    access: SharedBorrow,
                },
                IntegerRecord {
                    fields: &[Scalar(I, 64), Scalar(U, 64)],
                    access: MutableBorrow,
                },
                Unsigned(32),
                Unsigned(32),
            ],
            Some(Signed(32)),
            Effect::OpenRelative,
            false,
        ),
        (
            b"kernel32.dll",
            b"SetFileInformationByHandle",
            &[
                Signed(64),
                Unsigned(32),
                IntegerRecord {
                    fields: &[Scalar(U, 8)],
                    access: SharedBorrow,
                },
                Unsigned(32),
            ],
            Some(Signed(32)),
            Effect::Disposition,
            false,
        ),
        // Confined mapped Windows filesystem companion imports used by system::filesystem.
        (
            b"kernel32.dll",
            b"GetLastError",
            &[],
            Some(Unsigned(32)),
            Effect::LastError,
            true,
        ),
        (
            b"kernel32.dll",
            b"SetLastError",
            &[Unsigned(32)],
            None,
            Effect::SetLastError,
            true,
        ),
        (
            b"kernel32.dll",
            b"GetCurrentProcess",
            &[],
            Some(Signed(64)),
            Effect::CurrentProcess,
            true,
        ),
        (
            b"ntdll.dll",
            b"RtlNtStatusToDosError",
            &[Signed(32)],
            Some(Unsigned(32)),
            Effect::NtStatusToDosError,
            true,
        ),
        (
            b"kernel32.dll",
            b"CreateHardLinkW",
            &[PATH, PATH, Unsigned(64)],
            Some(Signed(32)),
            Effect::HardLink,
            true,
        ),
        (
            b"kernel32.dll",
            b"WideCharToMultiByte",
            &[
                Unsigned(32),
                Unsigned(32),
                Formal::UnsignedWindow {
                    bits: 16,
                    minimum: 1,
                    access: SharedBorrow,
                },
                Signed(32),
                Formal::UnsignedWindow {
                    bits: 8,
                    minimum: 1,
                    access: MutableBorrow,
                },
                Signed(32),
                Unsigned(64),
                Unsigned(64),
            ],
            Some(Signed(32)),
            Effect::Utf8Convert,
            true,
        ),
        (
            b"kernel32.dll",
            b"LockFileEx",
            &[
                Signed(64),
                Unsigned(32),
                Unsigned(32),
                Unsigned(32),
                Unsigned(32),
                IntegerRecord {
                    fields: &[
                        Scalar(U, 64),
                        Scalar(U, 64),
                        Scalar(U, 32),
                        Scalar(U, 32),
                        Scalar(U, 64),
                    ],
                    access: MutableBorrow,
                },
            ],
            Some(Signed(32)),
            Effect::Lock,
            true,
        ),
        (
            b"kernel32.dll",
            b"UnlockFile",
            &[
                Signed(64),
                Unsigned(32),
                Unsigned(32),
                Unsigned(32),
                Unsigned(32),
            ],
            Some(Signed(32)),
            Effect::Unlock,
            true,
        ),
    ];
    // Both adapters check matching_windows_host before selecting a contract.
    let mut candidates = Vec::new();
    for &(library, symbol, parameters, result, effect, confined_only) in rows {
        if confined_only && !include_confined_helpers {
            continue;
        }
        if !matches_c_library_symbol(binding, symbol, &[], Some(library))? {
            continue;
        }
        candidates.push((symbol, parameters));
        if !matches_optional_result(program, declaration, parameters, result, layouts) {
            continue;
        }
        validate_entry(declaration, binding, parameters, result, symbol)?;
        // CreateEventW and other native providers return raw u64 handles. Only
        // signed guest handles belong to the filesystem translation table.
        if matches!((effect, parameters), (Effect::Close, [Unsigned(64)])) {
            return Ok(None);
        }
        let effect = if symbol == b"GetFinalPathNameByHandleW" {
            let output = declaration
                .structural_parameters
                .first()
                .and_then(|output| {
                    layouts
                        .iter()
                        .find(|layout| layout.structural_type == output.structural_type)
                })
                .ok_or_else(|| {
                    TerminalRuntimeError::missing(
                        "runtime-filesystem",
                        "final path query lost its admitted WCHAR output layout",
                    )
                })?;
            Effect::FinalPath {
                units: output.byte_size / 2,
            }
        } else {
            effect
        };
        return Ok(Some(Contract {
            effect,
            symbol,
            parameters,
        }));
    }
    if let Some((symbol, _)) = candidates.first() {
        return Err(TerminalRuntimeError::missing(
            "runtime-filesystem",
            format!(
                "Windows {} differs from its complete semantic/storage contracts {:?}",
                String::from_utf8_lossy(symbol),
                candidates
                    .iter()
                    .map(|(_, parameters)| parameters)
                    .collect::<Vec<_>>()
            ),
        ));
    }
    Ok(None)
}

fn validate_entry(
    declaration: &BoundaryMachineDeclaration,
    binding: &NormalizedForeignCallBinding,
    parameters: &[Formal],
    result: Option<Formal>,
    symbol: &[u8],
) -> Result<(), TerminalRuntimeError> {
    let shape = |formal: Formal| match formal {
        Formal::Signed(bits) | Formal::Unsigned(bits) => {
            ValueShape::integer(u32::from(bits / 8), bits / 8)
        }
        Formal::ByteView(_) => ValueShape::integer(16, 8),
        Formal::UnsignedArray(..)
        | Formal::UnsignedWindow { .. }
        | Formal::IntegerReference(..)
        | Formal::IntegerRecord { .. }
        | Formal::SignedRecordArray { .. } => ValueShape::integer(8, 8),
    };
    let target = binding
        .foreign_import_locator()
        .map(|locator| locator.target().native_target())
        .ok_or(TerminalRuntimeError::InvalidProvision(
            "Windows filesystem binding has no locator",
        ))?;
    let policy = CallingPolicy::native_for_target(target);
    let signature = CallSignature {
        parameters: parameters.iter().copied().map(shape).collect(),
        result: result.map(shape),
    };
    // `ReadFile`/`WriteFile` pass a 16-byte `ByteView` (pointer + length) across
    // the 2nd and 3rd C parameter registers, so we evaluate the 5-word C plan
    // and fold the 3rd word's register location into parameter 1 at offset +8.
    let mut expected = if matches!(symbol, b"ReadFile" | b"WriteFile") {
        let physical = CallSignature {
            parameters: vec![ValueShape::integer(8, 8); 5],
            result: signature.result,
        };
        let mut plan = evaluate_call_plan(policy, &physical);
        if let Ok(plan) = &mut plan {
            let count = plan.parameters.remove(2);
            plan.parameters[1].shape = ValueShape::integer(16, 8);
            plan.parameters[1]
                .locations
                .extend(count.locations.into_iter().map(|mut location| {
                    match &mut location {
                        calling_conventions::ValueLocation::Register {
                            value_byte_offset, ..
                        } => *value_byte_offset += 8,
                        calling_conventions::ValueLocation::Stack { .. }
                        | calling_conventions::ValueLocation::Indirect { .. } => {
                            unreachable!("Windows second and third words are registers")
                        }
                    }
                    location
                }));
        }
        plan
    } else {
        evaluate_call_plan(policy, &signature)
    }
    .map_err(|error| {
        TerminalRuntimeError::missing(
            "runtime-filesystem",
            format!("Windows entry geometry: {error}"),
        )
    })?;
    if matches!(symbol, b"ReadFile" | b"WriteFile") {
        expected.parameters[2].shape = ValueShape::integer(8, 8);
    }
    if binding.boundary_entry_plan.call != expected {
        return Err(TerminalRuntimeError::missing(
            "runtime-filesystem",
            format!(
                "Windows {} selected calling plan differs from its exact C word placement",
                String::from_utf8_lossy(symbol)
            ),
        ));
    }
    admit_exact_foreign_call(
        &TerminalImportSignature::from(declaration),
        declaration,
        binding,
        &signature,
    )
}

#[test]
fn windows_close_handle_distinguishes_native_and_guest_handles() {
    use semantic_vocabulary::{
        BoundaryMachineId, BoundaryRequirementKind,
        IntegerSign::{Signed, Unsigned},
        IntegerType, ScalarType,
    };
    use target::TargetProfile::{WindowsArm64, WindowsX64};
    use terminal_psi::{
        BoundaryCompletion, BoundaryDeclarationRole, BoundaryParameterKind,
        NominalDeclarationIdentity, TerminalModule,
    };

    let mut module = TerminalModule::declarations();
    let mut identities = module.identities.into_builder();
    let identity = identities.intern("Event::close");
    module.identities = identities.build();
    let closed = terminal_codec::ClosedTerminalModule::new(module).unwrap();
    let record =
        terminal_codec::build_identity_optimization_execution_record(closed.module()).unwrap();
    let artifact =
        terminal_codec::CanonicalTerminalArtifact::from_closed_parts(closed, record, None).unwrap();
    let program = TerminalProgram::retain(artifact.retain_code()).unwrap();
    let integer = |sign, bits| ScalarType::Integer(IntegerType::new(sign, bits).unwrap());

    for profile in [WindowsX64, WindowsArm64] {
        let mut declaration = BoundaryMachineDeclaration {
            id: BoundaryMachineId::new(1).unwrap(),
            declaration: None,
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Machine,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: false,
            identity,
            owner: NominalDeclarationIdentity::new(identity),
            attachment: None,
            parameter_order: vec![BoundaryParameterKind::Scalar],
            scalar_parameters: vec![integer(Unsigned, 64)],
            crash_routes: Vec::new(),
            structural_parameters: Vec::new(),
            result: BoundaryMachineResult::Scalar(integer(Signed, 32).into()),
            result_reference_regions: Vec::new(),
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        };
        let locator = target::normalize_foreign_locator(
            target::ForeignLocatorCandidate::PeByName {
                library: b"kernel32.dll".to_vec(),
                export: b"CloseHandle".to_vec(),
            },
            profile,
        )
        .unwrap();
        let mut binding = NormalizedForeignCallBinding {
            mechanism: target_vocabulary::NormalizedForeignCallMechanism::BuildImport {
                stack: target_vocabulary::NativeBindingStack::Hosted,
                locator,
                receipt: [1; 32],
                requirement_identity: "Event::close".into(),
            },
            boundary_entry_plan: calling_conventions::evaluate_ordinary_boundary_entry_plan(
                CallingPolicy::native_for_target(profile.native_target()),
                &CallSignature {
                    parameters: vec![ValueShape::integer(8, 8)],
                    result: Some(ValueShape::integer(4, 4)),
                },
            )
            .unwrap()
            .plan()
            .clone(),
        };

        for confined in [false, true] {
            let select_close = |declaration: &BoundaryMachineDeclaration| {
                select(&program, declaration, &binding, &[], confined)
            };
            declaration.scalar_parameters[0] = integer(Unsigned, 64);
            assert!(select_close(&declaration).unwrap().is_none());
            declaration.scalar_parameters[0] = integer(Signed, 64);
            assert!(matches!(
                select_close(&declaration).unwrap().unwrap().effect,
                Effect::Close
            ));
            declaration.scalar_parameters[0] = integer(Unsigned, 32);
            assert!(select_close(&declaration).is_err());
        }
        declaration.scalar_parameters[0] = integer(Unsigned, 64);
        declaration.result = BoundaryMachineResult::Scalar(integer(Unsigned, 32).into());
        assert!(select(&program, &declaration, &binding, &[], false).is_err());
        declaration.result = BoundaryMachineResult::Scalar(integer(Signed, 32).into());
        binding.boundary_entry_plan.call.parameters.clear();
        assert!(select(&program, &declaration, &binding, &[], false).is_err());
    }
}
