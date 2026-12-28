// Reads normalized `EvaluatedBuildSettings` and `OptimizationReportRequest`
// directly out of the `BuildPlan` retained in argument zero after a `Build`
// machine returns, without allocating intermediate `BuildTimeValue` trees.
//
// We inspect the admitted structural type declaration for argument zero, select
// only the eight recognized setting fields (`subsystem`, `identifier`,
// `optimizations`, `x86_deployment_features`, `cpu_features`,
// `elf_interpreter`, `tests`, `proof`), and decode each field directly through
// the caller's shared `TerminalStorageCursor` and optional
// `TerminalStorageWalker`. When the interpreter provides a direct walker for
// the root structural type, scalars and sum tags read straight from storage;
// byte views and fixed byte arrays (`Optimizations.selected`) read in one shot
// through `cursor.observe`, falling back to path-based cursor observation when
// no direct walker is available.

// Scope boundary: product selection and host facets follow separate admission
// rules and are skipped at the top level, while erased fields, references, and
// host facets inside a setting field are refused. Minimal invocation receivers
// with no setting fields return defaults; partial settings records missing a
// required setting field (`x86_deployment_features`, `subsystem`, or
// `optimizations`) are refused.

use language_core::cpu_features::CpuFeatureArchitecture;
use package_compilation::normalized_build_settings::{
    CpuFeatureRow, DEFAULT_PROOF_INDEX_EXPANSION_TERMS, ElfInterpreterSelections,
    EvaluatedBuildSettings, X86DeploymentClaim,
};
use package_compilation::optimization_requests::{
    Optimization, OptimizationReportRequest, OptimizationSelections,
};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Path, IntegerSign, IntegerValue, ScalarType,
    StructuralCaseId, StructuralTypeId,
};
use target::{
    ApplicationIdentifier, CpuFeature, CpuFeaturePolicy, HostedApplicationIntent,
    TargetBaselineFeatures, TargetProfile, target_profile_baseline_features,
};
use terminal_interpreter::{
    TerminalInstance, TerminalScalarValue, TerminalStorageContents, TerminalStorageCursor,
    TerminalStorageObservationError, TerminalStorageObservationValue, TerminalStorageWalker,
};
use terminal_psi::{
    StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
};

// Sorted by `StructuralTypeId` so record name lookup can binary-search when validating `Optimizations`.
pub(crate) type RecordNames = [(StructuralTypeId, Box<str>)];

#[derive(Clone, Copy)]
enum SettingField {
    X86DeploymentFeatures,
    Subsystem,
    Identifier,
    ElfInterpreter,
    Tests,
    Proof,
    Optimizations,
    CpuFeatures,
}

impl SettingField {
    fn from_name(name: &str) -> Option<Self> {
        match name {
            "x86_deployment_features" => Some(Self::X86DeploymentFeatures),
            "subsystem" => Some(Self::Subsystem),
            "identifier" => Some(Self::Identifier),
            "elf_interpreter" => Some(Self::ElfInterpreter),
            "tests" => Some(Self::Tests),
            "proof" => Some(Self::Proof),
            "optimizations" => Some(Self::Optimizations),
            "cpu_features" => Some(Self::CpuFeatures),
            _ => None,
        }
    }

    const fn mask(self) -> u8 {
        match self {
            Self::X86DeploymentFeatures => 1 << 0,
            Self::Subsystem => 1 << 1,
            Self::Identifier => 1 << 2,
            Self::ElfInterpreter => 1 << 3,
            Self::Tests => 1 << 4,
            Self::Proof => 1 << 5,
            Self::Optimizations => 1 << 6,
            Self::CpuFeatures => 1 << 7,
        }
    }
}

pub(crate) fn extract_with_cursor(
    instance: &TerminalInstance<'_, '_>,
    record_names: &RecordNames,
    plan: &StructuralTypeDeclaration,
    cursor: &TerminalStorageCursor<'_, '_>,
    mut walker: Option<&mut TerminalStorageWalker<'_, '_>>,
) -> Result<(EvaluatedBuildSettings, OptimizationReportRequest), String> {
    let StructuralTypeShape::Record { fields, .. } = &plan.shape else {
        return Err("Build entry backing is not a record".to_owned());
    };

    let mut seen_mask: u8 = 0;
    let mut x86_deployment_claim: Option<X86DeploymentClaim> = None;
    let mut subsystem: Option<(Option<HostedApplicationIntent>, u16)> = None;
    let mut application_identifier: Option<ApplicationIdentifier> = None;
    let mut elf_interpreters = ElfInterpreterSelections::default();
    let mut tests_disabled = false;
    let mut proof_index_expansion_terms = DEFAULT_PROOF_INDEX_EXPANSION_TERMS;
    let mut optimizations: Option<(OptimizationSelections, OptimizationReportRequest)> = None;
    let mut cpu_features: Vec<CpuFeatureRow> = Vec::new();

    for field in fields {
        let name = label(instance, field.identity)?;
        let Some(setting) = SettingField::from_name(name) else {
            continue;
        };
        let mask = setting.mask();
        if seen_mask & mask != 0 {
            return Err(format!("Build backing has ambiguous `{name}` fields"));
        }
        seen_mask |= mask;
        if field.relevance.is_erased() {
            return Err("Build settings cannot copy an erased field".to_owned());
        }
        match setting {
            SettingField::X86DeploymentFeatures => {
                x86_deployment_claim = Some(decode_x86_deployment_claim(
                    instance,
                    cursor,
                    walker.as_deref_mut(),
                    field,
                )?);
            }
            SettingField::Subsystem => {
                subsystem = Some(decode_subsystem(
                    instance,
                    cursor,
                    walker.as_deref_mut(),
                    field,
                )?);
            }
            SettingField::Identifier => {
                application_identifier = decode_identifier(instance, cursor, field)?;
            }
            SettingField::ElfInterpreter => {
                elf_interpreters = decode_elf_interpreters(instance, cursor, field)?;
            }
            SettingField::Tests => {
                tests_disabled =
                    decode_tests_disabled(instance, cursor, walker.as_deref_mut(), field)?;
            }
            SettingField::Proof => {
                proof_index_expansion_terms =
                    decode_proof_terms(instance, cursor, walker.as_deref_mut(), field)?;
            }
            SettingField::Optimizations => {
                optimizations = Some(decode_optimizations(
                    instance,
                    record_names,
                    cursor,
                    walker.as_deref_mut(),
                    field,
                )?);
            }
            SettingField::CpuFeatures => {
                cpu_features = decode_cpu_features(instance, cursor, walker.as_deref_mut(), field)?;
            }
        }
    }

    if seen_mask == 0 {
        // Minimal invocation receivers can carry just the Product and
        // directory facets. Never replace a partial settings record.
        return Ok((Default::default(), Default::default()));
    }

    let x86_deployment_claim = x86_deployment_claim
        .ok_or_else(|| "the Build carries no `x86_deployment_features` field".to_owned())?;
    let (application_intent, subsystem) =
        subsystem.ok_or_else(|| "the Build carries no `subsystem` field".to_owned())?;
    let (optimizations, optimization_report) =
        optimizations.ok_or_else(|| "the Build carries no `optimizations` field".to_owned())?;

    // Validate every non-empty CPU feature row against the Build-wide x86 preset
    // so contradictions fail closed during extraction rather than in codegen.
    for row in &cpu_features {
        row.policies(x86_deployment_claim)?;
    }

    Ok((
        EvaluatedBuildSettings {
            application_intent,
            application_identifier,
            subsystem,
            optimizations,
            x86_deployment_claim,
            cpu_features,
            elf_interpreters,
            tests_disabled,
            proof_index_expansion_terms,
        },
        optimization_report,
    ))
}

fn label<'instance>(
    instance: &'instance TerminalInstance<'_, '_>,
    identity: TerminalIdentityIndex,
) -> Result<&'instance str, String> {
    instance
        .program()
        .module()
        .identities
        .text(identity)
        .ok_or_else(|| "Build result declaration has no descriptor label".to_owned())
}

fn structural_declaration<'instance>(
    instance: &'instance TerminalInstance<'_, '_>,
    structural_type: StructuralTypeId,
) -> Result<&'instance StructuralTypeDeclaration, String> {
    instance
        .program()
        .structural_type(structural_type)
        .ok_or_else(|| "Build result lost its structural declaration".to_owned())
}

fn reject_non_plain_shape(shape: &StructuralTypeShape) -> Result<(), String> {
    match shape {
        StructuralTypeShape::Record { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::FixedArray { .. } => Ok(()),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => Err(
            "Build setting must be a plain value; references and host facets cannot be exported as settings"
                .to_owned(),
        ),
    }
}

fn validate_plain_field_type(
    instance: &TerminalInstance<'_, '_>,
    field: &StructuralFieldDeclaration,
) -> Result<(), String> {
    if field.relevance.is_erased() {
        return Err("Build settings cannot copy an erased field".to_owned());
    }
    if let StructuralFieldType::Structural(child_type) = field.field_type {
        let declaration = structural_declaration(instance, child_type)?;
        reject_non_plain_shape(&declaration.shape)?;
    }
    Ok(())
}

fn observe_sum_case_at_field(
    cursor: &TerminalStorageCursor<'_, '_>,
    walker: Option<&mut TerminalStorageWalker<'_, '_>>,
    field: &StructuralFieldDeclaration,
    sum_type: StructuralTypeId,
) -> Result<StructuralCaseId, String> {
    if let Some(walker) = walker {
        walker.push_field(field.identity);
        let selected = walker
            .observe_sum_case(sum_type)
            .map_err(|error| format!("Build case readback: {error:?}"));
        walker.pop();
        return selected;
    }
    observe_sum_case_by_path(cursor, &[Path::Field(field.id)])
}

fn observe_sum_case_by_path(
    cursor: &TerminalStorageCursor<'_, '_>,
    path: &[Path],
) -> Result<StructuralCaseId, String> {
    let observed = cursor
        .observe(path)
        .map_err(|error| format!("Build case readback: {error:?}"))?;
    match observed {
        TerminalStorageObservationValue::Storage(TerminalStorageContents::Case(selected)) => {
            Ok(selected)
        }
        TerminalStorageObservationValue::Storage(_)
        | TerminalStorageObservationValue::Bytes(_)
        | TerminalStorageObservationValue::Opaque(_) => {
            Err("Build sum readback did not retain its selected case".to_owned())
        }
    }
}

fn find_case(
    cases: &[StructuralCaseDeclaration],
    selected: StructuralCaseId,
) -> Result<&StructuralCaseDeclaration, String> {
    cases
        .iter()
        .find(|case| case.id == selected)
        .ok_or_else(|| "Build result variant is not part of its declared type".to_owned())
}

fn decode_scalar_int(contents: TerminalStorageContents) -> Result<i64, String> {
    match contents {
        TerminalStorageContents::Scalar {
            value: TerminalScalarValue::Integer { value, .. },
            ..
        } => match value {
            IntegerValue::Signed(value) => i64::try_from(value),
            IntegerValue::Unsigned(value) => i64::try_from(value),
        }
        .map_err(|_| "Build setting integer exceeds the result representation".to_owned()),
        TerminalStorageContents::Scalar { .. }
        | TerminalStorageContents::Case(_)
        | TerminalStorageContents::Bytes(_)
        | TerminalStorageContents::Elements { .. } => {
            Err("Build setting has no supported scalar result representation".to_owned())
        }
    }
}

fn decode_scalar_bool(contents: TerminalStorageContents) -> Result<bool, String> {
    match contents {
        TerminalStorageContents::Scalar {
            value: TerminalScalarValue::BooleanBits(value, _),
            ..
        } => Ok(value),
        TerminalStorageContents::Scalar { .. }
        | TerminalStorageContents::Case(_)
        | TerminalStorageContents::Bytes(_)
        | TerminalStorageContents::Elements { .. } => {
            Err("Build setting has no supported scalar result representation".to_owned())
        }
    }
}

fn read_scalar_field(
    cursor: &TerminalStorageCursor<'_, '_>,
    walker: Option<&TerminalStorageWalker<'_, '_>>,
    fields: &[StructuralFieldDeclaration],
    field: &StructuralFieldDeclaration,
    payload: bool,
    path: &[Path],
) -> Result<TerminalStorageContents, String> {
    if field.relevance.is_erased() {
        return Err("Build settings cannot copy an erased field".to_owned());
    }
    if field.field_type.scalar_type().is_some()
        && let Some(walker) = walker
    {
        return walker
            .observe_scalar_field(fields, field, payload)
            .map_err(|error| format!("Build field readback: {error:?}"));
    }
    let observed = cursor
        .observe(path)
        .map_err(|error| format!("Build field readback: {error:?}"))?;
    match observed {
        TerminalStorageObservationValue::Storage(contents) => Ok(contents),
        TerminalStorageObservationValue::Bytes(_) | TerminalStorageObservationValue::Opaque(_) => {
            Err("Build setting has no supported scalar result representation".to_owned())
        }
    }
}

fn decode_x86_deployment_claim(
    instance: &TerminalInstance<'_, '_>,
    cursor: &TerminalStorageCursor<'_, '_>,
    walker: Option<&mut TerminalStorageWalker<'_, '_>>,
    field: &StructuralFieldDeclaration,
) -> Result<X86DeploymentClaim, String> {
    let StructuralFieldType::Structural(sum_type) = field.field_type else {
        return Err(
            "Build.x86_deployment_features is not an X86DeploymentFeatures case".to_owned(),
        );
    };
    let declaration = structural_declaration(instance, sum_type)?;
    reject_non_plain_shape(&declaration.shape)?;
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return Err(
            "Build.x86_deployment_features is not an X86DeploymentFeatures case".to_owned(),
        );
    };
    let selected = observe_sum_case_at_field(cursor, walker, field, sum_type)?;
    let case = find_case(cases, selected)?;
    let variant = label(instance, case.identity)?;
    if !case.fields.is_empty() {
        for payload_field in &case.fields {
            validate_plain_field_type(instance, payload_field)?;
        }
        return Err(format!(
            "Build.x86_deployment_features case `{variant}` unexpectedly carries a payload"
        ));
    }
    match variant {
        "Baseline" => Ok(X86DeploymentClaim::Baseline),
        "AvxFma3" => Ok(X86DeploymentClaim::AvxFma3),
        "Avx512Vnni" => Ok(X86DeploymentClaim::Avx512Vnni),
        "Avx512F" => Ok(X86DeploymentClaim::Avx512F),
        "AvxVnni" => Ok(X86DeploymentClaim::AvxVnni),
        "AvxFma3AvxVnni" => Ok(X86DeploymentClaim::AvxFma3AvxVnni),
        "AesNi" => Ok(X86DeploymentClaim::AesNi),
        "ShaNi" => Ok(X86DeploymentClaim::ShaNi),
        "AesNiShaNi" => Ok(X86DeploymentClaim::AesNiShaNi),
        "CompareExchange16Bytes" => Ok(X86DeploymentClaim::CompareExchange16Bytes),
        other => Err(format!(
            "Build.x86_deployment_features has unknown X86DeploymentFeatures case `{other}`"
        )),
    }
}

fn decode_subsystem(
    instance: &TerminalInstance<'_, '_>,
    cursor: &TerminalStorageCursor<'_, '_>,
    mut walker: Option<&mut TerminalStorageWalker<'_, '_>>,
    field: &StructuralFieldDeclaration,
) -> Result<(Option<HostedApplicationIntent>, u16), String> {
    let StructuralFieldType::Structural(sum_type) = field.field_type else {
        return Err("Build.subsystem must be a Subsystem variant".to_owned());
    };
    let declaration = structural_declaration(instance, sum_type)?;
    reject_non_plain_shape(&declaration.shape)?;
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return Err("Build.subsystem must be a Subsystem variant".to_owned());
    };
    let selected = observe_sum_case_at_field(cursor, walker.as_deref_mut(), field, sum_type)?;
    let case = find_case(cases, selected)?;
    let variant = label(instance, case.identity)?;
    match variant {
        "Console" if case.fields.is_empty() => Ok((Some(HostedApplicationIntent::Console), 3)),
        "Gui" if case.fields.is_empty() => Ok((Some(HostedApplicationIntent::Gui), 2)),
        "EfiApplication" if case.fields.is_empty() => Ok((None, 10)),
        "Console" | "Gui" | "EfiApplication" => {
            for payload_field in &case.fields {
                validate_plain_field_type(instance, payload_field)?;
            }
            Err(format!("Subsystem::{variant} does not take a payload"))
        }
        "Unspecified" => {
            let [value_field] = case.fields.as_slice() else {
                return Err(
                    "Subsystem::Unspecified requires exactly one integer field `value`".to_owned(),
                );
            };
            validate_plain_field_type(instance, value_field)?;
            if label(instance, value_field.identity)? != "value" {
                return Err(
                    "Subsystem::Unspecified requires exactly one integer field `value`".to_owned(),
                );
            }
            let path = [
                Path::Field(field.id),
                Path::Case(case.id),
                Path::Field(value_field.id),
            ];
            let contents = if let Some(walker) = walker {
                // Scalar case payloads live at the sum's place under the
                // `CasePayload` namespace, without pushing `Path::Case`.
                walker.push_field(field.identity);
                let result =
                    read_scalar_field(cursor, Some(walker), &case.fields, value_field, true, &path);
                walker.pop();
                result?
            } else {
                read_scalar_field(cursor, None, &case.fields, value_field, true, &path)?
            };
            let word = decode_scalar_int(contents).map_err(|_| {
                "Subsystem::Unspecified requires exactly one integer field `value`".to_owned()
            })?;
            let word = u16::try_from(word).map_err(|_| {
                format!("Unspecified subsystem value {word} is outside the u16 range")
            })?;
            Ok((None, word))
        }
        other => Err(format!("unknown Subsystem case `{other}`")),
    }
}

fn decode_identifier(
    instance: &TerminalInstance<'_, '_>,
    cursor: &TerminalStorageCursor<'_, '_>,
    field: &StructuralFieldDeclaration,
) -> Result<Option<ApplicationIdentifier>, String> {
    validate_plain_field_type(instance, field)?;
    if let StructuralFieldType::Structural(child_type) = field.field_type {
        let declaration = structural_declaration(instance, child_type)?;
        if !matches!(declaration.shape, StructuralTypeShape::ByteSequence(_)) {
            return Err("Build.identifier must be bytes".to_owned());
        }
    }
    let observed = cursor
        .observe(&[Path::Field(field.id)])
        .map_err(|error| format!("Build field readback: {error:?}"))?;
    let TerminalStorageObservationValue::Bytes(bytes) = observed else {
        return Err("Build.identifier must be bytes".to_owned());
    };
    if bytes.is_empty() {
        return Ok(None);
    }
    let mut copied = vec![0u8; bytes.len()];
    bytes
        .copy_to(&mut copied)
        .map_err(|error| format!("Build byte readback: {error:?}"))?;
    let identifier = ApplicationIdentifier::new(&copied).map_err(|reason| {
        format!("Build.identifier is not a valid application identifier: {reason}")
    })?;
    Ok(Some(identifier))
}

fn decode_elf_interpreters(
    instance: &TerminalInstance<'_, '_>,
    cursor: &TerminalStorageCursor<'_, '_>,
    field: &StructuralFieldDeclaration,
) -> Result<ElfInterpreterSelections, String> {
    let StructuralFieldType::Structural(record_type) = field.field_type else {
        return Err("Build.elf_interpreter must be an ElfInterpreterSelection struct".to_owned());
    };
    let declaration = structural_declaration(instance, record_type)?;
    reject_non_plain_shape(&declaration.shape)?;
    let StructuralTypeShape::Record {
        fields: sub_fields, ..
    } = &declaration.shape
    else {
        return Err("Build.elf_interpreter must be an ElfInterpreterSelection struct".to_owned());
    };

    let mut selections = ElfInterpreterSelections::default();
    for sub_field in sub_fields {
        validate_plain_field_type(instance, sub_field)?;
        let sub_name = label(instance, sub_field.identity)?;
        let Some(target) = target::ELF_INTERPRETER_TARGET_PROFILES
            .into_iter()
            .find(|profile| profile.target_name() == sub_name)
        else {
            continue;
        };
        if let StructuralFieldType::Structural(child_type) = sub_field.field_type {
            let child_declaration = structural_declaration(instance, child_type)?;
            if !matches!(
                child_declaration.shape,
                StructuralTypeShape::ByteSequence(_)
            ) {
                return Err(format!("Build.elf_interpreter.{sub_name} must be bytes"));
            }
        }
        let observed = cursor
            .observe(&[Path::Field(field.id), Path::Field(sub_field.id)])
            .map_err(|error| format!("Build field readback: {error:?}"))?;
        let TerminalStorageObservationValue::Bytes(bytes) = observed else {
            return Err(format!("Build.elf_interpreter.{sub_name} must be bytes"));
        };
        if bytes.is_empty() {
            continue;
        }
        let mut copied = vec![0u8; bytes.len()];
        bytes
            .copy_to(&mut copied)
            .map_err(|error| format!("Build byte readback: {error:?}"))?;
        let plan = target::normalize_elf_interpreter_plan(copied, target)
            .map_err(|error| format!("Build.elf_interpreter.{sub_name} is invalid: {error}"))?;
        selections.set_explicit(plan);
    }
    Ok(selections)
}

fn decode_tests_disabled(
    instance: &TerminalInstance<'_, '_>,
    cursor: &TerminalStorageCursor<'_, '_>,
    mut walker: Option<&mut TerminalStorageWalker<'_, '_>>,
    field: &StructuralFieldDeclaration,
) -> Result<bool, String> {
    let StructuralFieldType::Structural(record_type) = field.field_type else {
        return Err("Build.tests must be a BuildTests struct".to_owned());
    };
    let declaration = structural_declaration(instance, record_type)?;
    reject_non_plain_shape(&declaration.shape)?;
    let StructuralTypeShape::Record {
        fields: sub_fields, ..
    } = &declaration.shape
    else {
        return Err("Build.tests must be a BuildTests struct".to_owned());
    };

    if let Some(walker) = walker.as_deref_mut() {
        walker.push_field(field.identity);
    }
    let result = (|| {
        let mut disabled = false;
        let mut found_disabled = false;
        for sub_field in sub_fields {
            validate_plain_field_type(instance, sub_field)?;
            if !found_disabled && label(instance, sub_field.identity)? == "disabled" {
                found_disabled = true;
                let path = [Path::Field(field.id), Path::Field(sub_field.id)];
                let contents = read_scalar_field(
                    cursor,
                    walker.as_deref(),
                    sub_fields,
                    sub_field,
                    false,
                    &path,
                )?;
                disabled = decode_scalar_bool(contents)
                    .map_err(|_| "Build.tests.disabled must be a bool".to_owned())?;
            }
        }
        Ok(disabled)
    })();
    if let Some(walker) = walker {
        walker.pop();
    }
    result
}

fn decode_proof_terms(
    instance: &TerminalInstance<'_, '_>,
    cursor: &TerminalStorageCursor<'_, '_>,
    mut walker: Option<&mut TerminalStorageWalker<'_, '_>>,
    field: &StructuralFieldDeclaration,
) -> Result<u64, String> {
    let StructuralFieldType::Structural(record_type) = field.field_type else {
        return Err("Build.proof must be a ProofWorkPolicy struct".to_owned());
    };
    let declaration = structural_declaration(instance, record_type)?;
    reject_non_plain_shape(&declaration.shape)?;
    let StructuralTypeShape::Record {
        fields: sub_fields, ..
    } = &declaration.shape
    else {
        return Err("Build.proof must be a ProofWorkPolicy struct".to_owned());
    };

    if let Some(walker) = walker.as_deref_mut() {
        walker.push_field(field.identity);
    }
    let result = (|| {
        let mut terms = DEFAULT_PROOF_INDEX_EXPANSION_TERMS;
        let mut found_terms = false;
        for sub_field in sub_fields {
            validate_plain_field_type(instance, sub_field)?;
            if !found_terms && label(instance, sub_field.identity)? == "index_expansion_terms" {
                found_terms = true;
                let path = [Path::Field(field.id), Path::Field(sub_field.id)];
                let contents = read_scalar_field(
                    cursor,
                    walker.as_deref(),
                    sub_fields,
                    sub_field,
                    false,
                    &path,
                )?;
                let value = decode_scalar_int(contents).map_err(|_| {
                    "Build.proof.index_expansion_terms must be an integer".to_owned()
                })?;
                if value <= 0 {
                    return Err(format!(
                        "Build.proof.index_expansion_terms must be a positive integer (got {value}); 0 is rejected rather than unlimited"
                    ));
                }
                terms = value as u64;
            }
        }
        Ok(terms)
    })();
    if let Some(walker) = walker {
        walker.pop();
    }
    result
}

fn decode_optimizations(
    instance: &TerminalInstance<'_, '_>,
    record_names: &RecordNames,
    cursor: &TerminalStorageCursor<'_, '_>,
    mut walker: Option<&mut TerminalStorageWalker<'_, '_>>,
    field: &StructuralFieldDeclaration,
) -> Result<(OptimizationSelections, OptimizationReportRequest), String> {
    let StructuralFieldType::Structural(record_type) = field.field_type else {
        return Err("Build.optimizations is not an Optimizations value".to_owned());
    };
    let declaration = structural_declaration(instance, record_type)?;
    reject_non_plain_shape(&declaration.shape)?;
    let StructuralTypeShape::Record {
        fields: sub_fields, ..
    } = &declaration.shape
    else {
        return Err("Build.optimizations is not an Optimizations value".to_owned());
    };
    let type_name = match record_names.binary_search_by_key(&record_type, |row| row.0) {
        Ok(index) => record_names[index].1.as_ref(),
        Err(_) => label(instance, declaration.identity)?,
    };
    if type_name != "Optimizations" {
        return Err(format!(
            "Build.optimizations has type `{type_name}` instead of `Optimizations`"
        ));
    }

    if let Some(walker) = walker.as_deref_mut() {
        walker.push_field(field.identity);
    }
    let result = (|| {
        let mut report: Option<OptimizationReportRequest> = None;
        let mut selections: Option<OptimizationSelections> = None;

        for sub_field in sub_fields {
            validate_plain_field_type(instance, sub_field)?;
            let sub_name = label(instance, sub_field.identity)?;
            if sub_name == "human_report" && report.is_none() {
                let path = [Path::Field(field.id), Path::Field(sub_field.id)];
                let contents = read_scalar_field(
                    cursor,
                    walker.as_deref(),
                    sub_fields,
                    sub_field,
                    false,
                    &path,
                )?;
                let report_count = decode_scalar_int(contents).map_err(|_| {
                    "Build.optimizations.human_report must be an integer counter".to_owned()
                })?;
                report = Some(match report_count {
                    0 => OptimizationReportRequest::Suppressed,
                    1 => OptimizationReportRequest::EmitHumanText,
                    count if count > 1 => {
                        return Err(
                            "optimization human report is requested more than once".to_owned()
                        );
                    }
                    count => {
                        return Err(format!(
                            "Build.optimizations.human_report has invalid negative request count {count}"
                        ));
                    }
                });
            } else if sub_name == "selected" && selections.is_none() {
                selections = Some(decode_optimization_slots(
                    instance,
                    cursor,
                    walker.as_deref_mut(),
                    field,
                    sub_field,
                )?);
            }
        }

        let report = report.ok_or_else(|| {
            "Build.optimizations carries no `human_report` request counter".to_owned()
        })?;
        let selections = selections
            .ok_or_else(|| "Build.optimizations carries no `selected` slot array".to_owned())?;
        Ok((selections, report))
    })();
    if let Some(walker) = walker {
        walker.pop();
    }
    result
}

fn decode_optimization_slots(
    instance: &TerminalInstance<'_, '_>,
    cursor: &TerminalStorageCursor<'_, '_>,
    mut walker: Option<&mut TerminalStorageWalker<'_, '_>>,
    opt_field: &StructuralFieldDeclaration,
    selected_field: &StructuralFieldDeclaration,
) -> Result<OptimizationSelections, String> {
    let StructuralFieldType::Structural(array_type) = selected_field.field_type else {
        return Err("Build.optimizations.selected must be an array of slots".to_owned());
    };
    let array_declaration = structural_declaration(instance, array_type)?;
    reject_non_plain_shape(&array_declaration.shape)?;
    let StructuralTypeShape::FixedArray { element, length } = &array_declaration.shape else {
        return Err("Build.optimizations.selected must be an array of slots".to_owned());
    };
    let length = length
        .literal()
        .ok_or_else(|| "Build array setting has no literal extent".to_owned())?;
    let expected_len = Optimization::ALL.len();
    if usize::try_from(length).ok() != Some(expected_len) {
        return Err(format!(
            "Build.optimizations.selected has {length} slots, expected {expected_len}"
        ));
    }
    let element_declaration = structural_declaration(instance, *element)?;
    reject_non_plain_shape(&element_declaration.shape)?;
    let StructuralTypeShape::PrimitiveScalar(scalar) = element_declaration.shape else {
        let name = Optimization::ALL[0].build_case_name();
        return Err(format!(
            "Build.optimizations.selected state for `{name}` must be an integer"
        ));
    };

    // Fast path for `[u8; Optimization::ALL.len()]`: observe the entire byte
    // array in one cursor call (zero-copy for zeroed default arrays) instead of
    // per-element storage lookups.
    let is_u8_array = matches!(
        scalar,
        ScalarType::Integer(int_type)
            if int_type.bits() == Some(8) && int_type.sign() == IntegerSign::Unsigned
    );
    if is_u8_array {
        let array_path = [Path::Field(opt_field.id), Path::Field(selected_field.id)];
        match cursor.observe(&array_path) {
            Ok(TerminalStorageObservationValue::Bytes(bytes)) if bytes.len() == expected_len => {
                let mut raw = [0u8; Optimization::ALL.len()];
                bytes
                    .copy_to(&mut raw)
                    .map_err(|error| format!("Build byte readback: {error:?}"))?;
                if raw.iter().all(|&state| state == 0) {
                    return Ok(OptimizationSelections::default_enabled());
                }
                let mut selected = Optimization::ALL;
                let mut selected_count = 0usize;
                for (optimization, state) in Optimization::ALL.into_iter().zip(raw) {
                    let enabled = match state {
                        0 => optimization.is_default_enabled(),
                        1 => true,
                        2 => false,
                        invalid => {
                            let name = optimization.build_case_name();
                            return Err(format!(
                                "Build.optimizations.selected state for `{name}` has invalid value {invalid}"
                            ));
                        }
                    };
                    if enabled {
                        selected[selected_count] = optimization;
                        selected_count += 1;
                    }
                }
                return OptimizationSelections::new(selected[..selected_count].iter().copied())
                    .map_err(|error| error.to_string());
            }
            Ok(_) => {}
            Err(TerminalStorageObservationError::OpaqueContents) => {}
            Err(error) => return Err(format!("Build field readback: {error:?}")),
        }
    }

    if let Some(walker) = walker.as_deref_mut() {
        walker.push_field(selected_field.identity);
    }
    let result = (|| {
        let mut selected = Optimization::ALL;
        let mut selected_count = 0usize;
        let mut any_non_zero = false;
        for (element_index, optimization) in Optimization::ALL.into_iter().enumerate() {
            let name = optimization.build_case_name();
            let contents = if let Some(walker) = walker.as_deref_mut() {
                walker.push_index(element_index as u64);
                let observed = walker.observe_primitive_scalar(element_declaration, scalar);
                walker.pop();
                match observed {
                    Some(Ok(contents)) => contents,
                    Some(Err(error)) => return Err(format!("Build field readback: {error:?}")),
                    None => {
                        let path = [
                            Path::Field(opt_field.id),
                            Path::Field(selected_field.id),
                            Path::FixedIndex(element_index as u64),
                        ];
                        read_scalar_leaf(cursor, &path)?
                    }
                }
            } else {
                let path = [
                    Path::Field(opt_field.id),
                    Path::Field(selected_field.id),
                    Path::FixedIndex(element_index as u64),
                ];
                read_scalar_leaf(cursor, &path)?
            };
            let state = decode_scalar_int(contents).map_err(|_| {
                format!("Build.optimizations.selected state for `{name}` must be an integer")
            })?;
            if state != 0 {
                any_non_zero = true;
            }
            let enabled = match state {
                0 => optimization.is_default_enabled(),
                1 => true,
                2 => false,
                invalid => {
                    return Err(format!(
                        "Build.optimizations.selected state for `{name}` has invalid value {invalid}"
                    ));
                }
            };
            if enabled {
                selected[selected_count] = optimization;
                selected_count += 1;
            }
        }
        if !any_non_zero {
            return Ok(OptimizationSelections::default_enabled());
        }
        OptimizationSelections::new(selected[..selected_count].iter().copied())
            .map_err(|error| error.to_string())
    })();
    if let Some(walker) = walker {
        walker.pop();
    }
    result
}

fn read_scalar_leaf(
    cursor: &TerminalStorageCursor<'_, '_>,
    path: &[Path],
) -> Result<TerminalStorageContents, String> {
    let observed = cursor
        .observe(path)
        .map_err(|error| format!("Build field readback: {error:?}"))?;
    match observed {
        TerminalStorageObservationValue::Storage(contents) => Ok(contents),
        TerminalStorageObservationValue::Bytes(_) | TerminalStorageObservationValue::Opaque(_) => {
            Err("Build setting has no supported scalar result representation".to_owned())
        }
    }
}

fn decode_cpu_features(
    instance: &TerminalInstance<'_, '_>,
    cursor: &TerminalStorageCursor<'_, '_>,
    mut walker: Option<&mut TerminalStorageWalker<'_, '_>>,
    field: &StructuralFieldDeclaration,
) -> Result<Vec<CpuFeatureRow>, String> {
    let StructuralFieldType::Structural(record_type) = field.field_type else {
        return Err("Build.cpu_features must be a CPU feature policy record".to_owned());
    };
    let declaration = structural_declaration(instance, record_type)?;
    reject_non_plain_shape(&declaration.shape)?;
    let StructuralTypeShape::Record {
        fields: target_fields,
        ..
    } = &declaration.shape
    else {
        return Err("Build.cpu_features must be a CPU feature policy record".to_owned());
    };

    if let Some(walker) = walker.as_deref_mut() {
        walker.push_field(field.identity);
    }
    let result = (|| {
        let mut rows = Vec::new();
        for target_field in target_fields {
            validate_plain_field_type(instance, target_field)?;
            let target_name = label(instance, target_field.identity)?;
            let profile = TargetProfile::ALL
                .into_iter()
                .find(|candidate| candidate.target_name() == target_name)
                .ok_or_else(|| format!("unknown CPU feature target row `{target_name}`"))?;
            let baseline = target_profile_baseline_features(profile).ok_or_else(|| {
                format!("target `{target_name}` has no CPU feature policy schema")
            })?;
            let StructuralFieldType::Structural(array_type) = target_field.field_type else {
                return Err(format!(
                    "CPU feature policy row `{target_name}` must be an array"
                ));
            };
            let array_declaration = structural_declaration(instance, array_type)?;
            reject_non_plain_shape(&array_declaration.shape)?;
            let StructuralTypeShape::FixedArray { element, length } = &array_declaration.shape
            else {
                return Err(format!(
                    "CPU feature policy row `{target_name}` must be an array"
                ));
            };
            let length = length
                .literal()
                .ok_or_else(|| "Build array setting has no literal extent".to_owned())?;
            let element_declaration = structural_declaration(instance, *element)?;
            reject_non_plain_shape(&element_declaration.shape)?;
            let StructuralTypeShape::Sum { cases } = &element_declaration.shape else {
                return Err("CPU feature policy must be a case".to_owned());
            };
            // Pre-identify the `Unset` unit case once per target row so every
            // untouched element skips `identities.text` and case linear scans.
            let unset_case_id = cases
                .iter()
                .find(|case| {
                    case.fields.is_empty()
                        && instance.program().module().identities.text(case.identity)
                            == Some("Unset")
                })
                .map(|case| case.id);

            if let Some(walker) = walker.as_deref_mut() {
                walker.push_field(target_field.identity);
            }
            let row_result = (|| {
                if let Some(walker) = walker.as_deref()
                    && let Some(unset) = unset_case_id
                    && walker.uniform_zero_sum_case(array_type, *element) == Some(unset)
                {
                    return Ok(Vec::new());
                }
                let mut features: Vec<(CpuFeature, CpuFeaturePolicy)> = Vec::new();
                for element_index in 0..length {
                    let selected = if let Some(walker) = walker.as_deref_mut() {
                        walker.push_index(element_index);
                        let observed = walker
                            .observe_sum_case(*element)
                            .map_err(|error| format!("Build case readback: {error:?}"));
                        match observed {
                            Ok(selected) if Some(selected) == unset_case_id => {
                                walker.pop();
                                continue;
                            }
                            Ok(selected) => {
                                let decoded = decode_cpu_feature_setting(
                                    instance,
                                    cursor,
                                    Some(walker),
                                    CpuFeatureElementSlot {
                                        cpu_features_field_id: field.id,
                                        target_field_id: target_field.id,
                                        element_index,
                                    },
                                    cases,
                                    selected,
                                    baseline,
                                );
                                walker.pop();
                                if let Some(pair) = decoded? {
                                    features.push(pair);
                                }
                                continue;
                            }
                            Err(error) => {
                                walker.pop();
                                return Err(error);
                            }
                        }
                    } else {
                        observe_sum_case_by_path(
                            cursor,
                            &[
                                Path::Field(field.id),
                                Path::Field(target_field.id),
                                Path::FixedIndex(element_index),
                            ],
                        )?
                    };
                    if Some(selected) == unset_case_id {
                        continue;
                    }
                    if let Some(pair) = decode_cpu_feature_setting(
                        instance,
                        cursor,
                        None,
                        CpuFeatureElementSlot {
                            cpu_features_field_id: field.id,
                            target_field_id: target_field.id,
                            element_index,
                        },
                        cases,
                        selected,
                        baseline,
                    )? {
                        features.push(pair);
                    }
                }
                Ok(features)
            })();
            if let Some(walker) = walker.as_deref_mut() {
                walker.pop();
            }
            let features = row_result?;
            if !features.is_empty() {
                rows.push(CpuFeatureRow { profile, features });
            }
        }
        Ok(rows)
    })();
    if let Some(walker) = walker {
        walker.pop();
    }
    result
}

#[derive(Clone, Copy)]
struct CpuFeatureElementSlot {
    cpu_features_field_id: semantic_vocabulary::StructuralFieldId,
    target_field_id: semantic_vocabulary::StructuralFieldId,
    element_index: u64,
}

fn decode_cpu_feature_setting(
    instance: &TerminalInstance<'_, '_>,
    cursor: &TerminalStorageCursor<'_, '_>,
    mut walker: Option<&mut TerminalStorageWalker<'_, '_>>,
    slot: CpuFeatureElementSlot,
    cases: &[StructuralCaseDeclaration],
    selected: StructuralCaseId,
    baseline: TargetBaselineFeatures,
) -> Result<Option<(CpuFeature, CpuFeaturePolicy)>, String> {
    let case = find_case(cases, selected)?;
    let tag = label(instance, case.identity)?;
    if tag == "Unset" && case.fields.is_empty() {
        return Ok(None);
    }
    let [feature_field, policy_field] = case.fields.as_slice() else {
        for payload_field in &case.fields {
            validate_plain_field_type(instance, payload_field)?;
        }
        return Err("a CPU feature policy setting must carry a feature and a policy".to_owned());
    };
    if tag != "Set" {
        validate_plain_field_type(instance, feature_field)?;
        validate_plain_field_type(instance, policy_field)?;
        return Err(format!("unknown CPU feature setting `{tag}`"));
    }

    let feature_name = decode_cpu_feature_unit_case(
        instance,
        cursor,
        walker.as_deref_mut(),
        slot,
        case.id,
        feature_field,
    )?;
    let architecture = match baseline {
        TargetBaselineFeatures::X86_64(_) => CpuFeatureArchitecture::X86_64,
        TargetBaselineFeatures::Aarch64(_) => CpuFeatureArchitecture::Aarch64,
    };
    let feature = CpuFeature::from_source_case(architecture, feature_name).ok_or_else(|| {
        format!("CPU feature `{feature_name}` is invalid for this target architecture")
    })?;

    let policy_name =
        decode_cpu_feature_unit_case(instance, cursor, walker, slot, case.id, policy_field)?;
    let policy = match policy_name {
        "Runtime" => CpuFeaturePolicy::Runtime,
        "Guaranteed" => CpuFeaturePolicy::Guaranteed,
        "Disabled" => CpuFeaturePolicy::Disabled,
        unknown => return Err(format!("unknown CPU feature policy `{unknown}`")),
    };
    Ok(Some((feature, policy)))
}

fn decode_cpu_feature_unit_case<'instance>(
    instance: &'instance TerminalInstance<'_, '_>,
    cursor: &TerminalStorageCursor<'_, '_>,
    walker: Option<&mut TerminalStorageWalker<'_, '_>>,
    slot: CpuFeatureElementSlot,
    parent_case: StructuralCaseId,
    payload_field: &StructuralFieldDeclaration,
) -> Result<&'instance str, String> {
    validate_plain_field_type(instance, payload_field)?;
    let StructuralFieldType::Structural(sum_type) = payload_field.field_type else {
        return Err("CPU feature policy must be a case".to_owned());
    };
    let declaration = structural_declaration(instance, sum_type)?;
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return Err("CPU feature policy must be a case".to_owned());
    };
    let selected = if let Some(walker) = walker {
        walker.push_case(parent_case);
        walker.push_field(payload_field.identity);
        let observed = walker
            .observe_sum_case(sum_type)
            .map_err(|error| format!("Build case readback: {error:?}"));
        walker.pop();
        walker.pop();
        observed?
    } else {
        observe_sum_case_by_path(
            cursor,
            &[
                Path::Field(slot.cpu_features_field_id),
                Path::Field(slot.target_field_id),
                Path::FixedIndex(slot.element_index),
                Path::Case(parent_case),
                Path::Field(payload_field.id),
            ],
        )?
    };
    let case = find_case(cases, selected)?;
    let variant = label(instance, case.identity)?;
    if !case.fields.is_empty() {
        return Err(format!(
            "CPU feature policy case `{variant}` cannot carry a payload"
        ));
    }
    Ok(variant)
}
