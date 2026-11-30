use psi_declaration_encoding::{
    access::mode::{decode_structural_access, encode_structural_access},
    crash_routes::{Bucket, Cause, crash_routes_are_canonical, validate_crash_route_predicates},
    fields::Field,
    results::{decode_multiplicity, encode_multiplicity},
    structural_fields::{decode_ieee_float_format, encode_ieee_float_format},
    terms::scalar_types::{
        decode_integer_type, decode_scalar_type, encode_integer_type, encode_scalar_type,
    },
    wire::{Reader, Writer, bounded_count, strictly_increasing},
};
use semantic_vocabulary::{ExternalCompletionKind, IntegerType};
use terminal_psi::{
    CrashCause, SemanticFingerprint, TerminalModule, TerminalPsiIdentity, TrappingIntegerPrimitive,
    VocabularyMarker,
};

use super::derive::{
    derive_observation_profile, derive_observation_profile_for_validated_module,
    external_completion_status_type, port_write_arguments, require_fixed_integer,
    validate_scalar_type,
};
use super::model::{
    OBSERVATION_PROFILE_DOMAIN, OBSERVATION_PROFILE_SCHEMA_VERSION, ObservationBoundaryCrashSite,
    ObservationComparisonRule, ObservationCrashSite, ObservationEdgeSite,
    ObservationExternalEventKind, ObservationExternalEventSite, ObservationInputSchema,
    ObservationOperationCrashSite, ObservationOperationSite, ObservationProfile,
    ObservationProfileError, ObservationProfileMismatch, ObservationResultSchema,
    ObservationRootRow, ObservationScalarSchema, ObservationStructuralSchema,
    ObservationTerminalExternalSite, ObservationTrapDenotation,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ObservationRowGroup {
    Entry = 1,
    CrashEdge = 2,
    OrdinaryEvent = 3,
    BoundaryCrash = 4,
    TrappingOperation = 5,
    ExternalTermination = 6,
}

impl ObservationRowGroup {
    const fn tag(self) -> u8 {
        self as u8
    }

    const fn label(self) -> &'static str {
        match self {
            Self::Entry => "entry",
            Self::CrashEdge => "crash edge",
            Self::OrdinaryEvent => "ordinary external-event",
            Self::BoundaryCrash => "boundary crash",
            Self::TrappingOperation => "trapping operation",
            Self::ExternalTermination => "terminal-external",
        }
    }
}

pub(super) const fn cause_tag(cause: CrashCause) -> u8 {
    match cause {
        CrashCause::Trap => 1,
        CrashCause::Abort => 2,
    }
}

/// Encode a canonical `ObservationProfile` into the `omega.terminal.observation-profile.v2` wire format.
pub fn encode_observation_profile(
    profile: &ObservationProfile,
) -> Result<Vec<u8>, ObservationProfileError> {
    validate_profile(profile)?;
    let mut out = Writer::default();
    out.bytes(OBSERVATION_PROFILE_DOMAIN);
    out.u16(OBSERVATION_PROFILE_SCHEMA_VERSION);
    out.u16(profile.identity.vocabulary_marker.get());
    out.bytes(profile.identity.program_fingerprint.as_bytes());

    // Group 2: mandatory single root row.
    out.u32(1);
    out.u8(ObservationRowGroup::Entry.tag());
    out.id(profile.root.entry);
    encode_inputs(&mut out, &profile.root.inputs)?;
    encode_result(&mut out, &profile.root.result)?;

    // Group 3: crash edges.
    out.len("observation crash edges", profile.crash_sites.len())?;
    for row in &profile.crash_sites {
        out.u8(ObservationRowGroup::CrashEdge.tag());
        encode_edge_site(&mut out, row.site);
        Cause::write(&mut out, &row.cause)?;
    }

    // Group 4: boundary crash sites.
    out.len(
        "observation boundary crash sites",
        profile.boundary_crash_sites.len(),
    )?;
    for row in &profile.boundary_crash_sites {
        out.u8(ObservationRowGroup::BoundaryCrash.tag());
        encode_operation_site(&mut out, row.site);
        out.id(row.boundary);
        out.string("public observation identity", &row.identity)?;
        Bucket::write(&mut out, &row.route)?;
    }

    // Group 5: operation crash sites.
    out.len(
        "observation trapping operation sites",
        profile.operation_crash_sites.len(),
    )?;
    for row in &profile.operation_crash_sites {
        out.u8(ObservationRowGroup::TrappingOperation.tag());
        encode_operation_site(&mut out, row.site);
        Cause::write(&mut out, &row.cause)?;
        encode_trap_denotation(&mut out, row.denotation)?;
    }

    // Group 6: ordinary external-event sites.
    out.len(
        "observation ordinary external-event sites",
        profile.external_event_sites.len(),
    )?;
    for row in &profile.external_event_sites {
        out.u8(ObservationRowGroup::OrdinaryEvent.tag());
        encode_operation_site(&mut out, row.site);
        match &row.kind {
            ObservationExternalEventKind::BoundaryCall { boundary, identity } => {
                out.u8(1);
                out.id(*boundary);
                out.string("public observation identity", identity)?;
            }
            ObservationExternalEventKind::PortWrite { service, identity } => {
                out.u8(2);
                out.id(*service);
                out.string("public observation identity", identity)?;
            }
        }
        encode_inputs(&mut out, &row.arguments)?;
        encode_result(&mut out, &row.result)?;
    }

    // Group 7: terminal-external sites (explicit count even when zero).
    out.len(
        "observation terminal-external sites",
        profile.terminal_external_sites.len(),
    )?;
    for row in &profile.terminal_external_sites {
        out.u8(ObservationRowGroup::ExternalTermination.tag());
        encode_edge_site(&mut out, row.site);
        out.id(row.requirement);
        out.string("public observation identity", &row.identity)?;
        encode_external_completion_kind(&mut out, row.completion);
        encode_inputs(&mut out, &row.arguments)?;
    }

    Ok(out.finish())
}

/// Decode and canonically validate an `omega.terminal.observation-profile.v2` byte stream.
pub fn decode_observation_profile(
    bytes: &[u8],
) -> Result<ObservationProfile, ObservationProfileError> {
    if bytes.is_empty() {
        return Err(ObservationProfileError::EmptyProfile);
    }
    let mut reader = Reader::new(bytes);
    let domain = reader
        .take(OBSERVATION_PROFILE_DOMAIN.len())
        .map_err(|_| ObservationProfileError::InvalidDomainTag)?;
    if domain != OBSERVATION_PROFILE_DOMAIN {
        return Err(ObservationProfileError::InvalidDomainTag);
    }
    let schema_version = reader.u16()?;
    if schema_version != OBSERVATION_PROFILE_SCHEMA_VERSION {
        return Err(ObservationProfileError::UnsupportedSchemaVersion(
            schema_version,
        ));
    }
    let raw_vocabulary = reader.u16()?;
    let vocabulary_marker = VocabularyMarker::new(raw_vocabulary).ok_or(
        ObservationProfileError::UnsupportedVocabularyMarker(raw_vocabulary),
    )?;
    let commitment = reader.array::<32>()?;
    if commitment == [0; 32] {
        return Err(ObservationProfileError::ZeroModuleCommitment);
    }
    let identity = TerminalPsiIdentity {
        vocabulary_marker,
        program_fingerprint: SemanticFingerprint::from_bytes(commitment),
    };

    // Group 2: mandatory single root row.
    let root_count = reader.count()?;
    if root_count != 1 {
        return Err(ObservationProfileError::InvalidRootCount(root_count));
    }
    expect_row_group(&mut reader, ObservationRowGroup::Entry)?;
    let entry = reader.id("observation entry MachineId")?;
    let inputs = decode_inputs(&mut reader)?;
    let result = decode_result(&mut reader)?;
    let root = ObservationRootRow {
        entry,
        inputs,
        result,
    };

    // Group 3: crash edges (1 tag + 24 coords + 1 cause = 26 bytes minimum per row).
    let crash_count = bounded_count(&mut reader, 26)?;
    let mut crash_sites = Vec::with_capacity(crash_count);
    for _ in 0..crash_count {
        expect_row_group(&mut reader, ObservationRowGroup::CrashEdge)?;
        let site = decode_edge_site(&mut reader)?;
        let cause = Cause::read(&mut reader)?;
        crash_sites.push(ObservationCrashSite { site, cause });
    }
    require_strict_order(&crash_sites, |row| row.site, "crash edges")?;

    // Group 4: boundary crash sites (1 tag + 24 coords + 8 id + 4 len + 1 cause + 4 alt count = 42 bytes min).
    let boundary_crash_count = bounded_count(&mut reader, 42)?;
    let mut boundary_crash_sites = Vec::with_capacity(boundary_crash_count);
    for _ in 0..boundary_crash_count {
        expect_row_group(&mut reader, ObservationRowGroup::BoundaryCrash)?;
        let site = decode_operation_site(&mut reader)?;
        let boundary = reader.id("observation BoundaryMachineId")?;
        let identity = decode_public_identity(&mut reader, "boundary crash")?;
        let route = Bucket::read(&mut reader)?;
        if !crash_routes_are_canonical(std::slice::from_ref(&route))
            || validate_crash_route_predicates(std::slice::from_ref(&route)).is_err()
        {
            return Err(ObservationProfileError::NonCanonicalCrashRoute);
        }
        boundary_crash_sites.push(ObservationBoundaryCrashSite {
            site,
            boundary,
            identity,
            route,
        });
    }
    require_strict_order(
        &boundary_crash_sites,
        |row| (row.site, cause_tag(row.route.cause)),
        "boundary crash sites",
    )?;

    // Group 5: operation crash sites (1 tag + 24 coords + 1 cause + 1 denotation + 1 payload = 28 bytes min).
    let trap_count = bounded_count(&mut reader, 28)?;
    let mut operation_crash_sites = Vec::with_capacity(trap_count);
    for _ in 0..trap_count {
        expect_row_group(&mut reader, ObservationRowGroup::TrappingOperation)?;
        let site = decode_operation_site(&mut reader)?;
        let cause = Cause::read(&mut reader)?;
        if cause != CrashCause::Trap {
            return Err(ObservationProfileError::UnsupportedCauseInTrappingOperation(cause));
        }
        let denotation = decode_trap_denotation(&mut reader)?;
        operation_crash_sites.push(ObservationOperationCrashSite {
            site,
            cause,
            denotation,
        });
    }
    require_strict_order(
        &operation_crash_sites,
        |row| row.site,
        "trapping operation sites",
    )?;

    // Group 6: ordinary external-event sites (1 tag + 24 coords + 1 kind + 8 id + 4 len + 4 args + 1 result = 43 bytes min).
    let event_count = bounded_count(&mut reader, 43)?;
    let mut external_event_sites = Vec::with_capacity(event_count);
    for _ in 0..event_count {
        expect_row_group(&mut reader, ObservationRowGroup::OrdinaryEvent)?;
        let site = decode_operation_site(&mut reader)?;
        let kind = decode_event_kind(&mut reader)?;
        let arguments = decode_inputs(&mut reader)?;
        let result = decode_result(&mut reader)?;
        if matches!(kind, ObservationExternalEventKind::PortWrite { .. })
            && (arguments != port_write_arguments() || result != ObservationResultSchema::Unit)
        {
            return Err(ObservationProfileError::InvalidPortWriteSchema);
        }
        external_event_sites.push(ObservationExternalEventSite {
            site,
            kind,
            arguments,
            result,
        });
    }
    require_strict_order(
        &external_event_sites,
        |row| row.site,
        "ordinary external-event sites",
    )?;

    // Group 7: terminal-external sites (1 tag + 24 coords + 8 id + 4 len + 1 completion + 4 args = 42 bytes min).
    let exit_count = bounded_count(&mut reader, 42)?;
    let mut terminal_external_sites = Vec::with_capacity(exit_count);
    for _ in 0..exit_count {
        expect_row_group(&mut reader, ObservationRowGroup::ExternalTermination)?;
        let site = decode_edge_site(&mut reader)?;
        let requirement = reader.id("observation external completion BoundaryMachineId")?;
        let identity = decode_public_identity(&mut reader, "external completion")?;
        let completion = decode_external_completion_kind(&mut reader)?;
        let arguments = decode_inputs(&mut reader)?;
        validate_external_completion_arguments(completion, &arguments)?;
        terminal_external_sites.push(ObservationTerminalExternalSite {
            site,
            requirement,
            identity,
            completion,
            arguments,
        });
    }
    require_strict_order(
        &terminal_external_sites,
        |row| row.site,
        "terminal-external sites",
    )?;

    if reader.remaining() != 0 {
        return Err(ObservationProfileError::TrailingBytes(reader.remaining()));
    }

    let profile = ObservationProfile {
        identity,
        root,
        crash_sites,
        boundary_crash_sites,
        operation_crash_sites,
        external_event_sites,
        terminal_external_sites,
    };
    if encode_observation_profile(&profile)? != bytes {
        return Err(ObservationProfileError::NonCanonicalEncoding);
    }
    Ok(profile)
}

/// Independently decode a supplied observation profile, reconstruct the canonical profile
/// from a validated Psi module, and reject any changed association or non-canonical encoding.
pub fn verify_observation_profile(
    module: &TerminalModule,
    supplied: &[u8],
    expected_commitment: Option<SemanticFingerprint>,
) -> Result<ObservationProfile, ObservationProfileError> {
    let decoded = decode_observation_profile(supplied)?;
    check_expected_commitment(&decoded, expected_commitment)?;
    let derived = derive_observation_profile(module)?;
    compare_profiles(&decoded, &derived, supplied)?;
    Ok(decoded)
}

/// Same verification as [`verify_observation_profile`] for a module whose canonical
/// encoding and structural foundation have already been validated.
pub fn verify_observation_profile_for_validated_module(
    module: &TerminalModule,
    identity: TerminalPsiIdentity,
    supplied: &[u8],
    expected_commitment: Option<SemanticFingerprint>,
) -> Result<ObservationProfile, ObservationProfileError> {
    let decoded = decode_observation_profile(supplied)?;
    check_expected_commitment(&decoded, expected_commitment)?;
    let derived = derive_observation_profile_for_validated_module(module, identity)?;
    compare_profiles(&decoded, &derived, supplied)?;
    Ok(decoded)
}

fn check_expected_commitment(
    decoded: &ObservationProfile,
    expected_commitment: Option<SemanticFingerprint>,
) -> Result<(), ObservationProfileError> {
    if let Some(expected) = expected_commitment
        && decoded.identity.program_fingerprint != expected
    {
        return Err(ObservationProfileError::ExpectedCommitmentMismatch {
            expected,
            actual: decoded.identity.program_fingerprint,
        });
    }
    Ok(())
}

fn compare_profiles(
    decoded: &ObservationProfile,
    derived: &ObservationProfile,
    supplied: &[u8],
) -> Result<(), ObservationProfileError> {
    if decoded.identity.vocabulary_marker != derived.identity.vocabulary_marker {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::Vocabulary,
        ));
    }
    if decoded.identity.program_fingerprint != derived.identity.program_fingerprint {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::ModuleCommitment,
        ));
    }
    if decoded.root != derived.root {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::RootRow,
        ));
    }
    if decoded.crash_sites != derived.crash_sites {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::CrashSites,
        ));
    }
    if decoded.boundary_crash_sites != derived.boundary_crash_sites {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::BoundaryCrashSites,
        ));
    }
    if decoded.operation_crash_sites != derived.operation_crash_sites {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::OperationCrashSites,
        ));
    }
    if decoded.external_event_sites != derived.external_event_sites {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::ExternalEventSites,
        ));
    }
    if decoded.terminal_external_sites != derived.terminal_external_sites {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::TerminalExternalSites,
        ));
    }
    if encode_observation_profile(derived)? != supplied {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::CanonicalEncoding,
        ));
    }
    Ok(())
}

fn validate_profile(profile: &ObservationProfile) -> Result<(), ObservationProfileError> {
    if profile.identity.program_fingerprint.as_bytes() == &[0; 32] {
        return Err(ObservationProfileError::ZeroModuleCommitment);
    }
    validate_inputs(&profile.root.inputs)?;
    validate_result(&profile.root.result)?;
    require_strict_order(&profile.crash_sites, |row| row.site, "crash edges")?;
    for row in &profile.boundary_crash_sites {
        if row.identity.is_empty() {
            return Err(ObservationProfileError::EmptyPublicIdentity(
                "boundary crash",
            ));
        }
        if !crash_routes_are_canonical(std::slice::from_ref(&row.route))
            || validate_crash_route_predicates(std::slice::from_ref(&row.route)).is_err()
        {
            return Err(ObservationProfileError::NonCanonicalCrashRoute);
        }
    }
    require_strict_order(
        &profile.boundary_crash_sites,
        |row| (row.site, cause_tag(row.route.cause)),
        "boundary crash sites",
    )?;
    for row in &profile.operation_crash_sites {
        if row.cause != CrashCause::Trap {
            return Err(ObservationProfileError::UnsupportedCauseInTrappingOperation(row.cause));
        }
        if let ObservationTrapDenotation::Integer {
            result, operand, ..
        } = row.denotation
        {
            require_fixed_integer(result)?;
            require_fixed_integer(operand)?;
        }
    }
    require_strict_order(
        &profile.operation_crash_sites,
        |row| row.site,
        "trapping operation sites",
    )?;
    for row in &profile.external_event_sites {
        match &row.kind {
            ObservationExternalEventKind::BoundaryCall { identity, .. } => {
                if identity.is_empty() {
                    return Err(ObservationProfileError::EmptyPublicIdentity("boundary"));
                }
            }
            ObservationExternalEventKind::PortWrite { identity, .. } => {
                if identity.is_empty() {
                    return Err(ObservationProfileError::EmptyPublicIdentity("port service"));
                }
                if row.arguments != port_write_arguments()
                    || row.result != ObservationResultSchema::Unit
                {
                    return Err(ObservationProfileError::InvalidPortWriteSchema);
                }
            }
        }
        validate_inputs(&row.arguments)?;
        validate_result(&row.result)?;
    }
    require_strict_order(
        &profile.external_event_sites,
        |row| row.site,
        "ordinary external-event sites",
    )?;
    for row in &profile.terminal_external_sites {
        if row.identity.is_empty() {
            return Err(ObservationProfileError::EmptyPublicIdentity(
                "external completion",
            ));
        }
        validate_inputs(&row.arguments)?;
        validate_external_completion_arguments(row.completion, &row.arguments)?;
    }
    require_strict_order(
        &profile.terminal_external_sites,
        |row| row.site,
        "terminal-external sites",
    )?;
    Ok(())
}

fn validate_inputs(inputs: &[ObservationInputSchema]) -> Result<(), ObservationProfileError> {
    for input in inputs {
        match input {
            ObservationInputSchema::Scalar(schema) => validate_scalar_type(schema.scalar_type)?,
            ObservationInputSchema::Structural(schema) => {
                if !strictly_increasing(schema.qualifications.iter().copied()) {
                    return Err(ObservationProfileError::InvalidStructuralSchema(
                        "structural observation qualifications must be in canonical order",
                    ));
                }
            }
        }
    }
    Ok(())
}

fn validate_result(result: &ObservationResultSchema) -> Result<(), ObservationProfileError> {
    match result {
        ObservationResultSchema::Unit => Ok(()),
        ObservationResultSchema::Scalar(schema) => validate_scalar_type(schema.scalar_type),
        ObservationResultSchema::Structural(schema) => {
            if !strictly_increasing(schema.qualifications.iter().copied()) {
                return Err(ObservationProfileError::InvalidStructuralSchema(
                    "structural observation qualifications must be in canonical order",
                ));
            }
            Ok(())
        }
    }
}

fn validate_external_completion_arguments(
    completion: ExternalCompletionKind,
    arguments: &[ObservationInputSchema],
) -> Result<(), ObservationProfileError> {
    let expected = [ObservationInputSchema::Scalar(ObservationScalarSchema {
        comparison: ObservationComparisonRule::Exact,
        scalar_type: external_completion_status_type(completion),
    })];
    if arguments != expected {
        return Err(ObservationProfileError::InvalidExternalCompletionSchema);
    }
    Ok(())
}

fn require_strict_order<T, K: Ord>(
    rows: &[T],
    key: impl Fn(&T) -> K,
    group: &'static str,
) -> Result<(), ObservationProfileError> {
    for pair in rows.windows(2) {
        let left = key(&pair[0]);
        let right = key(&pair[1]);
        match left.cmp(&right) {
            std::cmp::Ordering::Less => {}
            std::cmp::Ordering::Equal => {
                return Err(ObservationProfileError::DuplicateSite(group));
            }
            std::cmp::Ordering::Greater => {
                return Err(ObservationProfileError::NonCanonicalOrder(group));
            }
        }
    }
    Ok(())
}

fn encode_edge_site(out: &mut Writer, site: ObservationEdgeSite) {
    out.id(site.machine);
    out.id(site.block);
    out.id(site.edge);
}

fn decode_edge_site(
    reader: &mut Reader<'_>,
) -> Result<ObservationEdgeSite, ObservationProfileError> {
    Ok(ObservationEdgeSite {
        machine: reader.id("observation MachineId")?,
        block: reader.id("observation BlockId")?,
        edge: reader.id("observation EdgeId")?,
    })
}

fn encode_operation_site(out: &mut Writer, site: ObservationOperationSite) {
    out.id(site.machine);
    out.id(site.block);
    out.id(site.operation);
}

fn decode_operation_site(
    reader: &mut Reader<'_>,
) -> Result<ObservationOperationSite, ObservationProfileError> {
    Ok(ObservationOperationSite {
        machine: reader.id("observation MachineId")?,
        block: reader.id("observation BlockId")?,
        operation: reader.id("observation OperationId")?,
    })
}

fn encode_inputs(
    out: &mut Writer,
    inputs: &[ObservationInputSchema],
) -> Result<(), ObservationProfileError> {
    out.len("observation inputs", inputs.len())?;
    for input in inputs {
        match input {
            ObservationInputSchema::Scalar(schema) => {
                out.u8(1);
                encode_scalar_schema(out, *schema)?;
            }
            ObservationInputSchema::Structural(schema) => {
                out.u8(2);
                encode_structural_schema(out, schema)?;
            }
        }
    }
    Ok(())
}

fn decode_inputs(
    reader: &mut Reader<'_>,
) -> Result<Vec<ObservationInputSchema>, ObservationProfileError> {
    let count = bounded_count(reader, 3)?;
    let mut inputs = Vec::with_capacity(count);
    for _ in 0..count {
        inputs.push(decode_input_schema(reader)?);
    }
    Ok(inputs)
}

pub(crate) fn decode_input_schema(
    reader: &mut Reader<'_>,
) -> Result<ObservationInputSchema, ObservationProfileError> {
    match reader.u8()? {
        1 => Ok(ObservationInputSchema::Scalar(decode_scalar_schema(
            reader,
        )?)),
        2 => Ok(ObservationInputSchema::Structural(
            decode_structural_schema(reader)?,
        )),
        tag => Err(ObservationProfileError::InvalidTag(
            "ObservationInputSchema",
            tag,
        )),
    }
}

fn encode_result(
    out: &mut Writer,
    result: &ObservationResultSchema,
) -> Result<(), ObservationProfileError> {
    match result {
        ObservationResultSchema::Unit => {
            out.u8(1);
            Ok(())
        }
        ObservationResultSchema::Scalar(schema) => {
            out.u8(2);
            encode_scalar_schema(out, *schema)
        }
        ObservationResultSchema::Structural(schema) => {
            out.u8(3);
            encode_structural_schema(out, schema)
        }
    }
}

pub(crate) fn decode_result(
    reader: &mut Reader<'_>,
) -> Result<ObservationResultSchema, ObservationProfileError> {
    match reader.u8()? {
        1 => Ok(ObservationResultSchema::Unit),
        2 => Ok(ObservationResultSchema::Scalar(decode_scalar_schema(
            reader,
        )?)),
        3 => Ok(ObservationResultSchema::Structural(
            decode_structural_schema(reader)?,
        )),
        tag => Err(ObservationProfileError::InvalidTag(
            "ObservationResultSchema",
            tag,
        )),
    }
}

fn encode_comparison(out: &mut Writer, rule: ObservationComparisonRule) {
    out.u8(match rule {
        ObservationComparisonRule::Exact => 1,
    });
}

pub(crate) fn decode_comparison(
    reader: &mut Reader<'_>,
) -> Result<ObservationComparisonRule, ObservationProfileError> {
    match reader.u8()? {
        1 => Ok(ObservationComparisonRule::Exact),
        tag => Err(ObservationProfileError::InvalidTag(
            "ObservationComparisonRule",
            tag,
        )),
    }
}

fn encode_scalar_schema(
    out: &mut Writer,
    schema: ObservationScalarSchema,
) -> Result<(), ObservationProfileError> {
    validate_scalar_type(schema.scalar_type)?;
    encode_comparison(out, schema.comparison);
    encode_scalar_type(out, schema.scalar_type)?;
    Ok(())
}

fn decode_scalar_schema(
    reader: &mut Reader<'_>,
) -> Result<ObservationScalarSchema, ObservationProfileError> {
    let comparison = decode_comparison(reader)?;
    let scalar_type = decode_scalar_type(reader)?;
    validate_scalar_type(scalar_type)?;
    Ok(ObservationScalarSchema {
        comparison,
        scalar_type,
    })
}

fn encode_structural_schema(
    out: &mut Writer,
    schema: &ObservationStructuralSchema,
) -> Result<(), ObservationProfileError> {
    encode_comparison(out, schema.comparison);
    out.id(schema.structural_type);
    encode_multiplicity(out, schema.multiplicity);
    encode_structural_access(out, schema.access);
    out.ids("observation qualifications", &schema.qualifications)?;
    out.u32(0);
    Ok(())
}

fn decode_structural_schema(
    reader: &mut Reader<'_>,
) -> Result<ObservationStructuralSchema, ObservationProfileError> {
    let comparison = decode_comparison(reader)?;
    let structural_type = reader.id("observation StructuralTypeId")?;
    let multiplicity = decode_multiplicity(reader)?;
    let access = decode_structural_access(reader)?;
    let qualification_count = bounded_count(reader, 8)?;
    let mut qualifications = Vec::with_capacity(qualification_count);
    for _ in 0..qualification_count {
        qualifications.push(reader.id("observation StructuralDomainId")?);
    }
    if !strictly_increasing(qualifications.iter().copied()) {
        return Err(ObservationProfileError::InvalidStructuralSchema(
            "structural observation qualifications must be in canonical order",
        ));
    }
    let projected = reader.count()?;
    if projected != 0 {
        return Err(ObservationProfileError::NonZeroProjectedQualifications(
            projected,
        ));
    }
    Ok(ObservationStructuralSchema {
        comparison,
        structural_type,
        multiplicity,
        access,
        qualifications,
    })
}

fn encode_fixed_integer(out: &mut Writer, ty: IntegerType) -> Result<(), ObservationProfileError> {
    require_fixed_integer(ty)?;
    encode_integer_type(out, ty)?;
    Ok(())
}

fn decode_fixed_integer(reader: &mut Reader<'_>) -> Result<IntegerType, ObservationProfileError> {
    let ty = decode_integer_type(reader)?;
    require_fixed_integer(ty)?;
    Ok(ty)
}

fn encode_trap_denotation(
    out: &mut Writer,
    denotation: ObservationTrapDenotation,
) -> Result<(), ObservationProfileError> {
    match denotation {
        ObservationTrapDenotation::Integer {
            primitive,
            result,
            operand,
        } => {
            out.u8(match primitive {
                TrappingIntegerPrimitive::Add => 1,
                TrappingIntegerPrimitive::Subtract => 2,
                TrappingIntegerPrimitive::Multiply => 3,
                TrappingIntegerPrimitive::Divide => 4,
                TrappingIntegerPrimitive::Remainder => 5,
                TrappingIntegerPrimitive::ShiftLeft => 6,
                TrappingIntegerPrimitive::ShiftRight => 7,
                TrappingIntegerPrimitive::Convert => 8,
            });
            encode_fixed_integer(out, result)?;
            encode_fixed_integer(out, operand)
        }
        ObservationTrapDenotation::NonFiniteFloat(format) => {
            out.u8(9);
            encode_ieee_float_format(out, format);
            Ok(())
        }
    }
}

pub(crate) fn decode_trap_denotation(
    reader: &mut Reader<'_>,
) -> Result<ObservationTrapDenotation, ObservationProfileError> {
    let primitive = match reader.u8()? {
        1 => TrappingIntegerPrimitive::Add,
        2 => TrappingIntegerPrimitive::Subtract,
        3 => TrappingIntegerPrimitive::Multiply,
        4 => TrappingIntegerPrimitive::Divide,
        5 => TrappingIntegerPrimitive::Remainder,
        6 => TrappingIntegerPrimitive::ShiftLeft,
        7 => TrappingIntegerPrimitive::ShiftRight,
        8 => TrappingIntegerPrimitive::Convert,
        9 => {
            return Ok(ObservationTrapDenotation::NonFiniteFloat(
                decode_ieee_float_format(reader)?,
            ));
        }
        tag => {
            return Err(ObservationProfileError::InvalidTag(
                "ObservationTrapDenotation",
                tag,
            ));
        }
    };
    let result = decode_fixed_integer(reader)?;
    let operand = decode_fixed_integer(reader)?;
    Ok(ObservationTrapDenotation::Integer {
        primitive,
        result,
        operand,
    })
}

pub(crate) fn decode_event_kind(
    reader: &mut Reader<'_>,
) -> Result<ObservationExternalEventKind, ObservationProfileError> {
    match reader.u8()? {
        1 => {
            let boundary = reader.id("observation BoundaryMachineId")?;
            let identity = decode_public_identity(reader, "boundary")?;
            Ok(ObservationExternalEventKind::BoundaryCall { boundary, identity })
        }
        2 => {
            let service = reader.id("observation ServiceId")?;
            let identity = decode_public_identity(reader, "port service")?;
            Ok(ObservationExternalEventKind::PortWrite { service, identity })
        }
        tag => Err(ObservationProfileError::InvalidTag(
            "ObservationExternalEventKind",
            tag,
        )),
    }
}

fn encode_external_completion_kind(out: &mut Writer, kind: ExternalCompletionKind) {
    out.u8(match kind {
        ExternalCompletionKind::ProcessExit => 1,
    });
}

pub(crate) fn decode_external_completion_kind(
    reader: &mut Reader<'_>,
) -> Result<ExternalCompletionKind, ObservationProfileError> {
    match reader.u8()? {
        1 => Ok(ExternalCompletionKind::ProcessExit),
        tag => Err(ObservationProfileError::InvalidTag(
            "ObservationExternalCompletionKind",
            tag,
        )),
    }
}

pub(crate) fn decode_row_group(
    reader: &mut Reader<'_>,
) -> Result<ObservationRowGroup, ObservationProfileError> {
    match reader.u8()? {
        1 => Ok(ObservationRowGroup::Entry),
        2 => Ok(ObservationRowGroup::CrashEdge),
        3 => Ok(ObservationRowGroup::OrdinaryEvent),
        4 => Ok(ObservationRowGroup::BoundaryCrash),
        5 => Ok(ObservationRowGroup::TrappingOperation),
        6 => Ok(ObservationRowGroup::ExternalTermination),
        tag => Err(ObservationProfileError::InvalidTag(
            "ObservationRowGroup",
            tag,
        )),
    }
}

fn expect_row_group(
    reader: &mut Reader<'_>,
    expected: ObservationRowGroup,
) -> Result<(), ObservationProfileError> {
    let actual = decode_row_group(reader)?;
    if actual != expected {
        return Err(ObservationProfileError::UnexpectedRowTag {
            group: expected.label(),
            expected: expected.tag(),
            actual: actual.tag(),
        });
    }
    Ok(())
}

fn decode_public_identity(
    reader: &mut Reader<'_>,
    label: &'static str,
) -> Result<String, ObservationProfileError> {
    let text = reader.string("public observation identity")?;
    if text.is_empty() {
        return Err(ObservationProfileError::EmptyPublicIdentity(label));
    }
    Ok(text)
}
