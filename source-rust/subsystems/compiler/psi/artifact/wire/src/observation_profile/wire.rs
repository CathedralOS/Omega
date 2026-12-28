// Canonical wire encoder, decoder, and structural validator for `omega.terminal.observation-profile.v2`.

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
    CrashCause, SemanticFingerprint, TerminalPsiIdentity, TrappingIntegerPrimitive,
    VocabularyMarker,
};

use super::derive::{
    external_completion_status_type, is_port_write_arguments, require_fixed_integer,
    validate_scalar_type,
};
use super::model::{
    OBSERVATION_PROFILE_DOMAIN, OBSERVATION_PROFILE_SCHEMA_VERSION, ObservationBoundaryCrashSite,
    ObservationComparisonRule, ObservationCrashSite, ObservationEdgeSite,
    ObservationExternalEventKind, ObservationExternalEventSite, ObservationInputSchema,
    ObservationOperationCrashSite, ObservationOperationSite, ObservationProfile,
    ObservationProfileError, ObservationResultSchema, ObservationRootRow, ObservationScalarSchema,
    ObservationStructuralSchema, ObservationTerminalExternalSite, ObservationTrapDenotation,
};

// @Volatile: row-group tags and `cause_tag` are part of the v2 wire format
// (`wiki/spec/terminal-psi/observations.md`); changing values breaks decoding.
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

fn encode_row_group<T>(
    output_writer: &mut Writer,
    label: &'static str,
    group: ObservationRowGroup,
    rows: &[T],
    mut write_row: impl FnMut(&mut Writer, &T) -> Result<(), ObservationProfileError>,
) -> Result<(), ObservationProfileError> {
    output_writer.len(label, rows.len())?;
    for row in rows {
        encode_row_group_tag(output_writer, group);
        write_row(output_writer, row)?;
    }
    Ok(())
}

fn decode_row_group_vec<T, K: Ord>(
    reader: &mut Reader<'_>,
    min_row_bytes: usize,
    group: ObservationRowGroup,
    order_label: &'static str,
    key: impl Fn(&T) -> K,
    mut read_row: impl FnMut(&mut Reader<'_>) -> Result<T, ObservationProfileError>,
) -> Result<Vec<T>, ObservationProfileError> {
    let count = bounded_count(reader, min_row_bytes)?;
    let mut rows = Vec::with_capacity(count);
    for _ in 0..count {
        expect_row_group(reader, group)?;
        rows.push(read_row(reader)?);
    }
    require_strict_order(&rows, key, order_label)?;
    Ok(rows)
}

fn validate_structural_qualifications(
    qualifications: &[semantic_vocabulary::StructuralDomainId],
) -> Result<(), ObservationProfileError> {
    if !strictly_increasing(qualifications.iter().copied()) {
        return Err(ObservationProfileError::InvalidStructuralSchema(
            "structural observation qualifications must be in canonical order",
        ));
    }
    Ok(())
}

/// Encode a canonical `ObservationProfile` into the `omega.terminal.observation-profile.v2` wire format.
pub fn encode_observation_profile(
    profile: &ObservationProfile,
) -> Result<Vec<u8>, ObservationProfileError> {
    validate_profile(profile)?;
    encode_validated_observation_profile(profile)
}

fn encode_validated_observation_profile(
    profile: &ObservationProfile,
) -> Result<Vec<u8>, ObservationProfileError> {
    let mut output_writer = Writer::default();
    output_writer.bytes(OBSERVATION_PROFILE_DOMAIN);
    output_writer.u16(OBSERVATION_PROFILE_SCHEMA_VERSION);
    output_writer.u16(profile.identity.vocabulary_marker.get());
    output_writer.bytes(profile.identity.program_fingerprint.as_bytes());

    // Group 2: mandatory single root row.
    output_writer.u32(1);
    output_writer.u8(ObservationRowGroup::Entry.tag());
    output_writer.id(profile.root.entry);
    encode_inputs(&mut output_writer, &profile.root.inputs)?;
    encode_result(&mut output_writer, &profile.root.result)?;

    // Group 3: crash edges.
    encode_row_group(
        &mut output_writer,
        "observation crash edges",
        ObservationRowGroup::CrashEdge,
        &profile.crash_sites,
        |writer, row| {
            encode_edge_site(writer, row.site);
            Cause::write(writer, &row.cause)?;
            Ok(())
        },
    )?;

    // Group 4: boundary crash sites.
    encode_row_group(
        &mut output_writer,
        "observation boundary crash sites",
        ObservationRowGroup::BoundaryCrash,
        &profile.boundary_crash_sites,
        |writer, row| {
            encode_operation_site(writer, row.site);
            writer.id(row.boundary);
            writer.string("public observation identity", &row.identity)?;
            Bucket::write(writer, &row.route)?;
            Ok(())
        },
    )?;

    // Group 5: operation crash sites.
    encode_row_group(
        &mut output_writer,
        "observation trapping operation sites",
        ObservationRowGroup::TrappingOperation,
        &profile.operation_crash_sites,
        |writer, row| {
            encode_operation_site(writer, row.site);
            Cause::write(writer, &row.cause)?;
            encode_trap_denotation(writer, row.denotation)
        },
    )?;

    // Group 6: ordinary external-event sites.
    encode_row_group(
        &mut output_writer,
        "observation ordinary external-event sites",
        ObservationRowGroup::OrdinaryEvent,
        &profile.external_event_sites,
        |writer, row| {
            encode_operation_site(writer, row.site);
            match &row.kind {
                ObservationExternalEventKind::BoundaryCall { boundary, identity } => {
                    writer.u8(1);
                    writer.id(*boundary);
                    writer.string("public observation identity", identity)?;
                }
                ObservationExternalEventKind::PortWrite { service, identity } => {
                    writer.u8(2);
                    writer.id(*service);
                    writer.string("public observation identity", identity)?;
                }
            }
            encode_inputs(writer, &row.arguments)?;
            encode_result(writer, &row.result)
        },
    )?;

    // Group 7: terminal-external sites (explicit count even when zero).
    encode_row_group(
        &mut output_writer,
        "observation terminal-external sites",
        ObservationRowGroup::ExternalTermination,
        &profile.terminal_external_sites,
        |writer, row| {
            encode_edge_site(writer, row.site);
            writer.id(row.requirement);
            writer.string("public observation identity", &row.identity)?;
            encode_external_completion_kind(writer, row.completion);
            encode_inputs(writer, &row.arguments)
        },
    )?;

    Ok(output_writer.finish())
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
    let root = ObservationRootRow {
        entry: reader.id("observation entry MachineId")?,
        inputs: decode_inputs(&mut reader)?,
        result: decode_result(&mut reader)?,
    };

    // Group 3: crash edges (1 tag + 24 coords + 1 cause = 26 bytes minimum per row).
    let crash_sites = decode_row_group_vec(
        &mut reader,
        26,
        ObservationRowGroup::CrashEdge,
        "crash edges",
        |row: &ObservationCrashSite| row.site,
        |reader| {
            Ok(ObservationCrashSite {
                site: decode_edge_site(reader)?,
                cause: Cause::read(reader)?,
            })
        },
    )?;

    // Group 4: boundary crash sites (1 tag + 24 coords + 8 id + 4 len + 1 cause + 4 alt count = 42 bytes min).
    let boundary_crash_sites = decode_row_group_vec(
        &mut reader,
        42,
        ObservationRowGroup::BoundaryCrash,
        "boundary crash sites",
        |row: &ObservationBoundaryCrashSite| (row.site, cause_tag(row.route.cause)),
        |reader| {
            let site = decode_operation_site(reader)?;
            let boundary = reader.id("observation BoundaryMachineId")?;
            let identity = decode_public_identity(reader, "boundary crash")?;
            let route = Bucket::read(reader)?;
            if !crash_routes_are_canonical(std::slice::from_ref(&route))
                || validate_crash_route_predicates(std::slice::from_ref(&route)).is_err()
            {
                return Err(ObservationProfileError::NonCanonicalCrashRoute);
            }
            Ok(ObservationBoundaryCrashSite {
                site,
                boundary,
                identity,
                route,
            })
        },
    )?;

    // Group 5: operation crash sites (1 tag + 24 coords + 1 cause + 1 denotation + 1 payload = 28 bytes min).
    let operation_crash_sites = decode_row_group_vec(
        &mut reader,
        28,
        ObservationRowGroup::TrappingOperation,
        "trapping operation sites",
        |row: &ObservationOperationCrashSite| row.site,
        |reader| {
            let site = decode_operation_site(reader)?;
            let cause = Cause::read(reader)?;
            if cause != CrashCause::Trap {
                return Err(ObservationProfileError::UnsupportedCauseInTrappingOperation(cause));
            }
            let denotation = decode_trap_denotation(reader)?;
            Ok(ObservationOperationCrashSite {
                site,
                cause,
                denotation,
            })
        },
    )?;

    // Group 6: ordinary external-event sites (1 tag + 24 coords + 1 kind + 8 id + 4 len + 4 args + 1 result = 43 bytes min).
    let external_event_sites = decode_row_group_vec(
        &mut reader,
        43,
        ObservationRowGroup::OrdinaryEvent,
        "ordinary external-event sites",
        |row: &ObservationExternalEventSite| row.site,
        |reader| {
            let site = decode_operation_site(reader)?;
            let kind = decode_event_kind(reader)?;
            let arguments = decode_inputs(reader)?;
            let result = decode_result(reader)?;
            if matches!(kind, ObservationExternalEventKind::PortWrite { .. })
                && (!is_port_write_arguments(&arguments) || result != ObservationResultSchema::Unit)
            {
                return Err(ObservationProfileError::InvalidPortWriteSchema);
            }
            Ok(ObservationExternalEventSite {
                site,
                kind,
                arguments,
                result,
            })
        },
    )?;

    // Group 7: terminal-external sites (1 tag + 24 coords + 8 id + 4 len + 1 completion + 4 args = 42 bytes min).
    let terminal_external_sites = decode_row_group_vec(
        &mut reader,
        42,
        ObservationRowGroup::ExternalTermination,
        "terminal-external sites",
        |row: &ObservationTerminalExternalSite| row.site,
        |reader| {
            let site = decode_edge_site(reader)?;
            let requirement = reader.id("observation external completion BoundaryMachineId")?;
            let identity = decode_public_identity(reader, "external completion")?;
            let completion = decode_external_completion_kind(reader)?;
            let arguments = decode_inputs(reader)?;
            validate_external_completion_arguments(completion, &arguments)?;
            Ok(ObservationTerminalExternalSite {
                site,
                requirement,
                identity,
                completion,
                arguments,
            })
        },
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
    // Re-encoding catches any non-canonical representation that still decoded cleanly
    // (for example, valid but non-minimal encodings in delegated sub-codecs).
    if encode_validated_observation_profile(&profile)? != bytes {
        return Err(ObservationProfileError::NonCanonicalEncoding);
    }
    Ok(profile)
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
                if !is_port_write_arguments(&row.arguments)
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
                validate_structural_qualifications(&schema.qualifications)?;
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
            validate_structural_qualifications(&schema.qualifications)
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
        match key(&pair[0]).cmp(&key(&pair[1])) {
            std::cmp::Ordering::Less => {}
            std::cmp::Ordering::Equal => return Err(ObservationProfileError::DuplicateSite(group)),
            std::cmp::Ordering::Greater => {
                return Err(ObservationProfileError::NonCanonicalOrder(group));
            }
        }
    }
    Ok(())
}

fn encode_edge_site(output_writer: &mut Writer, site: ObservationEdgeSite) {
    output_writer.id(site.machine);
    output_writer.id(site.block);
    output_writer.id(site.edge);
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

fn encode_operation_site(output_writer: &mut Writer, site: ObservationOperationSite) {
    output_writer.id(site.machine);
    output_writer.id(site.block);
    output_writer.id(site.operation);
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
    output_writer: &mut Writer,
    inputs: &[ObservationInputSchema],
) -> Result<(), ObservationProfileError> {
    output_writer.len("observation inputs", inputs.len())?;
    for input in inputs {
        match input {
            ObservationInputSchema::Scalar(schema) => {
                output_writer.u8(1);
                encode_scalar_schema(output_writer, *schema)?;
            }
            ObservationInputSchema::Structural(schema) => {
                output_writer.u8(2);
                encode_structural_schema(output_writer, schema)?;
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
    output_writer: &mut Writer,
    result: &ObservationResultSchema,
) -> Result<(), ObservationProfileError> {
    match result {
        ObservationResultSchema::Unit => {
            output_writer.u8(1);
            Ok(())
        }
        ObservationResultSchema::Scalar(schema) => {
            output_writer.u8(2);
            encode_scalar_schema(output_writer, *schema)
        }
        ObservationResultSchema::Structural(schema) => {
            output_writer.u8(3);
            encode_structural_schema(output_writer, schema)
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

macro_rules! observation_tag_enum {
    ($(
        $encode_fn:ident / $decode_fn:ident : $ty:ident, $label:literal {
            $($tag:literal => $variant:ident),+ $(,)?
        }
    )*) => {$(
        fn $encode_fn(output_writer: &mut Writer, value: $ty) {
            output_writer.u8(match value {
                $($ty::$variant => $tag,)+
            });
        }

        pub(crate) fn $decode_fn(
            reader: &mut Reader<'_>,
        ) -> Result<$ty, ObservationProfileError> {
            match reader.u8()? {
                $($tag => Ok($ty::$variant),)+
                tag => Err(ObservationProfileError::InvalidTag($label, tag)),
            }
        }
    )*};
}

observation_tag_enum! {
    encode_comparison / decode_comparison : ObservationComparisonRule, "ObservationComparisonRule" {
        1 => Exact,
    }
    encode_external_completion_kind / decode_external_completion_kind : ExternalCompletionKind, "ObservationExternalCompletionKind" {
        1 => ProcessExit,
    }
    encode_row_group_tag / decode_row_group : ObservationRowGroup, "ObservationRowGroup" {
        1 => Entry,
        2 => CrashEdge,
        3 => OrdinaryEvent,
        4 => BoundaryCrash,
        5 => TrappingOperation,
        6 => ExternalTermination,
    }
}

fn encode_scalar_schema(
    output_writer: &mut Writer,
    schema: ObservationScalarSchema,
) -> Result<(), ObservationProfileError> {
    validate_scalar_type(schema.scalar_type)?;
    encode_comparison(output_writer, schema.comparison);
    encode_scalar_type(output_writer, schema.scalar_type)?;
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
    output_writer: &mut Writer,
    schema: &ObservationStructuralSchema,
) -> Result<(), ObservationProfileError> {
    encode_comparison(output_writer, schema.comparison);
    output_writer.id(schema.structural_type);
    encode_multiplicity(output_writer, schema.multiplicity);
    encode_structural_access(output_writer, schema.access);
    output_writer.ids("observation qualifications", &schema.qualifications)?;
    // Projected qualification count: reserved as 0 in revision 2 so v2 profiles
    // commit only to whole-root qualifications.
    output_writer.u32(0);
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
    validate_structural_qualifications(&qualifications)?;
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

fn encode_fixed_integer(
    output_writer: &mut Writer,
    value_type: IntegerType,
) -> Result<(), ObservationProfileError> {
    require_fixed_integer(value_type)?;
    encode_integer_type(output_writer, value_type)?;
    Ok(())
}

fn decode_fixed_integer(reader: &mut Reader<'_>) -> Result<IntegerType, ObservationProfileError> {
    let value_type = decode_integer_type(reader)?;
    require_fixed_integer(value_type)?;
    Ok(value_type)
}

macro_rules! trapping_integer_primitive_tags {
    ($($tag:literal => $variant:ident),+ $(,)?) => {
        const fn trapping_primitive_tag(primitive: TrappingIntegerPrimitive) -> u8 {
            match primitive {
                $(TrappingIntegerPrimitive::$variant => $tag,)+
            }
        }

        fn decode_trapping_primitive_tag(tag: u8) -> Option<TrappingIntegerPrimitive> {
            match tag {
                $($tag => Some(TrappingIntegerPrimitive::$variant),)+
                _ => None,
            }
        }
    };
}

trapping_integer_primitive_tags! {
    1 => Add,
    2 => Subtract,
    3 => Multiply,
    4 => Divide,
    5 => Remainder,
    6 => ShiftLeft,
    7 => ShiftRight,
    8 => Convert,
}

fn encode_trap_denotation(
    output_writer: &mut Writer,
    denotation: ObservationTrapDenotation,
) -> Result<(), ObservationProfileError> {
    match denotation {
        ObservationTrapDenotation::Integer {
            primitive,
            result,
            operand,
        } => {
            output_writer.u8(trapping_primitive_tag(primitive));
            encode_fixed_integer(output_writer, result)?;
            encode_fixed_integer(output_writer, operand)
        }
        ObservationTrapDenotation::NonFiniteFloat(format) => {
            output_writer.u8(9);
            encode_ieee_float_format(output_writer, format);
            Ok(())
        }
    }
}

pub(crate) fn decode_trap_denotation(
    reader: &mut Reader<'_>,
) -> Result<ObservationTrapDenotation, ObservationProfileError> {
    let tag = reader.u8()?;
    if tag == 9 {
        return Ok(ObservationTrapDenotation::NonFiniteFloat(
            decode_ieee_float_format(reader)?,
        ));
    }
    let primitive = decode_trapping_primitive_tag(tag).ok_or(
        ObservationProfileError::InvalidTag("ObservationTrapDenotation", tag),
    )?;
    Ok(ObservationTrapDenotation::Integer {
        primitive,
        result: decode_fixed_integer(reader)?,
        operand: decode_fixed_integer(reader)?,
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
) -> Result<std::sync::Arc<str>, ObservationProfileError> {
    let text = reader.string("public observation identity")?;
    if text.is_empty() {
        return Err(ObservationProfileError::EmptyPublicIdentity(label));
    }
    Ok(text.into())
}
