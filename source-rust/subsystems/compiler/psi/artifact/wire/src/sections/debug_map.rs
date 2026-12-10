use terminal_psi::{SemanticFingerprint, TerminalModule, TerminalPsiIdentity, VocabularyMarker};

pub use super::debug_map_records::{
    DebugFileId, DebugSite, DebugSourceDigest, DebugSourceFile, DebugSourceOrigin, DebugSourceSpan,
    DebugSubject, TerminalDebugMap,
};
use crate::sections::semantic_module::wire::{Reader, Writer, bounded_count, strictly_increasing};
use crate::{CodecError, terminal_psi_identity};

const MAGIC: &[u8; 8] = b"PSIDBG\0\0";
const FORMAT_MARKER: u16 = 1;
const SOURCE_DIGEST_DOMAIN: &[u8] = b"psi-terminal-debug-source\0";

pub fn source_digest(source: &[u8]) -> DebugSourceDigest {
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(SOURCE_DIGEST_DOMAIN);
    digest.raw(
        &u64::try_from(source.len())
            .expect("source bytes fit the debug digest domain")
            .to_le_bytes(),
    );
    digest.raw(source);
    DebugSourceDigest::from_bytes(digest.finish())
}

pub fn encode_debug_map(
    module: &TerminalModule,
    debug_map: &TerminalDebugMap,
) -> Result<Vec<u8>, DebugMapError> {
    validate_debug_map(module, debug_map)?;
    encode_raw(debug_map)
}

pub fn decode_debug_map(
    module: &TerminalModule,
    bytes: &[u8],
) -> Result<TerminalDebugMap, DebugMapError> {
    decode_section(module, bytes)
}

impl TerminalDebugMap {
    /// The envelope retains these bytes after the receiver has checked every
    /// site, its module identity and the canonical encoding against the input.
    pub fn validated_section(
        module: &TerminalModule,
        bytes: &[u8],
    ) -> Result<Vec<u8>, DebugMapError> {
        decode_section(module, bytes)?;
        Ok(bytes.to_vec())
    }

    #[cfg(feature = "test-support")]
    pub fn validation_count() -> usize {
        DEBUG_VALIDATIONS.get()
    }

    #[cfg(feature = "test-support")]
    pub fn encode_unchecked(&self) -> Vec<u8> {
        encode_raw(self).unwrap()
    }
}

#[cfg(feature = "test-support")]
thread_local! {
    static DEBUG_VALIDATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn decode_section(
    module: &TerminalModule,
    bytes: &[u8],
) -> Result<TerminalDebugMap, DebugMapError> {
    let mut reader = Reader::new(bytes);
    if reader.take(MAGIC.len())? != MAGIC {
        return Err(DebugMapError::InvalidMagic);
    }
    let format_marker = reader.u16()?;
    if format_marker != FORMAT_MARKER {
        return Err(DebugMapError::UnsupportedFormatMarker(format_marker));
    }
    let vocabulary_marker_raw = reader.u16()?;
    let vocabulary_marker = VocabularyMarker::new(vocabulary_marker_raw).ok_or(
        DebugMapError::UnsupportedVocabularyMarker(vocabulary_marker_raw),
    )?;
    let program_fingerprint = SemanticFingerprint::from_bytes(reader.array()?);
    // Minimum DebugSourceFile: 4 (id) + 1 (origin) + 8 (byte_len) + 32 (digest) + 4 (path len) = 49 bytes.
    let file_count = bounded_count(&mut reader, 49).map_err(DebugMapError::from)?;
    let mut files = Vec::with_capacity(file_count);
    for _ in 0..file_count {
        let id = DebugFileId::new(reader.u32()?).ok_or(DebugMapError::ZeroFileIdentity)?;
        files.push(DebugSourceFile {
            id,
            origin: decode_source_origin(&mut reader)?,
            byte_len: reader.u64()?,
            digest: DebugSourceDigest::from_bytes(reader.array()?),
            path: reader.string("debug source path")?,
        });
    }
    // Minimum DebugSite: 1 (subject tag) + 8 (id) + 4 (file) + 8 (start) + 8 (end) = 29 bytes.
    let site_count = bounded_count(&mut reader, 29).map_err(DebugMapError::from)?;
    let mut sites = Vec::with_capacity(site_count);
    for _ in 0..site_count {
        let subject = decode_subject(&mut reader)?;
        let file = DebugFileId::new(reader.u32()?).ok_or(DebugMapError::ZeroFileIdentity)?;
        sites.push(DebugSite {
            subject,
            span: DebugSourceSpan {
                file,
                start: reader.u64()?,
                end: reader.u64()?,
            },
        });
    }
    if reader.remaining() != 0 {
        return Err(DebugMapError::TrailingBytes(reader.remaining()));
    }
    let debug_map = TerminalDebugMap {
        semantic: TerminalPsiIdentity {
            vocabulary_marker,
            program_fingerprint,
        },
        files,
        sites,
    };
    validate_debug_map(module, &debug_map)?;
    // Every field read above is bijective with `encode_raw` and `remaining == 0`.
    debug_assert_eq!(encode_raw(&debug_map).unwrap(), bytes);
    Ok(debug_map)
}

pub fn validate_debug_map(
    module: &TerminalModule,
    debug_map: &TerminalDebugMap,
) -> Result<(), DebugMapError> {
    #[cfg(feature = "test-support")]
    DEBUG_VALIDATIONS.set(DEBUG_VALIDATIONS.get() + 1);
    let expected = terminal_psi_identity(module)?;
    if debug_map.semantic != expected {
        return Err(DebugMapError::SemanticIdentityMismatch {
            expected,
            actual: debug_map.semantic,
        });
    }
    if !strictly_increasing(debug_map.files.iter().map(|file| file.id)) {
        return Err(DebugMapError::NonCanonicalOrder(
            "debug files by DebugFileId",
        ));
    }
    if !strictly_increasing(debug_map.sites.iter().map(|site| site.subject)) {
        return Err(DebugMapError::NonCanonicalOrder("debug sites by subject"));
    }
    for site in &debug_map.sites {
        let Ok(file_index) = debug_map
            .files
            .binary_search_by_key(&site.span.file, |file| file.id)
        else {
            return Err(DebugMapError::UnknownFile(site.span.file));
        };
        let file = &debug_map.files[file_index];
        if site.span.start > site.span.end || site.span.end > file.byte_len {
            return Err(DebugMapError::InvalidSpan(site.span));
        }
        if !subject_exists(module, site.subject) {
            return Err(DebugMapError::UnknownSubject(site.subject));
        }
    }
    Ok(())
}

fn encode_raw(debug_map: &TerminalDebugMap) -> Result<Vec<u8>, DebugMapError> {
    let mut writer = Writer::default();
    writer.bytes(MAGIC);
    writer.u16(FORMAT_MARKER);
    writer.u16(debug_map.semantic.vocabulary_marker.get());
    writer.bytes(debug_map.semantic.program_fingerprint.as_bytes());
    writer.len("debug source files", debug_map.files.len())?;
    for file in &debug_map.files {
        writer.u32(file.id.get());
        writer.u8(match file.origin {
            DebugSourceOrigin::User => 1,
            DebugSourceOrigin::Toolchain => 2,
        });
        writer.u64(file.byte_len);
        writer.bytes(file.digest.as_bytes());
        writer.string("debug source path", &file.path)?;
    }
    writer.len("debug sites", debug_map.sites.len())?;
    for site in &debug_map.sites {
        encode_subject(&mut writer, site.subject);
        writer.u32(site.span.file.get());
        writer.u64(site.span.start);
        writer.u64(site.span.end);
    }
    Ok(writer.finish())
}

macro_rules! debug_subject_codec {
    ($($tag:literal => $variant:ident ($label:literal)),* $(,)?) => {
        fn encode_subject(writer: &mut Writer, subject: DebugSubject) {
            match subject {
                $(DebugSubject::$variant(id) => { writer.u8($tag); writer.id(id); })*
                DebugSubject::Claim { machine, claim } => {
                    writer.u8(9);
                    writer.id(machine);
                    writer.id(claim);
                }
            }
        }

        pub(crate) fn decode_subject(reader: &mut Reader<'_>) -> Result<DebugSubject, DebugMapError> {
            Ok(match reader.u8()? {
                $($tag => DebugSubject::$variant(reader.id($label)?),)*
                9 => DebugSubject::Claim {
                    machine: reader.id("debug claim MachineId")?,
                    claim: reader.id("debug ClaimId")?,
                },
                tag => return Err(DebugMapError::InvalidTag("DebugSubject", tag)),
            })
        }
    };
}

debug_subject_codec! {
    1 => Machine("debug MachineId"),
    2 => Block("debug BlockId"),
    3 => Operation("debug OperationId"),
    4 => Edge("debug EdgeId"),
    5 => Value("debug ValueId"),
    6 => Contract("debug ContractId"),
    7 => Obligation("debug ObligationId"),
    8 => Place("debug PlaceId"),
}

pub(crate) fn decode_source_origin(
    reader: &mut Reader<'_>,
) -> Result<DebugSourceOrigin, DebugMapError> {
    Ok(match reader.u8()? {
        1 => DebugSourceOrigin::User,
        2 => DebugSourceOrigin::Toolchain,
        tag => return Err(DebugMapError::InvalidTag("DebugSourceOrigin", tag)),
    })
}

fn subject_exists(module: &TerminalModule, subject: DebugSubject) -> bool {
    match subject {
        DebugSubject::Machine(id) => module.machine(id).is_some(),
        DebugSubject::Block(id) => module.blocks().any(|block| block.id == id),
        DebugSubject::Operation(id) => module.operations().any(|operation| operation.id == id),
        DebugSubject::Edge(id) => module
            .blocks()
            .any(|block| block.terminator.edges().any(|edge| edge == id)),
        DebugSubject::Value(id) => module.machines.iter().any(|machine| {
            machine
                .result
                .scalar()
                .is_some_and(|result| result.id == id)
                || machine.parameters.iter().any(|value| value.id == id)
                || machine.blocks.iter().any(|block| {
                    block.parameters.iter().any(|value| value.id == id)
                        || block.operations.iter().any(|operation| {
                            operation
                                .result
                                .scalar()
                                .is_some_and(|result| result.id == id)
                        })
                })
        }),
        DebugSubject::Contract(id) => {
            module.declaration_contract(id).is_some()
                || module
                    .machines
                    .iter()
                    .any(|machine| machine.contract.id == id)
        }
        DebugSubject::Obligation(id) => module
            .machines
            .iter()
            .flat_map(|machine| &machine.contract.ensures)
            .any(|clause| clause.obligation == id),
        DebugSubject::Place(id) => module
            .machines
            .iter()
            .flat_map(|machine| &machine.structural_places)
            .any(|place| place.id == id),
        DebugSubject::Claim { machine, claim } => module.machine(machine).is_some_and(|machine| {
            machine
                .content_entry_claims
                .iter()
                .any(|binding| binding.claim == claim)
                || machine
                    .content_identity_reshuffles
                    .iter()
                    .any(|reshuffle| reshuffle.claim == claim)
                || machine
                    .content_partition_compositions
                    .iter()
                    .any(|composition| composition.input_claims.contains(&claim))
        }),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DebugMapError {
    Codec(CodecError),
    InvalidMagic,
    UnsupportedFormatMarker(u16),
    UnsupportedVocabularyMarker(u16),
    ZeroFileIdentity,
    InvalidTag(&'static str, u8),
    TrailingBytes(usize),
    NonCanonicalOrder(&'static str),
    NonCanonicalEncoding,
    SemanticIdentityMismatch {
        expected: TerminalPsiIdentity,
        actual: TerminalPsiIdentity,
    },
    UnknownFile(DebugFileId),
    InvalidSpan(DebugSourceSpan),
    UnknownSubject(DebugSubject),
}

impl From<CodecError> for DebugMapError {
    fn from(error: CodecError) -> Self {
        Self::Codec(error)
    }
}

impl std::fmt::Display for DebugMapError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{self:?}")
    }
}

impl std::error::Error for DebugMapError {}
