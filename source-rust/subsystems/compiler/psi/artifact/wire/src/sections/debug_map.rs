// Canonical `PSIDBG\0\0` wire codec and module-bound validator for `TerminalDebugMap` sections.

use terminal_psi::{SemanticFingerprint, TerminalModule, TerminalPsiIdentity, VocabularyMarker};

pub use super::debug_map_records::{
    DebugFileId, DebugSite, DebugSourceDigest, DebugSourceFile, DebugSourceOrigin, DebugSourceSpan,
    DebugSubject, TerminalDebugMap,
};
use crate::sections::semantic_module::wire::{Reader, Writer, bounded_count, strictly_increasing};
use crate::{CodecError, terminal_psi_identity};

// @Volatile: magic, format marker, and digest domain are part of the `PSIDBG\0\0` wire contract.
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

fn read_header(reader: &mut Reader<'_>) -> Result<TerminalPsiIdentity, DebugMapError> {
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
    Ok(TerminalPsiIdentity {
        vocabulary_marker,
        program_fingerprint,
    })
}

/// Rebind an already validated section after a constants-only change. All
/// debug subjects still identify the same rows in the same vocabulary.
pub fn rebind_debug_fingerprint(
    bytes: &[u8],
    expected: TerminalPsiIdentity,
    fingerprint: SemanticFingerprint,
) -> Result<std::sync::Arc<[u8]>, DebugMapError> {
    let mut reader = Reader::new(bytes);
    let actual = read_header(&mut reader)?;
    if actual != expected {
        return Err(DebugMapError::SemanticIdentityMismatch { expected, actual });
    }
    let end = bytes.len() - reader.remaining();
    let digest = fingerprint.as_bytes();
    let mut rebound = std::sync::Arc::<[u8]>::from(bytes);
    std::sync::Arc::get_mut(&mut rebound).expect("fresh debug section")[end - digest.len()..end]
        .copy_from_slice(digest);
    Ok(rebound)
}

fn decode_section(
    module: &TerminalModule,
    bytes: &[u8],
) -> Result<TerminalDebugMap, DebugMapError> {
    let mut reader = Reader::new(bytes);
    let semantic = read_header(&mut reader)?;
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
            path: reader.string("debug source path")?.into(),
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
        semantic,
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
    // Small debug maps scan the module directly to avoid allocating sorted ID tables;
    // larger maps lazily build per-kind sorted slices on first lookup.
    let mut subject_index = (debug_map.sites.len() > 8).then(ModuleSubjectIndex::default);
    for site in &debug_map.sites {
        let file_index = find_debug_file_index(&debug_map.files, site.span.file)
            .ok_or(DebugMapError::UnknownFile(site.span.file))?;
        let file = &debug_map.files[file_index];
        if site.span.start > site.span.end || site.span.end > file.byte_len {
            return Err(DebugMapError::InvalidSpan(site.span));
        }
        let exists = match subject_index.as_mut() {
            Some(index) => index.contains(module, site.subject),
            None => subject_exists(module, site.subject),
        };
        if !exists {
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

#[derive(Default)]
struct ModuleSubjectIndex {
    blocks: Option<Vec<semantic_vocabulary::BlockId>>,
    operations: Option<Vec<semantic_vocabulary::OperationId>>,
    edges: Option<Vec<semantic_vocabulary::EdgeId>>,
    values: Option<Vec<semantic_vocabulary::ValueId>>,
    machine_contracts: Option<Vec<semantic_vocabulary::ContractId>>,
    obligations: Option<Vec<semantic_vocabulary::ObligationId>>,
    places: Option<Vec<semantic_vocabulary::PlaceId>>,
}

impl ModuleSubjectIndex {
    fn contains(&mut self, module: &TerminalModule, subject: DebugSubject) -> bool {
        match subject {
            DebugSubject::Machine(id) => module.machine(id).is_some(),
            DebugSubject::Block(id) => {
                let ids = self.blocks.get_or_insert_with(|| {
                    let mut ids = Vec::new();
                    for (slot, machine) in module.machines.iter().enumerate() {
                        if let Some((slab, span)) = module.machine_body(slot) {
                            ids.extend(
                                (0..slab.blocks(span).len())
                                    .map(|position| slab.block_fields(span, position).id),
                            );
                        } else {
                            ids.extend(machine.blocks.iter().map(|block| block.id));
                        }
                    }
                    finalize_sorted(&mut ids);
                    ids
                });
                contains_id(ids, id, id.get())
            }
            DebugSubject::Operation(id) => {
                let ids = self.operations.get_or_insert_with(|| {
                    let mut ids = Vec::new();
                    for (slot, machine) in module.machines.iter().enumerate() {
                        if let Some((slab, span)) = module.machine_body(slot) {
                            ids.extend(slab.ops(span).iter().map(|op| op.header(slab).id));
                        } else {
                            ids.extend(
                                machine
                                    .blocks
                                    .iter()
                                    .flat_map(|block| &block.operations)
                                    .map(|operation| operation.id),
                            );
                        }
                    }
                    finalize_sorted(&mut ids);
                    ids
                });
                contains_id(ids, id, id.get())
            }
            DebugSubject::Edge(id) => {
                let ids = self.edges.get_or_insert_with(|| {
                    let mut ids = Vec::new();
                    for (slot, machine) in module.machines.iter().enumerate() {
                        if let Some((slab, span)) = module.machine_body(slot) {
                            for row in slab.blocks(span) {
                                ids.extend(slab.terminator(row).decode_terminator(slab).edges());
                            }
                        } else {
                            ids.extend(
                                machine
                                    .blocks
                                    .iter()
                                    .flat_map(|block| block.terminator.edges()),
                            );
                        }
                    }
                    finalize_sorted(&mut ids);
                    ids
                });
                contains_id(ids, id, id.get())
            }
            DebugSubject::Value(id) => {
                let ids = self.values.get_or_insert_with(|| {
                    let mut ids = Vec::new();
                    for (slot, machine) in module.machines.iter().enumerate() {
                        if let Some(result) = machine.result.scalar() {
                            ids.push(result.id);
                        }
                        ids.extend(machine.parameters.iter().map(|value| value.id));
                        if let Some((slab, span)) = module.machine_body(slot) {
                            for (position, row) in slab.blocks(span).iter().enumerate() {
                                let fields = slab.block_fields(span, position);
                                ids.extend(fields.parameters.iter().map(|value| value.id));
                                for operation in slab.block_ops(row) {
                                    if let terminal_psi::machines::body_slab::ResultFields::Scalar(
                                        result,
                                    ) = operation.header(slab).result
                                    {
                                        ids.push(result.id);
                                    }
                                }
                            }
                        } else {
                            for block in &machine.blocks {
                                ids.extend(block.parameters.iter().map(|value| value.id));
                                for operation in &block.operations {
                                    if let Some(result) = operation.result.scalar() {
                                        ids.push(result.id);
                                    }
                                }
                            }
                        }
                    }
                    finalize_sorted(&mut ids);
                    ids
                });
                contains_id(ids, id, id.get())
            }
            DebugSubject::Contract(id) => {
                if module.declaration_contract(id).is_some() {
                    return true;
                }
                let ids = self.machine_contracts.get_or_insert_with(|| {
                    let mut ids: Vec<_> = module
                        .machines
                        .iter()
                        .map(|machine| machine.contract.id)
                        .collect();
                    finalize_sorted(&mut ids);
                    ids
                });
                contains_id(ids, id, id.get())
            }
            DebugSubject::Obligation(id) => {
                let ids = self.obligations.get_or_insert_with(|| {
                    let mut ids: Vec<_> = module
                        .machines
                        .iter()
                        .flat_map(|machine| &machine.contract.ensures)
                        .map(|clause| clause.obligation)
                        .collect();
                    finalize_sorted(&mut ids);
                    ids
                });
                contains_id(ids, id, id.get())
            }
            DebugSubject::Place(id) => {
                let ids = self.places.get_or_insert_with(|| {
                    let mut ids: Vec<_> = module
                        .machines
                        .iter()
                        .flat_map(|machine| &machine.structural_places)
                        .map(|place| place.id)
                        .collect();
                    finalize_sorted(&mut ids);
                    ids
                });
                contains_id(ids, id, id.get())
            }
            DebugSubject::Claim { .. } => subject_exists(module, subject),
        }
    }
}

fn find_debug_file_index(files: &[DebugSourceFile], target: DebugFileId) -> Option<usize> {
    crate::sorted_lookup::find_dense_index_by_key(
        files,
        target,
        |file| file.id,
        |id| u64::from(id.get()),
    )
}

fn contains_id<T: Copy + Ord>(ids: &[T], target: T, raw: u64) -> bool {
    if let Some(slot) = raw
        .checked_sub(1)
        .and_then(|value| usize::try_from(value).ok())
        && ids.get(slot) == Some(&target)
    {
        return true;
    }
    crate::sorted_lookup::contains_sorted(ids, &target)
}

fn finalize_sorted<T: Ord>(values: &mut [T]) {
    if values.len() > 1 && !values.is_sorted() {
        values.sort_unstable();
    }
}

fn subject_exists(module: &TerminalModule, subject: DebugSubject) -> bool {
    match subject {
        DebugSubject::Machine(id) => module.machine(id).is_some(),
        DebugSubject::Block(id) => module.machines.iter().enumerate().any(|(slot, machine)| {
            if let Some((slab, span)) = module.machine_body(slot) {
                (0..slab.blocks(span).len())
                    .any(|position| slab.block_fields(span, position).id == id)
            } else {
                machine.blocks.iter().any(|block| block.id == id)
            }
        }),
        DebugSubject::Operation(id) => module.machines.iter().enumerate().any(|(slot, machine)| {
            if let Some((slab, span)) = module.machine_body(slot) {
                slab.ops(span).iter().any(|op| op.header(slab).id == id)
            } else {
                machine
                    .blocks
                    .iter()
                    .flat_map(|block| &block.operations)
                    .any(|operation| operation.id == id)
            }
        }),
        DebugSubject::Edge(id) => module.machines.iter().enumerate().any(|(slot, machine)| {
            if let Some((slab, span)) = module.machine_body(slot) {
                slab.blocks(span).iter().any(|row| {
                    slab.terminator(row)
                        .decode_terminator(slab)
                        .edges()
                        .any(|edge| edge == id)
                })
            } else {
                machine
                    .blocks
                    .iter()
                    .any(|block| block.terminator.edges().any(|edge| edge == id))
            }
        }),
        DebugSubject::Value(id) => module.machines.iter().enumerate().any(|(slot, machine)| {
            machine
                .result
                .scalar()
                .is_some_and(|result| result.id == id)
                || machine.parameters.iter().any(|value| value.id == id)
                || if let Some((slab, span)) = module.machine_body(slot) {
                    slab.blocks(span).iter().enumerate().any(|(position, row)| {
                        slab.block_fields(span, position)
                            .parameters
                            .iter()
                            .any(|value| value.id == id)
                            || slab.block_ops(row).iter().any(|operation| {
                                matches!(
                                    operation.header(slab).result,
                                    terminal_psi::machines::body_slab::ResultFields::Scalar(result)
                                        if result.id == id
                                )
                            })
                    })
                } else {
                    machine.blocks.iter().any(|block| {
                        block.parameters.iter().any(|value| value.id == id)
                            || block.operations.iter().any(|operation| {
                                operation
                                    .result
                                    .scalar()
                                    .is_some_and(|result| result.id == id)
                            })
                    })
                }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::semantic_module::entry_tests::{identity_table, unit_machine};
    use semantic_vocabulary::{
        BlockId, ContractId, EdgeId, MachineId, ObligationId, OperationId, PlaceId, ValueId,
    };

    #[test]
    fn indexed_debug_map_validation_matches_subjects_and_rejects_unknowns() {
        let machine_1 = MachineId::new(1).unwrap();
        let machine_2 = MachineId::new(2).unwrap();
        let machine_3 = MachineId::new(3).unwrap();
        let mut module = TerminalModule::for_entry(machine_1);
        module.identities = identity_table(2);
        for (raw_id, machine_id) in [(1u64, machine_1), (2u64, machine_2), (3u64, machine_3)] {
            let mut machine = unit_machine(machine_id);
            let block_id = BlockId::new(raw_id).unwrap();
            machine.entry = block_id;
            machine.blocks[0].id = block_id;
            machine.blocks[0].terminator = terminal_psi::Terminator::ReturnUnit {
                edge: EdgeId::new(raw_id).unwrap(),
                cleanup_actions: Vec::new().into(),
            };
            machine.contract.id = ContractId::new(raw_id).unwrap();
            module.machines.push(machine);
        }
        let semantic = terminal_psi_identity(&module).expect("module encodes");
        let file_id = DebugFileId::new(1).unwrap();
        let span = DebugSourceSpan {
            file: file_id,
            start: 0,
            end: 4,
        };
        let files = vec![DebugSourceFile {
            id: file_id,
            origin: DebugSourceOrigin::User,
            byte_len: 16,
            digest: source_digest(b"machine main() {}"),
            path: "main.omg".into(),
        }];
        let mut sites = Vec::new();
        for raw_id in 1u64..=3 {
            sites.push(DebugSite {
                subject: DebugSubject::Machine(MachineId::new(raw_id).unwrap()),
                span,
            });
            sites.push(DebugSite {
                subject: DebugSubject::Block(BlockId::new(raw_id).unwrap()),
                span,
            });
            sites.push(DebugSite {
                subject: DebugSubject::Edge(EdgeId::new(raw_id).unwrap()),
                span,
            });
            sites.push(DebugSite {
                subject: DebugSubject::Contract(ContractId::new(raw_id).unwrap()),
                span,
            });
        }
        sites.sort_unstable_by_key(|site| site.subject);
        assert_eq!(sites.len(), 12);
        let debug_map = TerminalDebugMap {
            semantic,
            files: files.clone(),
            sites: sites.clone(),
        };
        let encoded = encode_debug_map(&module, &debug_map).expect("valid indexed debug map");
        let decoded = decode_debug_map(&module, &encoded).expect("decode indexed debug map");
        assert_eq!(decoded, debug_map);

        for missing in [
            DebugSubject::Block(BlockId::new(99).unwrap()),
            DebugSubject::Operation(OperationId::new(99).unwrap()),
            DebugSubject::Edge(EdgeId::new(99).unwrap()),
            DebugSubject::Value(ValueId::new(99).unwrap()),
            DebugSubject::Contract(ContractId::new(99).unwrap()),
            DebugSubject::Obligation(ObligationId::new(99).unwrap()),
            DebugSubject::Place(PlaceId::new(99).unwrap()),
        ] {
            let mut bad_sites = sites.clone();
            bad_sites.push(DebugSite {
                subject: missing,
                span,
            });
            bad_sites.sort_unstable_by_key(|site| site.subject);
            let bad_map = TerminalDebugMap {
                semantic,
                files: files.clone(),
                sites: bad_sites,
            };
            assert_eq!(
                validate_debug_map(&module, &bad_map),
                Err(DebugMapError::UnknownSubject(missing))
            );
        }
    }
}
