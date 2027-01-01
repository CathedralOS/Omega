// Canonical `PSITERM\0` semantic-module wire entry points and receiving-host validation pipeline.
//
// We own `encode_module`, `decode_module`, `decode_closed_parts_within`,
// `prepare_received_execution_within`, `semantic_fingerprint`, and
// `terminal_psi_identity`. Encoding validates scalar qualifications and
// canonical table ordering before emitting the closed byte stream and
// recording callable types. Decoding charges the receiving host's `LoadAccount`
// up front for input bytes and decoded positions, checks `MAGIC` and
// `FORMAT_MARKER`, temporarily hides opaque storage shapes while running one
// shared `ModuleAnalyses` pass plus structural foundation, identity-formation,
// and received theorem-citation checks, restores opaque storage, and binds
// every `ObligationEvidenceSeal` to its site.

// Scope boundary: decoding checks canonical wire form, structural foundation,
// and seal bindings only; it does not re-decide lowered-form judgments or
// grant execution authority. Hosts authorizing a received artifact for
// execution call `prepare_received_execution` (or `_within`) once to check
// structural qualifications and external-completion providers with opaque
// storage hidden. Portable `encode_module` refuses modules carrying an
// invocation scope.

// Provenance: wire grammar and tag tables are specified in `encoding.md`
// beside this crate. Regression tests for format markers, bounded counts,
// providers, and structural/opaque invariants live in `entry_tests.rs` and
// `tests/`.

pub(crate) use crate::block_wire;
pub(crate) use crate::foundation_validation as module_foundation_validation;
pub(crate) use crate::module_wire;
pub(crate) use crate::structural_wire::{
    structural_field_wire, structural_place_wire, structural_result_wire,
    structural_signature_wire, structural_type_wire,
};
pub(crate) use crate::term_wire::{
    content_wire, contract_wire, mathematical_proof_evidence_wire, proof_declaration_wire,
    proof_term_wire, proposition_wire, scalar_qualification_wire, scalar_term_wire, scalar_wire,
};
pub(crate) use crate::wire_fields::{self, wire};

pub(crate) mod canonical_order;
pub(crate) mod external_provider_wire;
pub(crate) mod machine_wire;
pub(crate) mod provider_candidate_wire;
pub(crate) use psi_callable_encoding::reach as reach_application_wire;
#[cfg(test)]
pub(crate) mod entry_tests;

pub(crate) use crate::codec_error::CodecError;
pub(crate) use canonical_order::validate_canonical_order;
pub(crate) use module_foundation_validation::validate_structural_foundation;
pub(crate) use module_wire::decode_module_body;

#[cfg(test)]
pub(crate) use proposition_wire::decode_proposition;
pub(crate) use proposition_wire::encode_proposition;
pub(crate) use terminal_psi::{SemanticFingerprint, TerminalModule, TerminalPsiIdentity};
pub(crate) use wire::{Reader, Writer};

// @Volatile: `MAGIC`, `FORMAT_MARKER`, and `FINGERPRINT_DOMAIN` are part of the
// `PSITERM\0` wire contract in `encoding.md`; bump `FORMAT_MARKER` on any layout change.
pub(crate) const MAGIC: &[u8; 8] = b"PSITERM\0";

// Marker 328 extends `NominalCleanup` (`cleanup_machine: Optional<Id>` +
// `authorized_consumers: List<Id>`) and `DomainAccess` (`consumers` +
// `auto_cleanup`) for unified AccessPlan lifecycle authorization.
// Marker 327 stores only the permissions of each domain observation family.
// Marker 326 gives every scalar predicate a counted type list and a tagged body.
// Marker 325 removes the redundant suspend and block boolean flags from `CallAcknowledgementRow` (shrinking it from 6 bytes to 4 bytes).
// Marker 324 retires external provider binding tags 4, 5, and 6 (legacy indirect table bindings).
// Marker 323 adds CpuSupports operation 159 and proposition 30.
// Marker 322 adds operation 158 for bounded native slice formation.
// Marker 321 appends `termination_premises` (counted memberships) after
// `membership_ensures` in each machine contract.
// Marker 320 appends `storage` (`1` Fixed, `2` Split) to TaskRuntime section 54
// origins and `may_suspend` (`bool`) to each section 54 frame row.
// Marker 319 retires legacy whole-trait dynamic dispatch: section 25
// (`dynamic_dispatch`) and operation tags 109 (`SelectImplementation`) and
// 110 (`CallDynamic`) are removed in favor of machine values and `some` packages.
// Marker 318 appends optional `access_policy` to each `ScalarDomainDeclaration`
// row in the scalar qualification catalog so whole-subject scalar reader and
// writer rules survive portable encoding and ingress checking.
// Marker 317 removes the retired target-family metadata (`source_target`,
// `authored_target`, `family_interface`, and `family_members`) from proof
// scope callable headers and machine rows.
// Marker 316 adds Proposition tags 28 (`PortWritten`) and 29
// (`ModelSpecificWritten`) and appends `assembly_linear_disposals` to the
// semantic module payload.
// Marker 312 separates the owner of an activation from its shared frame description.
// Marker 311 distinguishes nominal preconditions on exact formals from normal results.
// Marker 310 records the exact route of a nominal callable contract.
// Marker 309 retains per-value package schemas, openings and checked construction, projection, call and store sites.
// Marker 308 names individual callable fields in invocation contracts.
// Marker 307 adds the terminal storage-alignment projection on scalar reads.
// Marker 306 adds native reference formation and checked mutability-upgrade origins.
// Marker 305 records the supplier's exported provider records separately from local selections.
// Marker 304 appends the optional assembly exit constraint to each block.
// Marker 303 makes task activation storage refer to the ordinary program declarations.
// Marker 302 adds each theorem application's sum arguments after its scalar
// subjects.
// Marker 301 adds each theorem contract's sum subjects after its scalar ones.
// Marker 300 adds a theorem contract's own proof parameters and the proofs
// an application gives them.
// Marker 299 adds each theorem supply's instantiation: the proofs a citation
// gives the cited theorem's own proof formals.
// Marker 296 states float meaning equality as the general Identity (tag 23)
// at the FloatMeaning carrier and retires proposition tag 19.
// Marker 295 retires byte-sequence equality proposition tag 12, which only
// an uncalled producer wrote.
// Marker 329 adds optional `operational_dependencies` on `CheckedBoundaryCallable`
// and `forwarded_boundary_calls` on `ClosedReachApplication` for explicit
// boundary static-callback delegation.
// Marker 330 separates flat machine, block and operation tables.
// Marker 331 adds `assembly_verbatim: Flag` on `TerminalMachine` and register event 0x509 (`CpuNop`).
// Marker 333 distinguishes invocation-entry and current indexed reads.
// Marker 334 adds the portable ByteContents Identity carrier (tag 4) and operand (tag 9).
// Marker 336 omits absent parameter lists in block headers.
// Marker 337 adds ScalarType tag 6 (`UnsizedBoolean`) so bare `bool` stays distinct from sized `bool<N>`.
// Marker 339 stores direct package coordinates by owner handle.
// Marker 340 adds a content place version byte to StructuralCaseMembership (proposition tag 13).
// Marker 341 encodes `ScalarSecrecy` on scalar declarations/results, boundary secret parameter indices, and secret operation tags 161..=164.
// Marker 342 shares path prefixes and uses package handles inside nested identities.
// Marker 343 expands uniform ID width directories to 6 bytes (24 families) covering all typed IDs in `MACHINES`, `BLOCKS`, and `OPERATIONS`.
// Marker 345 elides successor operation and scalar-result IDs in machine bodies.
// Marker 344 shares evaluation names and package custody with proof callable headers.
// Marker 346 shares exact checked declarations between scope and machine rows.
pub const FORMAT_MARKER: u32 = 346;
// The PSITERM header reserves two bytes before the vocabulary marker.
pub(crate) const WIRE_FORMAT_MARKER: u16 = {
    assert!(FORMAT_MARKER <= u16::MAX as u32);
    FORMAT_MARKER as u16
};

pub(crate) const FINGERPRINT_DOMAIN: &[u8] = b"psi-terminal-semantic-fingerprint\0";

pub fn encode_module(module: &TerminalModule) -> Result<Vec<u8>, CodecError> {
    if module.identities.invocation_scope().is_some() {
        return Err(CodecError::MalformedStructuralFoundation(
            "invocation code cannot enter a portable Terminal artifact",
        ));
    }
    encode_execution_module(module)
}

pub(crate) fn encode_execution_module(module: &TerminalModule) -> Result<Vec<u8>, CodecError> {
    encode_closed_execution_module(module).map(|(bytes, _)| bytes)
}

/// Validate publication and collect closed types without packing a wire image.
pub fn close_execution_module(
    module: &TerminalModule,
) -> Result<crate::ClosedTypeCatalog, CodecError> {
    scalar_qualification_wire::validate(&module.types.scalar_qualifications)?;
    validate_canonical_order(module)?;
    let mut types = module_wire::close_types(module)?;
    types.record_callables(module);
    Ok(types)
}

pub fn encode_closed_execution_module(
    module: &TerminalModule,
) -> Result<(Vec<u8>, crate::ClosedTypeCatalog), CodecError> {
    scalar_qualification_wire::validate(&module.types.scalar_qualifications)?;
    validate_canonical_order(module)?;
    let (bytes, mut types) = module_wire::encode_raw_closed(module)?;
    types.record_callables(module);
    Ok((bytes, types))
}

/// Validates and streams `module` directly into canonical Format 332 wire bytes
/// wave-by-wave, dropping each wave of machines immediately and returning the
/// compact `(bytes, types, identity)` without retaining `TerminalModule`.
pub fn encode_closed_execution_module_consuming(
    module: TerminalModule,
) -> Result<(Vec<u8>, crate::ClosedTypeCatalog, TerminalPsiIdentity), CodecError> {
    scalar_qualification_wire::validate(&module.types.scalar_qualifications)?;
    validate_canonical_order(&module)?;
    module_wire::encode_raw_closed_consuming(module)
}

pub use psi_declaration_encoding::encode_structural_domain_declaration;

pub fn encode_structural_type_declaration(
    declaration: &terminal_psi::StructuralTypeDeclaration,
) -> Result<Vec<u8>, CodecError> {
    let mut writer = Writer::default();
    structural_type_wire::encode_structural_type(&mut writer, declaration)?;
    Ok(writer.finish())
}

pub(crate) static MODULE_DECODES: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);

pub fn module_decode_count() -> u64 {
    MODULE_DECODES.load(std::sync::atomic::Ordering::Relaxed)
}

pub fn decode_module(bytes: &[u8]) -> Result<TerminalModule, CodecError> {
    decode_closed_parts(bytes).map(|(module, _)| module)
}

/// Decodes canonical Format 332 semantic bytes that were already verified and
/// sealed inside this process (for transparent lazy rehydration after
/// in-process wire compaction) without re-running whole-module analyses or
/// hitting default external receive work limits.
pub fn decode_verified_module_bytes(bytes: &[u8]) -> Result<TerminalModule, CodecError> {
    let limits = crate::PsiLoadLimits {
        max_input_bytes: None,
        work_units: u64::MAX,
    };
    let mut account = crate::LoadAccount::open(limits, bytes.len())?;
    decode_module_body(bytes, &mut account).map(|(module, _)| module)
}

pub fn decode_closed_parts(
    bytes: &[u8],
) -> Result<(TerminalModule, crate::ClosedTypeCatalog), CodecError> {
    let mut account = crate::LoadAccount::open(Default::default(), bytes.len())?;
    decode_closed_parts_within(bytes, &mut account, &[])
}

/// Decodes a canonical Format 332 `PSITERM\0` body and validates its scalar
/// qualifications, canonical table ordering, and callable catalog without
/// re-running untrusted-wire structural foundation replay. Callers must first
/// cryptographically verify whole-file BLAKE3, exact current compiler binary
/// identity, and exact live source digest.
pub fn decode_verified_body_within(
    bytes: &[u8],
    account: &mut crate::LoadAccount,
) -> Result<(TerminalModule, crate::ClosedTypeCatalog), CodecError> {
    MODULE_DECODES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let (module, mut types) = decode_module_body(bytes, account)?;
    scalar_qualification_wire::validate(&module.types.scalar_qualifications)?;
    validate_canonical_order(&module)?;
    types.record_callables(&module);
    Ok((module, types))
}

/// [`decode_closed_parts`] under the receiving host's load account. Parsing
/// pays for every input byte before it reads one, and validation pays for
/// every decoded position before it walks them.
pub fn decode_closed_parts_within(
    bytes: &[u8],
    account: &mut crate::LoadAccount,
    seals: &[crate::ObligationEvidenceSeal],
) -> Result<(TerminalModule, crate::ClosedTypeCatalog), CodecError> {
    MODULE_DECODES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let (mut module, mut types) = decode_module_body(bytes, account)?;
    account.charge(
        "validate semantic structure",
        crate::loading::module_positions(&module),
    )?;
    scalar_qualification_wire::validate(&module.types.scalar_qualifications)?;
    validate_canonical_order(&module)?;
    module_foundation_validation::validate_storage_foundation(&module)?;
    let opaque_storage = module
        .take_opaque_storage_shapes()
        .map_err(CodecError::MalformedStructuralFoundation)?;
    // Every semantic check below reads descriptor rows, affine walks and
    // callable values from this one bundle, so each body is adapted once per
    // artifact rather than once per check. `validate_canonical_order` has
    // already refused a repeated machine identity, the bundle's only refusal.
    let mut analyses = terminal_semantics::ModuleAnalyses::new(&module)
        .map_err(|_| CodecError::NonCanonicalOrder("machines by MachineId"))?;
    analyses
        .package_sites()
        .map_err(CodecError::MalformedStructuralFoundation)?;
    // A published operation can be discharged independently of layout.
    // Index its coordinates for structural checks, then bind every seal to
    // its unique site and exact goal on the restored module before returning.
    let mut sealed: Vec<(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::ObligationId,
    )> = seals
        .iter()
        .map(|seal| (seal.machine, seal.obligation))
        .collect();
    sealed.sort_unstable();
    sealed.dedup();
    validate_structural_foundation(&mut analyses, &sealed)?;
    // Canonical shape only; source-bound `verify_identity_formations` replays
    // the kernel. Decoding does not re-decide a carried judgment.
    crate::identity_formations::validate_identity_formations(&module)?;
    crate::theorem_citations::validate_received_theorems(&module)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    drop(analyses);
    opaque_storage
        .restore(&mut module)
        .map_err(CodecError::MalformedStructuralFoundation)?;
    crate::EvidenceSealValidator::validate_all_seals(&module, seals, false).map_err(|error| {
        match error {
            crate::EvidenceSealValidationError::Codec(error) => error,
            refusal @ (crate::EvidenceSealValidationError::ModuleIdentityMismatch
            | crate::EvidenceSealValidationError::UnknownSelectedMachine(_)
            | crate::EvidenceSealValidationError::DuplicateSeal { .. }
            | crate::EvidenceSealValidationError::UnownedSeal { .. }
            | crate::EvidenceSealValidationError::SealMismatch { .. }) => {
                CodecError::InvalidOperationEvidence(refusal.to_string().into())
            }
        }
    })?;
    types.record_callables(&module);
    Ok((module, types))
}

/// Checks the lowered-form judgments that execution relies on, for
/// a module received from outside this process.
///
/// Inspection does not need these: decoding checks only canonical form and
/// structure. They run once, when the receiving host authorizes the artifact
/// for execution, so an authorized program cannot carry a domain membership,
/// external-completion provider or dynamic view result the checker would
/// refuse. Code this process produced was checked by its own checker and
/// needs no additional validation.
pub fn prepare_received_execution(module: &TerminalModule) -> Result<(), CodecError> {
    let mut account = crate::LoadAccount::open(Default::default(), 0)?;
    prepare_received_execution_within(module, &mut account)
}

/// [`prepare_received_execution`] drawing on the load account the module was
/// decoded under. It pays the validation cost bound before it starts.
pub fn prepare_received_execution_within(
    module: &TerminalModule,
    account: &mut crate::LoadAccount,
) -> Result<(), CodecError> {
    account.charge(
        "prepare received execution",
        crate::loading::preparation_units(module),
    )?;
    if module.types.opaque_representations.is_empty() {
        return validate_received_execution_contracts(module);
    }
    // The checker judges guest operations with physical opaque storage
    // hidden; check them the same way on a private copy.
    let mut hidden = module.clone();
    let _shapes = hidden
        .take_opaque_storage_shapes()
        .map_err(CodecError::MalformedStructuralFoundation)?;
    validate_received_execution_contracts(&hidden)
}

fn validate_received_execution_contracts(module: &TerminalModule) -> Result<(), CodecError> {
    let analyses = terminal_semantics::ModuleAnalyses::new(module)
        .map_err(|_| CodecError::NonCanonicalOrder("machines by MachineId"))?;
    // Judge structural memberships exactly as the lowered checker does; an
    // executed artifact cannot carry a domain the checker would refuse.
    terminal_semantics::structural_qualifications::validate_in(&analyses)
        .map_err(|error| CodecError::MalformedStructuralFoundation(error.detail))?;
    drop(analyses);
    // A stored provider of a requirement that ends the process gets the
    // lowered-form checker's judgment too.
    terminal_semantics::external_completions::validate(module).map_err(|_| {
        CodecError::MalformedStructuralFoundation(
            "a provider of an external completion does not pass on its own arguments",
        )
    })
}

pub use psi_declaration_encoding::crash_routes::{
    decode_crash_route_buckets, encode_crash_route_buckets,
};

pub fn semantic_fingerprint(module: &TerminalModule) -> Result<SemanticFingerprint, CodecError> {
    Ok(encoded_fingerprint(
        module,
        &encode_execution_module(module)?,
    ))
}

pub fn encoded_fingerprint(module: &TerminalModule, bytes: &[u8]) -> SemanticFingerprint {
    let local = module.identities.invocation_local_entries();
    if local.is_empty() {
        return fingerprint_bytes(bytes);
    }
    let mut digest =
        crate::digest_encoder::DomainDigestEncoder::new(b"psi-invocation-code-fingerprint\0");
    digest.raw(&(bytes.len() as u64).to_le_bytes());
    digest.raw(bytes);
    digest.raw(&(local.len() as u64).to_le_bytes());
    for identity in local {
        digest.raw(&identity.0.to_le_bytes());
    }
    SemanticFingerprint::from_bytes(digest.finish())
}

pub fn terminal_psi_identity(module: &TerminalModule) -> Result<TerminalPsiIdentity, CodecError> {
    Ok(TerminalPsiIdentity {
        vocabulary_marker: module.vocabulary_marker,
        program_fingerprint: semantic_fingerprint(module)?,
    })
}

/// Reads the canonical header of a portable `PSITERM\0` section and computes
/// its `TerminalPsiIdentity` directly from the wire bytes without decoding the
/// six packed semantic tables. Used only to bind Section 6 proof-ledger bytes
/// (`PSIALN\0\0`) to the semantic payload before kernel verification.
pub fn portable_semantic_identity(bytes: &[u8]) -> Result<TerminalPsiIdentity, CodecError> {
    let mut reader = Reader::new(bytes);
    if reader.take(MAGIC.len())? != MAGIC {
        return Err(CodecError::InvalidMagic);
    }
    let format_marker = reader.u16()?;
    if format_marker != WIRE_FORMAT_MARKER {
        return Err(CodecError::UnsupportedFormatMarker(format_marker));
    }
    let vocabulary_raw = reader.u16()?;
    if vocabulary_raw != terminal_psi::VocabularyMarker::CURRENT.get() {
        return Err(CodecError::UnsupportedVocabularyMarker(vocabulary_raw));
    }
    Ok(TerminalPsiIdentity {
        vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
        program_fingerprint: fingerprint_bytes(bytes),
    })
}

pub(crate) fn fingerprint_bytes(bytes: &[u8]) -> SemanticFingerprint {
    SemanticFingerprint::from_bytes(domain_fingerprint_bytes(FINGERPRINT_DOMAIN, bytes))
}

pub(crate) fn domain_fingerprint_bytes(domain: &[u8], bytes: &[u8]) -> [u8; 32] {
    let byte_len =
        u64::try_from(bytes.len()).expect("domain-fingerprinted bytes fit the u64 digest domain");
    let byte_len_encoded = byte_len.to_le_bytes();

    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(domain);
    digest.raw(&byte_len_encoded);
    digest.raw(bytes);
    digest.finish()
}

#[cfg(test)]
mod tests;
