// Modular `.psi` Section 6 interface summaries (`PSISUM\0\0`), modular container framing (`PSIMOD\0\0`), and 64-byte-aligned zero-copy summary views (`PSIALN\0\0`), with explicit host trust admission per `stage_trust.md`.

use arena::{AlignedSlabCursor, FlatSlab, FlatSlabWriter, SLAB_ALIGNMENT, SlabError, SlabHeader};
use terminal_psi::{
    SemanticFingerprint, StructuralTypeShape, TerminalMachineResult, TerminalModule,
    TerminalPsiIdentity, VocabularyMarker,
};

use crate::loading::{LoadAccount, PsiLoadLimits};
use crate::sections::semantic_module::wire::{Reader, Writer, bounded_count, strictly_increasing};
use crate::semantic_module::machine_wire::{encode_machine, encode_machine_header};
use crate::semantic_module::structural_type_wire::encode_structural_type;
use crate::{CodecError, encode_module, encoded_fingerprint};

// @Volatile: magic headers, format markers, and digest domains are part of the
// Section 6 (`PSISUM\0\0`), modular (`PSIMOD\0\0`), and aligned (`PSIALN\0\0`) wire formats.
pub const INTERFACE_SUMMARY_MAGIC: &[u8; 8] = b"PSISUM\0\0";
pub const INTERFACE_SUMMARY_FORMAT_MARKER: u16 = 1;

pub const MODULAR_PSI_MAGIC: &[u8; 8] = b"PSIMOD\0\0";
pub const MODULAR_PSI_FORMAT_MARKER: u16 = 1;

pub const ALIGNED_MACHINE_SUMMARY_MAGIC: &[u8; 8] = b"PSIALN\0\0";
pub const ALIGNED_MACHINE_SUMMARY_FORMAT_MARKER: u16 = 1;
pub const ALIGNED_MACHINE_SUMMARY_HEADER_BYTES: usize = 128;

const ABI_HASH_DOMAIN: &[u8] = b"psi-terminal-interface-summary-abi.v1\0";
const ALIGNED_TABLE_ABI_DOMAIN: &[u8] = b"psi-terminal-aligned-machine-summaries.v1\0";
const MACHINE_ABI_DOMAIN: &[u8] = b"psi-terminal-machine-summary-abi.v2\0";
const TYPE_ABI_DOMAIN: &[u8] = b"psi-terminal-type-summary-abi.v2\0";
const CONTENT_DIGEST_DOMAIN: &[u8] = b"psi-terminal-interface-summary-content.v1\0";
const MACHINE_CONTENT_DOMAIN: &[u8] = b"psi-terminal-machine-summary-content.v2\0";

pub const MACHINE_SUMMARY_FLAG_CAN_RETURN_NORMALLY: u32 = 1 << 0;
pub const MACHINE_SUMMARY_FLAG_SUMMARIZED: u32 = 1 << 1;
pub const MACHINE_SUMMARY_FLAG_IS_MATH_ONLY: u32 = 1 << 2;
pub const MACHINE_SUMMARY_FLAG_IS_PUBLIC: u32 = 1 << 3;
pub const MACHINE_SUMMARY_FLAG_HAS_CONTRACT: u32 = 1 << 4;
pub const MACHINE_SUMMARY_FLAG_HAS_EFFECTS: u32 = 1 << 5;
pub const MACHINE_SUMMARY_KNOWN_FLAGS: u32 = MACHINE_SUMMARY_FLAG_CAN_RETURN_NORMALLY
    | MACHINE_SUMMARY_FLAG_SUMMARIZED
    | MACHINE_SUMMARY_FLAG_IS_MATH_ONLY
    | MACHINE_SUMMARY_FLAG_IS_PUBLIC
    | MACHINE_SUMMARY_FLAG_HAS_CONTRACT
    | MACHINE_SUMMARY_FLAG_HAS_EFFECTS;

pub const CRASH_MASK_TRAP: u32 = 1 << 0;
pub const CRASH_MASK_ABORT: u32 = 1 << 1;
pub const CRASH_MASK_KNOWN: u32 = CRASH_MASK_TRAP | CRASH_MASK_ABORT;

const MAX_IDENTITY_BYTES: usize = 1024 * 1024;
const PUBLIC_DECL_WIRE_BYTES: usize = 8 + 1 + 4 + 4 + 4 + 4 + 8;
const PUBLIC_TYPE_WIRE_BYTES: usize = 8 + 1 + 1 + 2 + 4 + 4 + 4;
const PUBLIC_FIELD_WIRE_BYTES: usize = 8 + 4 + 8 + 4 + 4 + 4;
const MACHINE_SUMMARY_WIRE_BYTES: usize = 64 + 32;

macro_rules! summary_digest_type {
    ($($name:ident),* $(,)?) => {$(
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name([u8; 32]);

        impl $name {
            pub const fn from_bytes(bytes: [u8; 32]) -> Self {
                Self(bytes)
            }

            pub const fn as_bytes(&self) -> &[u8; 32] {
                &self.0
            }

            pub fn is_zero(&self) -> bool {
                self.0 == [0u8; 32]
            }
        }

        impl std::fmt::Debug for $name {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                super::write_hex_32(formatter, &self.0)
            }
        }

        impl std::fmt::Display for $name {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                super::write_hex_32(formatter, &self.0)
            }
        }
    )*};
}

summary_digest_type!(InterfaceAbiDigest, InterfaceContentDigest);

/// Compact 64-byte (one cache line) summary for a checked machine.
///
/// Cold 32-byte per-machine `content_sha256` commitments live in the parallel
/// `InterfaceSummarySection::machine_content_digests` array so hot Pass 1 / Pass 3
/// summary scans stay within one cache line per machine.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MachineSummary {
    pub decl_id: u64,
    pub reaches_mask: u64,
    pub write_frame: u64,
    pub ret_lo: i64,
    pub ret_hi: i64,
    pub abi_hash: u64,
    pub crashes_mask: u32,
    pub flags: u32,
    pub frame_bytes: u32,
    pub code_offset: u32,
}

const _: () = assert!(std::mem::size_of::<MachineSummary>() == 64);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum InterfaceSummaryPresence {
    Present = 1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum PublicDeclKind {
    Data = 1,
    Machine = 2,
    Trait = 3,
    Conformance = 4,
    Domain = 5,
    Const = 6,
    Proposition = 7,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum PublicTypeKind {
    Unit = 1,
    Bool = 2,
    Int = 3,
    Float = 4,
    Ref = 5,
    Array = 6,
    Slice = 7,
    Record = 8,
    Sum = 9,
    Callable = 10,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PublicDeclSummary {
    pub decl_id: u64,
    pub kind: PublicDeclKind,
    pub name_index: u32,
    pub flags: u32,
    pub first_member: u32,
    pub member_count: u32,
    pub abi_hash: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PublicTypeSummary {
    pub type_id: u64,
    pub kind: PublicTypeKind,
    pub flags: u8,
    pub bit_width: u16,
    pub name_index: u32,
    pub byte_size: u32,
    pub align: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PublicFieldSummary {
    pub field_id: u64,
    pub name_index: u32,
    pub type_id: u64,
    pub byte_offset: u32,
    pub byte_size: u32,
    pub flags: u32,
}

/// Decoded (not yet host-authorized) `.psi` Section 6 interface summary.
///
/// All tables are flat growable `Vec`s with zero `HashMap`/`BTreeMap` structures and no hard caps.
/// Sorted tables support O(log N) binary search by identity.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InterfaceSummarySection {
    pub semantic: TerminalPsiIdentity, // `program_fingerprint` must be nonzero.
    pub abi_hash: InterfaceAbiDigest,  // Nonzero; must match `compute_interface_abi_hash`.
    pub content_sha256: InterfaceContentDigest, // Nonzero.
    pub identities: Vec<std::sync::Arc<str>>, // Index 0 is always `""`; entries `1..` are unique, non-empty, <= 1 MiB.
    pub public_decls: Vec<PublicDeclSummary>, // Strictly increasing by `decl_id`.
    pub public_types: Vec<PublicTypeSummary>, // Strictly increasing by `type_id`.
    pub public_fields: Vec<PublicFieldSummary>,
    pub machine_summaries: Vec<MachineSummary>, // Strictly increasing by `decl_id`.
    pub machine_content_digests: Vec<InterfaceContentDigest>, // Parallel 1:1 with `machine_summaries`; all nonzero.
}

impl InterfaceSummarySection {
    pub fn identity_text(&self, index: u32) -> Option<&str> {
        self.identities.get(index as usize).map(AsRef::as_ref)
    }

    pub fn lookup_machine(
        &self,
        decl_id: u64,
    ) -> Option<(&MachineSummary, InterfaceContentDigest)> {
        let position = self
            .machine_summaries
            .binary_search_by_key(&decl_id, |summary| summary.decl_id)
            .ok()?;
        Some((
            &self.machine_summaries[position],
            self.machine_content_digests[position],
        ))
    }

    pub fn lookup_decl(&self, decl_id: u64) -> Option<&PublicDeclSummary> {
        let position = self
            .public_decls
            .binary_search_by_key(&decl_id, |decl| decl.decl_id)
            .ok()?;
        Some(&self.public_decls[position])
    }

    pub fn lookup_type(&self, type_id: u64) -> Option<&PublicTypeSummary> {
        let position = self
            .public_types
            .binary_search_by_key(&type_id, |ty| ty.type_id)
            .ok()?;
        Some(&self.public_types[position])
    }

    pub fn decl_members(&self, decl: &PublicDeclSummary) -> &[PublicFieldSummary] {
        let start = decl.first_member as usize;
        start
            .checked_add(decl.member_count as usize)
            .and_then(|end| self.public_fields.get(start..end))
            .unwrap_or(&[])
    }
}

/// Exact artifact commitment authorized by the receiving host (`stage_trust.md`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TrustedInterfaceArtifact {
    pub semantic: TerminalPsiIdentity,
    pub expected_abi_hash: InterfaceAbiDigest,
    pub expected_content_sha256: InterfaceContentDigest,
}

/// Explicit receiving-host trust policy for admitting external Section 6 interface summaries.
///
/// A clean decode or matching hash grants no authority by itself; the host must name the exact
/// trusted artifact identity, ABI commitment, and content digest it authorizes.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct InterfaceSummaryTrustPolicy {
    pub trusted_artifacts: Vec<TrustedInterfaceArtifact>,
}

impl InterfaceSummaryTrustPolicy {
    pub fn authorize_exact(artifact: TrustedInterfaceArtifact) -> Self {
        Self {
            trusted_artifacts: vec![artifact],
        }
    }

    pub fn authorize_summary(summary: &InterfaceSummarySection) -> Self {
        Self::authorize_exact(TrustedInterfaceArtifact {
            semantic: summary.semantic,
            expected_abi_hash: summary.abi_hash,
            expected_content_sha256: summary.content_sha256,
        })
    }
}

/// A Section 6 interface summary that has passed both canonical structural verification and
/// explicit host trust + contract admission (`stage_trust.md`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedInterfaceSummary {
    section: InterfaceSummarySection,
}

impl AdmittedInterfaceSummary {
    pub const fn section(&self) -> &InterfaceSummarySection {
        &self.section
    }

    pub fn into_inner(self) -> InterfaceSummarySection {
        self.section
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InterfaceSummaryError {
    Codec(CodecError),
    InvalidMagic,
    UnsupportedFormatMarker(u16),
    UnsupportedVocabularyMarker(u16),
    InvalidTag(&'static str, u8),
    UnexpectedEnd,
    TrailingBytes(usize),
    ZeroIdentity(&'static str),
    ZeroCommitment(&'static str),
    ReservedBits(&'static str, u32),
    InvalidIdentityTable(&'static str),
    InvalidIdentityIndex(u32),
    InvalidMemberRange {
        decl_id: u64,
        first_member: u32,
        member_count: u32,
        total_fields: usize,
    },
    UnknownTypeReference(u64),
    NonCanonicalOrder(&'static str),
    DigestCountMismatch {
        summaries: usize,
        digests: usize,
    },
    AbiHashMismatch {
        expected: InterfaceAbiDigest,
        actual: InterfaceAbiDigest,
    },
    ContentDigestMismatch {
        expected: InterfaceContentDigest,
        actual: InterfaceContentDigest,
    },
    UntrustedArtifact(TerminalPsiIdentity),
    UnalignedBuffer {
        address: usize,
        required_align: usize,
    },
    InvalidAlignedHeader(&'static str),
}

impl From<SlabError> for InterfaceSummaryError {
    fn from(error: SlabError) -> Self {
        match error {
            SlabError::UnalignedBase { address } => Self::UnalignedBuffer {
                address,
                required_align: SLAB_ALIGNMENT,
            },
            SlabError::OutOfBounds { .. } => Self::UnexpectedEnd,
            SlabError::WrongMagic => Self::InvalidMagic,
            SlabError::UnalignedField { .. } => {
                Self::InvalidAlignedHeader("header field is not naturally aligned")
            }
            SlabError::Unfilled { .. } => {
                Self::InvalidAlignedHeader("aligned buffer is not completely written")
            }
            SlabError::TooLarge => {
                Self::InvalidAlignedHeader("aligned buffer byte length overflow")
            }
        }
    }
}

impl std::fmt::Display for InterfaceSummaryError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{self:?}")
    }
}

impl std::error::Error for InterfaceSummaryError {}

impl From<CodecError> for InterfaceSummaryError {
    fn from(error: CodecError) -> Self {
        Self::Codec(error)
    }
}

/// Computes the canonical section-level `abi_hash` over the public interface tables.
pub fn compute_interface_abi_hash(
    identities: &[std::sync::Arc<str>],
    public_decls: &[PublicDeclSummary],
    public_types: &[PublicTypeSummary],
    public_fields: &[PublicFieldSummary],
    machine_summaries: &[MachineSummary],
) -> InterfaceAbiDigest {
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(ABI_HASH_DOMAIN);
    digest.raw(&(identities.len() as u64).to_le_bytes());
    for entry in identities {
        digest.raw(&(entry.len() as u64).to_le_bytes());
        digest.raw(entry.as_bytes());
    }
    digest.raw(&(public_decls.len() as u64).to_le_bytes());
    for decl in public_decls {
        digest.raw(&declaration_bytes(decl));
    }
    digest.raw(&(public_types.len() as u64).to_le_bytes());
    for ty in public_types {
        digest.raw(&ty.type_id.to_le_bytes());
        digest.raw(&[ty.kind as u8, ty.flags]);
        digest.raw(&ty.bit_width.to_le_bytes());
        digest.raw(&ty.name_index.to_le_bytes());
        digest.raw(&ty.byte_size.to_le_bytes());
        digest.raw(&ty.align.to_le_bytes());
    }
    digest.raw(&(public_fields.len() as u64).to_le_bytes());
    for field in public_fields {
        digest.raw(&field.field_id.to_le_bytes());
        digest.raw(&field.name_index.to_le_bytes());
        digest.raw(&field.type_id.to_le_bytes());
        digest.raw(&field.byte_offset.to_le_bytes());
        digest.raw(&field.byte_size.to_le_bytes());
        digest.raw(&field.flags.to_le_bytes());
    }
    digest.raw(&(machine_summaries.len() as u64).to_le_bytes());
    for summary in machine_summaries {
        digest.raw(&machine_bytes(summary));
    }
    InterfaceAbiDigest::from_bytes(digest.finish())
}

/// Derives a canonical Section 6 `InterfaceSummarySection` from a checked `TerminalModule`.
pub fn derive_interface_summary(
    module: &TerminalModule,
) -> Result<InterfaceSummarySection, InterfaceSummaryError> {
    let module_bytes = encode_module(module)?;
    let semantic = TerminalPsiIdentity {
        vocabulary_marker: module.vocabulary_marker,
        program_fingerprint: encoded_fingerprint(module, &module_bytes),
    };
    derive_interface_summary_from_encoded(module, semantic, &module_bytes)
}

/// Derives a canonical Section 6 `InterfaceSummarySection` reusing already-encoded
/// canonical semantic bytes and identity so callers never re-encode the module.
pub fn derive_interface_summary_from_encoded(
    module: &TerminalModule,
    semantic: TerminalPsiIdentity,
    module_bytes: &[u8],
) -> Result<InterfaceSummarySection, InterfaceSummaryError> {
    let content_sha256 = hash_content(CONTENT_DIGEST_DOMAIN, module_bytes);

    let mut identities: Vec<std::sync::Arc<str>> = module
        .identities
        .entries()
        .iter()
        .map(|entry| std::sync::Arc::from(entry.as_ref()))
        .collect();
    if identities.is_empty() {
        identities.push("".into());
    }

    let mut public_types = Vec::with_capacity(module.types.structural_types.len());
    let mut public_decls =
        Vec::with_capacity(module.types.structural_types.len() + module.machines.len());
    let mut public_fields = Vec::new();
    // One scratch buffer holds each row's canonical bytes while it is hashed.
    let mut row = Writer::default();

    for structural_type in &module.types.structural_types {
        let type_id = structural_type.id.get();
        let name_index = structural_type.identity.0;
        let (kind, field_count) = match &structural_type.shape {
            StructuralTypeShape::Record { fields, .. } => (PublicTypeKind::Record, fields.len()),
            StructuralTypeShape::Sum { cases } => (PublicTypeKind::Sum, cases.len()),
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                (PublicTypeKind::Sum, fields.len() + cases.len())
            }
            StructuralTypeShape::FixedArray { .. } => (PublicTypeKind::Array, 0),
            StructuralTypeShape::Reference { .. } => (PublicTypeKind::Ref, 0),
            StructuralTypeShape::ElementView { .. } | StructuralTypeShape::ByteSequence(_) => {
                (PublicTypeKind::Slice, 0)
            }
            StructuralTypeShape::PrimitiveScalar(_) => (PublicTypeKind::Int, 0),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => (PublicTypeKind::Record, 0),
        };
        let first_member = u32::try_from(public_fields.len()).unwrap_or(u32::MAX);
        match &structural_type.shape {
            StructuralTypeShape::Record { fields, .. } => {
                for field in fields {
                    let field_name_index = ensure_identity(&mut identities, field.identity.0);
                    public_fields.push(PublicFieldSummary {
                        field_id: field.id.get(),
                        name_index: field_name_index,
                        type_id: 0,
                        byte_offset: 0,
                        byte_size: 0,
                        flags: 0,
                    });
                }
            }
            StructuralTypeShape::Sum { cases } => {
                for case in cases {
                    let case_name_index = ensure_identity(&mut identities, case.identity.0);
                    public_fields.push(PublicFieldSummary {
                        field_id: case.id.get(),
                        name_index: case_name_index,
                        type_id: 0,
                        byte_offset: 0,
                        byte_size: 0,
                        flags: 0,
                    });
                }
            }
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                for field in fields {
                    let field_name_index = ensure_identity(&mut identities, field.identity.0);
                    public_fields.push(PublicFieldSummary {
                        field_id: field.id.get(),
                        name_index: field_name_index,
                        type_id: 0,
                        byte_offset: 0,
                        byte_size: 0,
                        flags: 0,
                    });
                }
                for case in cases {
                    let case_name_index = ensure_identity(&mut identities, case.identity.0);
                    public_fields.push(PublicFieldSummary {
                        field_id: case.id.get(),
                        name_index: case_name_index,
                        type_id: 0,
                        byte_offset: 0,
                        byte_size: 0,
                        flags: 0,
                    });
                }
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {}
        }
        let decl_name_index = ensure_identity(&mut identities, name_index);
        public_types.push(PublicTypeSummary {
            type_id,
            kind,
            flags: 0,
            bit_width: 0,
            name_index: decl_name_index,
            byte_size: 0,
            align: 0,
        });
        row.clear();
        encode_structural_type(&mut row, structural_type)?;
        let type_abi_hash = short_digest(TYPE_ABI_DOMAIN, &[row.as_bytes()]);
        public_decls.push(PublicDeclSummary {
            decl_id: type_id,
            kind: PublicDeclKind::Data,
            name_index: decl_name_index,
            flags: 0,
            first_member,
            member_count: u32::try_from(field_count).unwrap_or(u32::MAX),
            abi_hash: type_abi_hash,
        });
    }

    let mut machine_summaries = Vec::with_capacity(module.machines.len());
    let mut machine_content_digests = Vec::with_capacity(module.machines.len());

    // Keep a sorted snapshot of type decl IDs so machine decls can check collisions
    // in O(log T) and sort `public_decls` once after the loop instead of per machine.
    public_decls.sort_unstable_by_key(|decl| decl.decl_id);
    public_types.sort_unstable_by_key(|ty| ty.type_id);
    let type_decl_count = public_decls.len();

    for machine in &module.machines {
        let decl_id = machine.id.get();
        let mut flags = MACHINE_SUMMARY_FLAG_SUMMARIZED | MACHINE_SUMMARY_FLAG_IS_PUBLIC;
        let can_return = !matches!(machine.result, TerminalMachineResult::Unit)
            || machine.blocks.iter().any(|block| {
                matches!(
                    block.terminator,
                    terminal_psi::Terminator::Return { .. }
                        | terminal_psi::Terminator::ReturnUnit { .. }
                        | terminal_psi::Terminator::ReturnStructural { .. }
                )
            });
        if can_return {
            flags |= MACHINE_SUMMARY_FLAG_CAN_RETURN_NORMALLY;
        }
        if !machine.contract.requires.is_empty() || !machine.contract.ensures.is_empty() {
            flags |= MACHINE_SUMMARY_FLAG_HAS_CONTRACT;
        }
        let mut crashes_mask = 0u32;
        for block in &machine.blocks {
            if let terminal_psi::Terminator::Crash { cause, .. } = block.terminator {
                match cause {
                    terminal_psi::CrashCause::Trap => crashes_mask |= CRASH_MASK_TRAP,
                    terminal_psi::CrashCause::Abort => crashes_mask |= CRASH_MASK_ABORT,
                }
            }
        }
        let mut write_frame = 0u64;
        for structural_param in &machine.structural_parameters {
            if matches!(
                structural_param.access,
                terminal_psi::StructuralAccess::MutableBorrow
                    | terminal_psi::StructuralAccess::WriteOnlyBorrow
            ) && structural_param.position < 64
            {
                write_frame |= 1u64 << structural_param.position;
            }
        }
        let mut reaches_mask = 0u64;
        for reach_index in 0..machine.contract.published_service_ceiling.len().min(64) {
            reaches_mask |= 1u64 << reach_index;
        }
        if reaches_mask == 0 && machine.contract.declared_service_reach.is_some() {
            reaches_mask = 1;
        }
        if reaches_mask != 0 {
            flags |= MACHINE_SUMMARY_FLAG_HAS_EFFECTS;
        }
        row.clear();
        encode_machine_header(&mut row, machine)?;
        let machine_abi_hash = short_digest(
            MACHINE_ABI_DOMAIN,
            &[
                row.as_bytes(),
                &reaches_mask.to_le_bytes(),
                &write_frame.to_le_bytes(),
                &crashes_mask.to_le_bytes(),
                &flags.to_le_bytes(),
            ],
        );
        row.clear();
        encode_machine(&mut row, machine)?;
        let machine_content_sha256 = hash_content(MACHINE_CONTENT_DOMAIN, row.as_bytes());

        let summary = MachineSummary {
            decl_id,
            reaches_mask,
            write_frame,
            ret_lo: 0,
            ret_hi: 0,
            abi_hash: machine_abi_hash,
            crashes_mask,
            flags,
            frame_bytes: 0,
            code_offset: 0,
        };
        machine_summaries.push(summary);
        machine_content_digests.push(machine_content_sha256);

        let raw_name = machine
            .declaration
            .as_ref()
            .map_or(0, |declaration| declaration.machine.identity().0);
        let machine_name_index = ensure_identity(&mut identities, raw_name);
        if public_decls[..type_decl_count]
            .binary_search_by_key(&decl_id, |decl| decl.decl_id)
            .is_err()
        {
            public_decls.push(PublicDeclSummary {
                decl_id,
                kind: PublicDeclKind::Machine,
                name_index: machine_name_index,
                flags,
                first_member: 0,
                member_count: 0,
                abi_hash: machine_abi_hash,
            });
        }
    }
    if public_decls.len() > type_decl_count {
        public_decls.sort_unstable_by_key(|decl| decl.decl_id);
        public_decls.dedup_by_key(|decl| decl.decl_id);
    }

    // Sort machines and their parallel digests together by `decl_id` only if needed.
    let (machine_summaries, machine_content_digests) = if machine_summaries
        .windows(2)
        .all(|pair| pair[0].decl_id < pair[1].decl_id)
    {
        (machine_summaries, machine_content_digests)
    } else {
        let mut machine_pairs: Vec<(MachineSummary, InterfaceContentDigest)> = machine_summaries
            .into_iter()
            .zip(machine_content_digests)
            .collect();
        machine_pairs.sort_unstable_by_key(|(summary, _)| summary.decl_id);
        machine_pairs.into_iter().unzip()
    };

    let abi_hash = compute_interface_abi_hash(
        &identities,
        &public_decls,
        &public_types,
        &public_fields,
        &machine_summaries,
    );

    let section = InterfaceSummarySection {
        semantic,
        abi_hash,
        content_sha256,
        identities,
        public_decls,
        public_types,
        public_fields,
        machine_summaries,
        machine_content_digests,
    };
    validate_identities(&section.identities)?;
    if section.semantic.program_fingerprint == SemanticFingerprint::from_bytes([0u8; 32]) {
        return Err(InterfaceSummaryError::ZeroCommitment("program_fingerprint"));
    }
    if section.abi_hash.is_zero() {
        return Err(InterfaceSummaryError::ZeroCommitment("abi_hash"));
    }
    if section.content_sha256.is_zero() {
        return Err(InterfaceSummaryError::ZeroCommitment("content_sha256"));
    }
    Ok(section)
}

/// Validates canonical structure, ordering, references, and `abi_hash` consistency of a decoded
/// `InterfaceSummarySection`. Does not grant host trust or execution authority.
pub fn validate_interface_summary(
    summary: &InterfaceSummarySection,
) -> Result<(), InterfaceSummaryError> {
    if summary.semantic.program_fingerprint == SemanticFingerprint::from_bytes([0u8; 32]) {
        return Err(InterfaceSummaryError::ZeroCommitment("program_fingerprint"));
    }
    if summary.abi_hash.is_zero() {
        return Err(InterfaceSummaryError::ZeroCommitment("abi_hash"));
    }
    if summary.content_sha256.is_zero() {
        return Err(InterfaceSummaryError::ZeroCommitment("content_sha256"));
    }
    validate_identities(&summary.identities)?;
    if summary.machine_summaries.len() != summary.machine_content_digests.len() {
        return Err(InterfaceSummaryError::DigestCountMismatch {
            summaries: summary.machine_summaries.len(),
            digests: summary.machine_content_digests.len(),
        });
    }
    if !strictly_increasing(summary.public_decls.iter().map(|decl| decl.decl_id)) {
        return Err(InterfaceSummaryError::NonCanonicalOrder(
            "public_decls by decl_id",
        ));
    }
    if !strictly_increasing(summary.public_types.iter().map(|ty| ty.type_id)) {
        return Err(InterfaceSummaryError::NonCanonicalOrder(
            "public_types by type_id",
        ));
    }
    if !strictly_increasing(
        summary
            .machine_summaries
            .iter()
            .map(|machine| machine.decl_id),
    ) {
        return Err(InterfaceSummaryError::NonCanonicalOrder(
            "machine_summaries by decl_id",
        ));
    }

    let identity_count = summary.identities.len();
    for ty in &summary.public_types {
        if ty.type_id == 0 {
            return Err(InterfaceSummaryError::ZeroIdentity(
                "PublicTypeSummary.type_id",
            ));
        }
        if ty.name_index as usize >= identity_count {
            return Err(InterfaceSummaryError::InvalidIdentityIndex(ty.name_index));
        }
    }
    for field in &summary.public_fields {
        if field.field_id == 0 {
            return Err(InterfaceSummaryError::ZeroIdentity(
                "PublicFieldSummary.field_id",
            ));
        }
        if field.name_index == 0 || field.name_index as usize >= identity_count {
            return Err(InterfaceSummaryError::InvalidIdentityIndex(
                field.name_index,
            ));
        }
        if field.type_id != 0
            && summary
                .public_types
                .binary_search_by_key(&field.type_id, |ty| ty.type_id)
                .is_err()
        {
            return Err(InterfaceSummaryError::UnknownTypeReference(field.type_id));
        }
    }
    for decl in &summary.public_decls {
        if decl.decl_id == 0 {
            return Err(InterfaceSummaryError::ZeroIdentity(
                "PublicDeclSummary.decl_id",
            ));
        }
        if decl.name_index == 0 || decl.name_index as usize >= identity_count {
            return Err(InterfaceSummaryError::InvalidIdentityIndex(decl.name_index));
        }
        let end = (decl.first_member as usize).checked_add(decl.member_count as usize);
        if !end.is_some_and(|end_index| end_index <= summary.public_fields.len()) {
            return Err(InterfaceSummaryError::InvalidMemberRange {
                decl_id: decl.decl_id,
                first_member: decl.first_member,
                member_count: decl.member_count,
                total_fields: summary.public_fields.len(),
            });
        }
    }
    for (machine, digest) in summary
        .machine_summaries
        .iter()
        .zip(&summary.machine_content_digests)
    {
        if machine.decl_id == 0 {
            return Err(InterfaceSummaryError::ZeroIdentity(
                "MachineSummary.decl_id",
            ));
        }
        let unknown_flags = machine.flags & !MACHINE_SUMMARY_KNOWN_FLAGS;
        if unknown_flags != 0 {
            return Err(InterfaceSummaryError::ReservedBits(
                "MachineSummary.flags",
                unknown_flags,
            ));
        }
        let unknown_crashes = machine.crashes_mask & !CRASH_MASK_KNOWN;
        if unknown_crashes != 0 {
            return Err(InterfaceSummaryError::ReservedBits(
                "MachineSummary.crashes_mask",
                unknown_crashes,
            ));
        }
        if digest.is_zero() {
            return Err(InterfaceSummaryError::ZeroCommitment(
                "machine_content_digests",
            ));
        }
    }

    let expected_abi_hash = compute_interface_abi_hash(
        &summary.identities,
        &summary.public_decls,
        &summary.public_types,
        &summary.public_fields,
        &summary.machine_summaries,
    );
    if summary.abi_hash != expected_abi_hash {
        return Err(InterfaceSummaryError::AbiHashMismatch {
            expected: expected_abi_hash,
            actual: summary.abi_hash,
        });
    }
    Ok(())
}

/// Encodes a validated Section 6 `InterfaceSummarySection` into canonical `PSISUM\0\0` bytes.
pub fn encode_interface_summary(
    summary: &InterfaceSummarySection,
) -> Result<Vec<u8>, InterfaceSummaryError> {
    validate_interface_summary(summary)?;
    encode_raw_summary(summary)
}

/// Decodes canonical `PSISUM\0\0` bytes into an untrusted `InterfaceSummarySection` under default
/// load limits.
pub fn decode_interface_summary(
    bytes: &[u8],
) -> Result<InterfaceSummarySection, InterfaceSummaryError> {
    let mut account = LoadAccount::open(PsiLoadLimits::default(), bytes.len())?;
    decode_interface_summary_within(bytes, &mut account)
}

/// Decodes canonical `PSISUM\0\0` bytes under the receiving host's [`LoadAccount`].
pub fn decode_interface_summary_within(
    bytes: &[u8],
    account: &mut LoadAccount,
) -> Result<InterfaceSummarySection, InterfaceSummaryError> {
    account.charge_bytes("parse interface summary", bytes.len())?;
    let mut reader = Reader::new(bytes);
    if reader.take(INTERFACE_SUMMARY_MAGIC.len())? != INTERFACE_SUMMARY_MAGIC {
        return Err(InterfaceSummaryError::InvalidMagic);
    }
    let format_marker = reader.u16()?;
    if format_marker != INTERFACE_SUMMARY_FORMAT_MARKER {
        return Err(InterfaceSummaryError::UnsupportedFormatMarker(
            format_marker,
        ));
    }
    let vocabulary_marker_raw = reader.u16()?;
    let vocabulary_marker = VocabularyMarker::new(vocabulary_marker_raw).ok_or(
        InterfaceSummaryError::UnsupportedVocabularyMarker(vocabulary_marker_raw),
    )?;
    let program_fingerprint = SemanticFingerprint::from_bytes(reader.array()?);
    let abi_hash = InterfaceAbiDigest::from_bytes(reader.array()?);
    let content_sha256 = InterfaceContentDigest::from_bytes(reader.array()?);

    // Identities: entry 0 is implicitly the empty string "", followed by `count - 1` strings.
    let identity_count_u32 = reader.u32()?;
    if identity_count_u32 == 0 {
        return Err(InterfaceSummaryError::InvalidIdentityTable(
            "identity table must include empty string at index 0",
        ));
    }
    let extra_identities = (identity_count_u32 - 1) as usize;
    if extra_identities.saturating_mul(5) > reader.remaining() {
        return Err(InterfaceSummaryError::UnexpectedEnd);
    }
    let mut identities: Vec<std::sync::Arc<str>> = Vec::with_capacity(identity_count_u32 as usize);
    identities.push("".into());
    for _ in 0..extra_identities {
        let text = reader.string("interface summary identity")?;
        if text.is_empty() || text.len() > MAX_IDENTITY_BYTES {
            return Err(InterfaceSummaryError::InvalidIdentityTable(
                "identity entry must be non-empty and <= 1 MiB",
            ));
        }
        identities.push(text.into());
    }

    let decl_count = bounded_count(&mut reader, PUBLIC_DECL_WIRE_BYTES)?;
    let mut public_decls = Vec::with_capacity(decl_count);
    for _ in 0..decl_count {
        let decl_id = reader.u64()?;
        let kind = decode_public_decl_kind(&mut reader)?;
        let name_index = reader.u32()?;
        let flags = reader.u32()?;
        let first_member = reader.u32()?;
        let member_count = reader.u32()?;
        let decl_abi_hash = reader.u64()?;
        public_decls.push(PublicDeclSummary {
            decl_id,
            kind,
            name_index,
            flags,
            first_member,
            member_count,
            abi_hash: decl_abi_hash,
        });
    }

    let type_count = bounded_count(&mut reader, PUBLIC_TYPE_WIRE_BYTES)?;
    let mut public_types = Vec::with_capacity(type_count);
    for _ in 0..type_count {
        let type_id = reader.u64()?;
        let kind = decode_public_type_kind(&mut reader)?;
        let flags = reader.u8()?;
        let bit_width = reader.u16()?;
        let name_index = reader.u32()?;
        let byte_size = reader.u32()?;
        let align = reader.u32()?;
        public_types.push(PublicTypeSummary {
            type_id,
            kind,
            flags,
            bit_width,
            name_index,
            byte_size,
            align,
        });
    }

    let field_count = bounded_count(&mut reader, PUBLIC_FIELD_WIRE_BYTES)?;
    let mut public_fields = Vec::with_capacity(field_count);
    for _ in 0..field_count {
        public_fields.push(PublicFieldSummary {
            field_id: reader.u64()?,
            name_index: reader.u32()?,
            type_id: reader.u64()?,
            byte_offset: reader.u32()?,
            byte_size: reader.u32()?,
            flags: reader.u32()?,
        });
    }

    let machine_count = bounded_count(&mut reader, MACHINE_SUMMARY_WIRE_BYTES)?;
    let mut machine_summaries = Vec::with_capacity(machine_count);
    let mut machine_content_digests = Vec::with_capacity(machine_count);
    // bounded_count proved that the entire table fits, including each digest.
    let table = reader.take(machine_count * MACHINE_SUMMARY_WIRE_BYTES)?;
    for row in table.as_chunks::<MACHINE_SUMMARY_WIRE_BYTES>().0 {
        let (slot, digest) = row.split_first_chunk::<64>().unwrap();
        machine_summaries.push(read_machine_summary(slot));
        machine_content_digests.push(InterfaceContentDigest::from_bytes(
            digest.try_into().unwrap(),
        ));
    }

    if reader.remaining() != 0 {
        return Err(InterfaceSummaryError::TrailingBytes(reader.remaining()));
    }

    let summary = InterfaceSummarySection {
        semantic: TerminalPsiIdentity {
            vocabulary_marker,
            program_fingerprint,
        },
        abi_hash,
        content_sha256,
        identities,
        public_decls,
        public_types,
        public_fields,
        machine_summaries,
        machine_content_digests,
    };

    let work_units = (summary.identities.len() as u64)
        .saturating_add(summary.public_decls.len() as u64)
        .saturating_add(summary.public_types.len() as u64)
        .saturating_add(summary.public_fields.len() as u64)
        .saturating_add(summary.machine_summaries.len() as u64);
    account.charge("validate interface summary", work_units)?;
    validate_interface_summary(&summary)?;
    debug_assert_eq!(encode_raw_summary(&summary).unwrap(), bytes);
    Ok(summary)
}

/// Admits a decoded Section 6 interface summary under an explicit receiving-host trust policy
/// (`stage_trust.md`).
///
/// Rejects any summary whose exact `(semantic, abi_hash, content_sha256)` is not explicitly
/// authorized by `policy`, or whose recomputed `abi_hash` disagrees with its payload.
pub fn admit_interface_summary(
    summary: InterfaceSummarySection,
    policy: &InterfaceSummaryTrustPolicy,
) -> Result<AdmittedInterfaceSummary, InterfaceSummaryError> {
    validate_interface_summary(&summary)?;
    let mut matching_semantic = None;
    for trusted in &policy.trusted_artifacts {
        if trusted.semantic == summary.semantic {
            matching_semantic = Some(*trusted);
            if trusted.expected_abi_hash == summary.abi_hash
                && trusted.expected_content_sha256 == summary.content_sha256
            {
                return Ok(AdmittedInterfaceSummary { section: summary });
            }
        }
    }
    if let Some(trusted) = matching_semantic {
        if trusted.expected_abi_hash != summary.abi_hash {
            return Err(InterfaceSummaryError::AbiHashMismatch {
                expected: trusted.expected_abi_hash,
                actual: summary.abi_hash,
            });
        }
        return Err(InterfaceSummaryError::ContentDigestMismatch {
            expected: trusted.expected_content_sha256,
            actual: summary.content_sha256,
        });
    }
    Err(InterfaceSummaryError::UntrustedArtifact(summary.semantic))
}

/// Encodes a modular container with its required Section 6 summary and semantic module.
pub fn encode_modular_psi(
    module: &TerminalModule,
    summary: &InterfaceSummarySection,
) -> Result<Vec<u8>, InterfaceSummaryError> {
    let module_bytes = encode_module(module)?;
    if summary.semantic.program_fingerprint != crate::encoded_fingerprint(module, &module_bytes)
        || summary.semantic.vocabulary_marker != module.vocabulary_marker
    {
        return Err(InterfaceSummaryError::UntrustedArtifact(summary.semantic));
    }
    let expected_content = hash_content(CONTENT_DIGEST_DOMAIN, &module_bytes);
    if summary.content_sha256 != expected_content {
        return Err(InterfaceSummaryError::ContentDigestMismatch {
            expected: expected_content,
            actual: summary.content_sha256,
        });
    }
    Ok(pack_modular_psi_bytes(
        &encode_interface_summary(summary)?,
        &module_bytes,
    ))
}

/// Packs pre-encoded Section 6 (`PSISUM\0\0`) bytes and `PSITERM\0` module bytes into a modular
/// `.psi` container (`PSIMOD\0\0`).
pub fn pack_modular_psi_bytes(summary_bytes: &[u8], module_bytes: &[u8]) -> Vec<u8> {
    let extra_summary = 8 + summary_bytes.len();
    let mut out = Vec::with_capacity(
        MODULAR_PSI_MAGIC.len() + 2 + 1 + extra_summary + 8 + module_bytes.len(),
    );
    out.extend_from_slice(MODULAR_PSI_MAGIC);
    out.extend_from_slice(&MODULAR_PSI_FORMAT_MARKER.to_le_bytes());
    out.push(InterfaceSummaryPresence::Present as u8);
    out.extend_from_slice(&(summary_bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(summary_bytes);
    out.extend_from_slice(&(module_bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(module_bytes);
    out
}

/// Extracts the raw Section 6 (`PSISUM\0\0`) slice from either a standalone `PSISUM\0\0` buffer or
/// a modular `PSIMOD\0\0` container in O(1) without touching or decoding the `PSITERM\0` module
/// bodies.
pub fn slice_interface_summary_bytes(bytes: &[u8]) -> Result<&[u8], InterfaceSummaryError> {
    if bytes.starts_with(INTERFACE_SUMMARY_MAGIC) {
        return Ok(bytes);
    }
    let (summary, _) = modular_sections(bytes)?;
    Ok(summary)
}

/// Loads and admits Section 6 interface summaries in **O(summary size)** from either standalone
/// `PSISUM\0\0` bytes or a modular `PSIMOD\0\0` container, without decoding full machine bodies.
pub fn load_psi_interface_summary(
    bytes: &[u8],
    policy: &InterfaceSummaryTrustPolicy,
    limits: PsiLoadLimits,
) -> Result<AdmittedInterfaceSummary, InterfaceSummaryError> {
    let summary_slice = slice_interface_summary_bytes(bytes)?;
    let mut account = LoadAccount::open(limits, summary_slice.len())?;
    let summary = decode_interface_summary_within(summary_slice, &mut account)?;
    admit_interface_summary(summary, policy)
}

/// Extracts the semantic module from a modular container without decoding either section.
pub fn slice_semantic_module_bytes(bytes: &[u8]) -> Result<&[u8], InterfaceSummaryError> {
    let (_, module) = modular_sections(bytes)?;
    Ok(module)
}

fn modular_sections(bytes: &[u8]) -> Result<(&[u8], &[u8]), InterfaceSummaryError> {
    if !bytes.starts_with(MODULAR_PSI_MAGIC) {
        return Err(InterfaceSummaryError::InvalidMagic);
    }
    let mut reader = Reader::new(bytes);
    let _ = reader.take(MODULAR_PSI_MAGIC.len())?;
    let format_marker = reader.u16()?;
    if format_marker != MODULAR_PSI_FORMAT_MARKER {
        return Err(InterfaceSummaryError::UnsupportedFormatMarker(
            format_marker,
        ));
    }
    decode_presence_flag(&mut reader)?;
    let summary_len =
        usize::try_from(reader.u64()?).map_err(|_| InterfaceSummaryError::UnexpectedEnd)?;
    let summary = reader.take(summary_len)?;
    if !summary.starts_with(INTERFACE_SUMMARY_MAGIC) {
        return Err(InterfaceSummaryError::InvalidMagic);
    }
    let module_len =
        usize::try_from(reader.u64()?).map_err(|_| InterfaceSummaryError::UnexpectedEnd)?;
    let module_slice = reader.take(module_len)?;
    if reader.remaining() != 0 {
        return Err(InterfaceSummaryError::TrailingBytes(reader.remaining()));
    }
    Ok((summary, module_slice))
}

/// 64-byte-aligned owned backing buffer for a canonical `PSIALN\0\0` machine-summary region.
///
/// [`FlatSlab`] owns the alignment, so the bytes can be opened in place or written to a file
/// unchanged.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AlignedMachineSummaryBuffer {
    slab: FlatSlab,
    semantic: TerminalPsiIdentity,
    abi_hash: InterfaceAbiDigest,
    content_sha256: InterfaceContentDigest,
}

impl AlignedMachineSummaryBuffer {
    /// Returns the raw 64-byte-aligned byte slice of the `PSIALN\0\0` buffer (128-byte header +
    /// `machine_count * 64` bytes of naturally aligned `MachineSummary` records).
    pub fn as_bytes(&self) -> &[u8] {
        self.slab.as_bytes()
    }

    pub const fn semantic(&self) -> TerminalPsiIdentity {
        self.semantic
    }

    pub const fn abi_hash(&self) -> InterfaceAbiDigest {
        self.abi_hash
    }

    pub const fn content_sha256(&self) -> InterfaceContentDigest {
        self.content_sha256
    }

    pub const fn trusted_artifact(&self) -> TrustedInterfaceArtifact {
        TrustedInterfaceArtifact {
            semantic: self.semantic,
            expected_abi_hash: self.abi_hash,
            expected_content_sha256: self.content_sha256,
        }
    }

    /// Copies raw `PSIALN\0\0` bytes into a naturally 64-byte-aligned backing allocation
    /// and verifies header, bounds, canonical ordering, `abi_hash`, `content_sha256`, and
    /// explicit host trust (`stage_trust.md`) before returning.
    pub fn from_bytes_verified(
        bytes: &[u8],
        policy: &InterfaceSummaryTrustPolicy,
    ) -> Result<Self, InterfaceSummaryError> {
        let slab = FlatSlab::from_bytes(bytes)?;
        let (semantic, abi_hash, content_sha256) = {
            let view = AlignedMachineSummaryView::open(slab.as_bytes(), policy)?;
            (view.semantic, view.abi_hash, view.content_sha256)
        };
        Ok(Self {
            slab,
            semantic,
            abi_hash,
            content_sha256,
        })
    }
}

/// Computes the canonical domain-separated digest over the raw 64-byte-aligned `MachineSummary`
/// table bytes with zero heap allocations.
pub fn compute_aligned_table_abi_hash(table_bytes: &[u8]) -> InterfaceAbiDigest {
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(ALIGNED_TABLE_ABI_DOMAIN);
    digest.raw(&(table_bytes.len() as u64).to_le_bytes());
    digest.raw(table_bytes);
    InterfaceAbiDigest::from_bytes(digest.finish())
}

/// Encodes a validated [`InterfaceSummarySection`]'s `machine_summaries` into a naturally
/// 64-byte-aligned `PSIALN\0\0` buffer for zero-copy, zero-allocation reads.
pub fn encode_aligned_machine_summaries(
    summary: &InterfaceSummarySection,
) -> Result<AlignedMachineSummaryBuffer, InterfaceSummaryError> {
    validate_interface_summary(summary)?;
    let machine_count = u32::try_from(summary.machine_summaries.len())
        .map_err(|_| InterfaceSummaryError::InvalidAlignedHeader("machine count exceeds u32"))?;
    let table_byte_len = summary.machine_summaries.len().checked_mul(64).ok_or(
        InterfaceSummaryError::InvalidAlignedHeader("aligned table byte length overflow"),
    )?;
    let byte_len = ALIGNED_MACHINE_SUMMARY_HEADER_BYTES
        .checked_add(table_byte_len)
        .ok_or(InterfaceSummaryError::InvalidAlignedHeader(
            "aligned buffer byte length overflow",
        ))?;

    let mut writer = FlatSlabWriter::new(byte_len)?;
    writer.header(SlabHeader {
        magic: *ALIGNED_MACHINE_SUMMARY_MAGIC,
        format_marker: ALIGNED_MACHINE_SUMMARY_FORMAT_MARKER,
        vocabulary_marker: summary.semantic.vocabulary_marker.get(),
        row_count: machine_count,
    })?;
    writer.bytes(summary.semantic.program_fingerprint.as_bytes())?;
    // The table digest covers the rows below, so fill its slot after them.
    let abi_hash_offset = writer.written().len();
    writer.bytes(&[0; 32])?;
    writer.bytes(summary.content_sha256.as_bytes())?;
    writer.u64(table_byte_len as u64)?;
    writer.u64(0)?;
    for machine in &summary.machine_summaries {
        writer.bytes(&machine_bytes(machine))?;
    }
    let abi_hash =
        compute_aligned_table_abi_hash(&writer.written()[ALIGNED_MACHINE_SUMMARY_HEADER_BYTES..]);
    writer.overwrite(abi_hash_offset, abi_hash.as_bytes())?;

    Ok(AlignedMachineSummaryBuffer {
        slab: writer.finish()?,
        semantic: summary.semantic,
        abi_hash,
        content_sha256: summary.content_sha256,
    })
}

/// Zero-copy, zero-allocation read-only view over a naturally 64-byte-aligned `PSIALN\0\0`
/// `MachineSummary` byte region (e.g., an `mmap`'d or aligned buffer).
///
/// Construction via [`AlignedMachineSummaryView::open`] verifies 64-byte alignment, exact bounds,
/// canonical header fields, explicit host trust (`stage_trust.md`), and the aligned-table digest
/// without allocating a single heap buffer or copying the table.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AlignedMachineSummaryView<'a> {
    semantic: TerminalPsiIdentity,
    abi_hash: InterfaceAbiDigest,
    content_sha256: InterfaceContentDigest,
    machine_count: usize,
    table_bytes: &'a [u8],
}

impl<'a> AlignedMachineSummaryView<'a> {
    /// Opens a zero-copy 64-byte-aligned read-only view after verifying alignment, bounds,
    /// canonical header fields, explicit host trust (`stage_trust.md`), and table digest.
    pub fn open(
        bytes: &'a [u8],
        policy: &InterfaceSummaryTrustPolicy,
    ) -> Result<Self, InterfaceSummaryError> {
        let mut cursor = AlignedSlabCursor::open(bytes)?;
        if bytes.len() < ALIGNED_MACHINE_SUMMARY_HEADER_BYTES {
            return Err(InterfaceSummaryError::UnexpectedEnd);
        }
        let header = cursor.header(ALIGNED_MACHINE_SUMMARY_MAGIC)?;
        if header.format_marker != ALIGNED_MACHINE_SUMMARY_FORMAT_MARKER {
            return Err(InterfaceSummaryError::UnsupportedFormatMarker(
                header.format_marker,
            ));
        }
        let vocabulary_marker = VocabularyMarker::new(header.vocabulary_marker).ok_or(
            InterfaceSummaryError::UnsupportedVocabularyMarker(header.vocabulary_marker),
        )?;
        let machine_count = header.row_count as usize;
        let program_fingerprint = SemanticFingerprint::from_bytes(cursor.array()?);
        if program_fingerprint == SemanticFingerprint::from_bytes([0u8; 32]) {
            return Err(InterfaceSummaryError::ZeroCommitment("program_fingerprint"));
        }
        let abi_hash = InterfaceAbiDigest::from_bytes(cursor.array()?);
        if abi_hash.is_zero() {
            return Err(InterfaceSummaryError::ZeroCommitment("abi_hash"));
        }
        let content_sha256 = InterfaceContentDigest::from_bytes(cursor.array()?);
        if content_sha256.is_zero() {
            return Err(InterfaceSummaryError::ZeroCommitment("content_sha256"));
        }
        let table_byte_len_u64 = cursor.u64()?;
        if cursor.u64()? != 0 {
            return Err(InterfaceSummaryError::InvalidAlignedHeader(
                "reserved header bytes must be zero",
            ));
        }
        let expected_table_bytes = (machine_count as u64).checked_mul(64).ok_or(
            InterfaceSummaryError::InvalidAlignedHeader("machine_count * 64 overflow"),
        )?;
        if table_byte_len_u64 != expected_table_bytes {
            return Err(InterfaceSummaryError::InvalidAlignedHeader(
                "table_byte_len disagrees with machine_count * 64",
            ));
        }
        let table_byte_len = usize::try_from(expected_table_bytes)
            .map_err(|_| InterfaceSummaryError::UnexpectedEnd)?;
        let table_bytes = cursor.take(table_byte_len)?;
        if cursor.remaining() != 0 {
            return Err(InterfaceSummaryError::TrailingBytes(cursor.remaining()));
        }

        let semantic = TerminalPsiIdentity {
            vocabulary_marker,
            program_fingerprint,
        };

        // Explicit host trust verification (`stage_trust.md`) before exposing any record.
        let mut matching_semantic = None;
        let mut authorized = false;
        for trusted in &policy.trusted_artifacts {
            if trusted.semantic == semantic {
                matching_semantic = Some(*trusted);
                if trusted.expected_abi_hash == abi_hash
                    && trusted.expected_content_sha256 == content_sha256
                {
                    authorized = true;
                    break;
                }
            }
        }
        if !authorized {
            if let Some(trusted) = matching_semantic {
                if trusted.expected_abi_hash != abi_hash {
                    return Err(InterfaceSummaryError::AbiHashMismatch {
                        expected: trusted.expected_abi_hash,
                        actual: abi_hash,
                    });
                }
                return Err(InterfaceSummaryError::ContentDigestMismatch {
                    expected: trusted.expected_content_sha256,
                    actual: content_sha256,
                });
            }
            return Err(InterfaceSummaryError::UntrustedArtifact(semantic));
        }

        let computed_abi_hash = compute_aligned_table_abi_hash(table_bytes);
        if computed_abi_hash != abi_hash {
            return Err(InterfaceSummaryError::AbiHashMismatch {
                expected: computed_abi_hash,
                actual: abi_hash,
            });
        }

        // Verify strictly increasing nonzero decl_ids and reserved flag/crash bits in one linear pass.
        let mut previous_decl_id = 0u64;
        for (index, slot) in table_bytes.as_chunks::<64>().0.iter().enumerate() {
            let decl_id = u64::from_le_bytes(slot[0..8].try_into().expect("8-byte decl_id"));
            if decl_id == 0 {
                return Err(InterfaceSummaryError::ZeroIdentity(
                    "MachineSummary.decl_id",
                ));
            }
            if index > 0 && decl_id <= previous_decl_id {
                return Err(InterfaceSummaryError::NonCanonicalOrder(
                    "aligned machine_summaries by decl_id",
                ));
            }
            previous_decl_id = decl_id;
            let crashes_mask =
                u32::from_le_bytes(slot[48..52].try_into().expect("4-byte crashes_mask"));
            let unknown_crashes = crashes_mask & !CRASH_MASK_KNOWN;
            if unknown_crashes != 0 {
                return Err(InterfaceSummaryError::ReservedBits(
                    "MachineSummary.crashes_mask",
                    unknown_crashes,
                ));
            }
            let flags = u32::from_le_bytes(slot[52..56].try_into().expect("4-byte flags"));
            let unknown_flags = flags & !MACHINE_SUMMARY_KNOWN_FLAGS;
            if unknown_flags != 0 {
                return Err(InterfaceSummaryError::ReservedBits(
                    "MachineSummary.flags",
                    unknown_flags,
                ));
            }
        }

        Ok(Self {
            semantic,
            abi_hash,
            content_sha256,
            machine_count,
            table_bytes,
        })
    }

    pub const fn semantic(&self) -> TerminalPsiIdentity {
        self.semantic
    }

    pub const fn abi_hash(&self) -> InterfaceAbiDigest {
        self.abi_hash
    }

    pub const fn content_sha256(&self) -> InterfaceContentDigest {
        self.content_sha256
    }

    pub const fn len(&self) -> usize {
        self.machine_count
    }

    pub const fn is_empty(&self) -> bool {
        self.machine_count == 0
    }

    /// Reads one naturally 64-byte-aligned `MachineSummary` directly from the backing slice in O(1)
    /// with zero heap allocations.
    pub fn get(&self, index: usize) -> Option<MachineSummary> {
        self.table_bytes
            .as_chunks::<64>()
            .0
            .get(index)
            .map(read_machine_summary)
    }

    /// O(log N) binary search directly over the 64-byte-aligned backing slice with zero heap
    /// allocations and zero full-table copies.
    pub fn lookup(&self, decl_id: u64) -> Option<MachineSummary> {
        let mut low = 0usize;
        let mut high = self.machine_count;
        while low < high {
            let mid = low + (high - low) / 2;
            let slot = &self.table_bytes.as_chunks::<64>().0[mid];
            let mid_id = u64::from_le_bytes(*slot.first_chunk().unwrap());
            match mid_id.cmp(&decl_id) {
                std::cmp::Ordering::Less => low = mid + 1,
                std::cmp::Ordering::Greater => high = mid,
                std::cmp::Ordering::Equal => return Some(read_machine_summary(slot)),
            }
        }
        None
    }

    pub fn iter(&self) -> AlignedMachineSummaryIter<'a> {
        AlignedMachineSummaryIter {
            view: *self,
            index: 0,
        }
    }
}

#[derive(Debug, Clone)]
pub struct AlignedMachineSummaryIter<'a> {
    view: AlignedMachineSummaryView<'a>,
    index: usize,
}

impl Iterator for AlignedMachineSummaryIter<'_> {
    type Item = MachineSummary;

    fn next(&mut self) -> Option<Self::Item> {
        let item = self.view.get(self.index)?;
        self.index += 1;
        Some(item)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.view.machine_count.saturating_sub(self.index);
        (remaining, Some(remaining))
    }
}

impl ExactSizeIterator for AlignedMachineSummaryIter<'_> {}

fn declaration_bytes(decl: &PublicDeclSummary) -> [u8; PUBLIC_DECL_WIRE_BYTES] {
    let mut row = [0; PUBLIC_DECL_WIRE_BYTES];
    row[..8].copy_from_slice(&decl.decl_id.to_le_bytes());
    row[8] = decl.kind as u8;
    row[9..13].copy_from_slice(&decl.name_index.to_le_bytes());
    row[13..17].copy_from_slice(&decl.flags.to_le_bytes());
    row[17..21].copy_from_slice(&decl.first_member.to_le_bytes());
    row[21..25].copy_from_slice(&decl.member_count.to_le_bytes());
    row[25..].copy_from_slice(&decl.abi_hash.to_le_bytes());
    row
}

#[inline]
fn machine_bytes(machine: &MachineSummary) -> [u8; 64] {
    let mut slot = [0; 64];
    slot[0..8].copy_from_slice(&machine.decl_id.to_le_bytes());
    slot[8..16].copy_from_slice(&machine.reaches_mask.to_le_bytes());
    slot[16..24].copy_from_slice(&machine.write_frame.to_le_bytes());
    slot[24..32].copy_from_slice(&machine.ret_lo.to_le_bytes());
    slot[32..40].copy_from_slice(&machine.ret_hi.to_le_bytes());
    slot[40..48].copy_from_slice(&machine.abi_hash.to_le_bytes());
    slot[48..52].copy_from_slice(&machine.crashes_mask.to_le_bytes());
    slot[52..56].copy_from_slice(&machine.flags.to_le_bytes());
    slot[56..60].copy_from_slice(&machine.frame_bytes.to_le_bytes());
    slot[60..64].copy_from_slice(&machine.code_offset.to_le_bytes());
    slot
}

fn read_machine_summary(slot: &[u8; 64]) -> MachineSummary {
    let (wide, narrow) = slot.split_at(48);
    let wide = wide.as_chunks::<8>().0;
    let narrow = narrow.as_chunks::<4>().0;
    MachineSummary {
        decl_id: u64::from_le_bytes(wide[0]),
        reaches_mask: u64::from_le_bytes(wide[1]),
        write_frame: u64::from_le_bytes(wide[2]),
        ret_lo: i64::from_le_bytes(wide[3]),
        ret_hi: i64::from_le_bytes(wide[4]),
        abi_hash: u64::from_le_bytes(wide[5]),
        crashes_mask: u32::from_le_bytes(narrow[0]),
        flags: u32::from_le_bytes(narrow[1]),
        frame_bytes: u32::from_le_bytes(narrow[2]),
        code_offset: u32::from_le_bytes(narrow[3]),
    }
}

pub(crate) fn decode_presence_flag(
    reader: &mut Reader<'_>,
) -> Result<InterfaceSummaryPresence, InterfaceSummaryError> {
    match reader.u8()? {
        1 => Ok(InterfaceSummaryPresence::Present),
        tag => Err(InterfaceSummaryError::InvalidTag(
            "InterfaceSummaryPresence",
            tag,
        )),
    }
}

pub(crate) fn decode_public_decl_kind(
    reader: &mut Reader<'_>,
) -> Result<PublicDeclKind, InterfaceSummaryError> {
    match reader.u8()? {
        1 => Ok(PublicDeclKind::Data),
        2 => Ok(PublicDeclKind::Machine),
        3 => Ok(PublicDeclKind::Trait),
        4 => Ok(PublicDeclKind::Conformance),
        5 => Ok(PublicDeclKind::Domain),
        6 => Ok(PublicDeclKind::Const),
        7 => Ok(PublicDeclKind::Proposition),
        tag => Err(InterfaceSummaryError::InvalidTag("PublicDeclKind", tag)),
    }
}

pub(crate) fn decode_public_type_kind(
    reader: &mut Reader<'_>,
) -> Result<PublicTypeKind, InterfaceSummaryError> {
    match reader.u8()? {
        1 => Ok(PublicTypeKind::Unit),
        2 => Ok(PublicTypeKind::Bool),
        3 => Ok(PublicTypeKind::Int),
        4 => Ok(PublicTypeKind::Float),
        5 => Ok(PublicTypeKind::Ref),
        6 => Ok(PublicTypeKind::Array),
        7 => Ok(PublicTypeKind::Slice),
        8 => Ok(PublicTypeKind::Record),
        9 => Ok(PublicTypeKind::Sum),
        10 => Ok(PublicTypeKind::Callable),
        tag => Err(InterfaceSummaryError::InvalidTag("PublicTypeKind", tag)),
    }
}

fn encode_raw_summary(summary: &InterfaceSummarySection) -> Result<Vec<u8>, InterfaceSummaryError> {
    // Fixed header, five count prefixes and all payloads except the implicit empty identity.
    let identity_bytes: usize = summary
        .identities
        .iter()
        .skip(1)
        .map(|entry| 4 + entry.len())
        .sum();
    let capacity = INTERFACE_SUMMARY_MAGIC.len()
        + 2
        + 2
        + 3 * 32
        + 5 * 4
        + identity_bytes
        + summary.public_decls.len() * PUBLIC_DECL_WIRE_BYTES
        + summary.public_types.len() * PUBLIC_TYPE_WIRE_BYTES
        + summary.public_fields.len() * PUBLIC_FIELD_WIRE_BYTES
        + summary.machine_summaries.len() * MACHINE_SUMMARY_WIRE_BYTES;
    let mut writer = Writer::with_bytes(Vec::with_capacity(capacity));
    writer.bytes(INTERFACE_SUMMARY_MAGIC);
    writer.u16(INTERFACE_SUMMARY_FORMAT_MARKER);
    writer.u16(summary.semantic.vocabulary_marker.get());
    writer.bytes(summary.semantic.program_fingerprint.as_bytes());
    writer.bytes(summary.abi_hash.as_bytes());
    writer.bytes(summary.content_sha256.as_bytes());

    writer.len("interface summary identities", summary.identities.len())?;
    for entry in summary.identities.iter().skip(1) {
        writer.string("interface summary identity", entry)?;
    }

    writer.len("public declarations", summary.public_decls.len())?;
    for decl in &summary.public_decls {
        writer.bytes(&declaration_bytes(decl));
    }

    writer.len("public types", summary.public_types.len())?;
    for ty in &summary.public_types {
        writer.u64(ty.type_id);
        writer.u8(ty.kind as u8);
        writer.u8(ty.flags);
        writer.u16(ty.bit_width);
        writer.u32(ty.name_index);
        writer.u32(ty.byte_size);
        writer.u32(ty.align);
    }

    writer.len("public fields", summary.public_fields.len())?;
    for field in &summary.public_fields {
        writer.u64(field.field_id);
        writer.u32(field.name_index);
        writer.u64(field.type_id);
        writer.u32(field.byte_offset);
        writer.u32(field.byte_size);
        writer.u32(field.flags);
    }

    writer.len("machine summaries", summary.machine_summaries.len())?;
    for (machine, digest) in summary
        .machine_summaries
        .iter()
        .zip(&summary.machine_content_digests)
    {
        writer.bytes(&machine_bytes(machine));
        writer.bytes(digest.as_bytes());
    }

    Ok(writer.finish())
}

fn validate_identities(identities: &[std::sync::Arc<str>]) -> Result<(), InterfaceSummaryError> {
    if identities.first().map(AsRef::as_ref) != Some("") {
        return Err(InterfaceSummaryError::InvalidIdentityTable(
            "identity table entry 0 must be empty",
        ));
    }
    let non_empty = &identities[1..];
    for entry in non_empty {
        if entry.is_empty() || entry.len() > MAX_IDENTITY_BYTES {
            return Err(InterfaceSummaryError::InvalidIdentityTable(
                "identity entry must be non-empty and <= 1 MiB",
            ));
        }
    }
    // Check uniqueness without HashMap/BTreeMap; skip allocating when already sorted.
    if non_empty.len() > 1 && !non_empty.windows(2).all(|pair| pair[0] < pair[1]) {
        let mut sorted_refs: Vec<&[u8]> = non_empty.iter().map(|entry| entry.as_bytes()).collect();
        sorted_refs.sort_unstable();
        for pair in sorted_refs.windows(2) {
            if pair[0] == pair[1] {
                return Err(InterfaceSummaryError::InvalidIdentityTable(
                    "duplicate identity string",
                ));
            }
        }
    }
    Ok(())
}

fn ensure_identity(identities: &mut Vec<std::sync::Arc<str>>, candidate: u32) -> u32 {
    if candidate != 0 && (candidate as usize) < identities.len() {
        return candidate;
    }
    let mut suffix = identities.len();
    let fallback = loop {
        let name = format!("__anon_{suffix}");
        if !identities
            .iter()
            .any(|existing| existing.as_ref() == name.as_str())
        {
            break name;
        }
        suffix += 1;
    };
    let index = u32::try_from(identities.len()).unwrap_or(u32::MAX);
    identities.push(fallback.into());
    index
}

fn hash_content(domain: &[u8], bytes: &[u8]) -> InterfaceContentDigest {
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(domain);
    digest.raw(&(bytes.len() as u64).to_le_bytes());
    digest.raw(bytes);
    InterfaceContentDigest::from_bytes(digest.finish())
}

fn short_digest(domain: &[u8], chunks: &[&[u8]]) -> u64 {
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(domain);
    for chunk in chunks {
        digest.raw(&(chunk.len() as u64).to_le_bytes());
        digest.raw(chunk);
    }
    let full = digest.finish();
    u64::from_le_bytes([
        full[0], full[1], full[2], full[3], full[4], full[5], full[6], full[7],
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decode_module;
    use crate::semantic_module::entry_tests::{identity_table, unit_machine};
    use semantic_vocabulary::{
        BlockId, ContractId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId,
        OperationId, Proposition, ScalarType, ValueId,
    };
    use std::time::Instant;
    use terminal_psi::{
        Block, NominalDeclarationIdentity, Operation, OperationKind, OperationResult, Terminator,
        ValueDeclaration,
    };

    fn build_module_with_machines(machine_count: usize, ops_per_machine: usize) -> TerminalModule {
        let entry_id = MachineId::new(1).unwrap();
        let mut module = TerminalModule::for_entry(entry_id);
        module.identities = identity_table(u32::try_from(machine_count + 4).unwrap());
        let u32_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let mut next_op_id = 1u64;
        let mut next_val_id = 1u64;

        for machine_idx in 0..machine_count {
            let ordinal = (machine_idx + 1) as u64;
            let machine_id = MachineId::new(ordinal).unwrap();
            let mut machine = unit_machine(machine_id);
            machine.contract.id = ContractId::new(ordinal).unwrap();
            if let Some(decl) = machine.declaration.as_mut() {
                decl.machine = NominalDeclarationIdentity::new(
                    terminal_psi::TerminalIdentityIndex((machine_idx + 1) as u32),
                );
            }
            let block_id = BlockId::new(ordinal).unwrap();
            let edge_id = EdgeId::new(ordinal).unwrap();

            let mut operations = Vec::with_capacity(ops_per_machine);
            for _ in 0..ops_per_machine {
                let op_id = OperationId::new(next_op_id).unwrap();
                next_op_id += 1;
                let val_id = ValueId::new(next_val_id).unwrap();
                next_val_id += 1;
                operations.push(Operation {
                    id: op_id,
                    static_reach_binding: None,
                    required_contract: None,
                    suspension_crossing: None,
                    result: OperationResult::Scalar(ValueDeclaration {
                        id: val_id,
                        scalar_type: u32_type,
                        qualifications: Default::default(),
                    }),
                    kind: OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(42),
                    },
                });
            }
            machine.entry = block_id;
            machine.blocks = vec![Block {
                assembly_exit: None,
                id: block_id,
                parameters: Vec::new(),
                erased_scalar_formals: Vec::new(),
                erased_proof_formals: Vec::new(),
                structural_parameters: Vec::new(),
                operations,
                terminator: Terminator::ReturnUnit {
                    edge: edge_id,
                    cleanup_actions: Vec::new(),
                },
            }];
            module.machines.push(machine);
        }
        module
    }

    #[test]
    fn summary_rows_match_canonical_field_order() {
        let summary = derive_interface_summary(&build_module_with_machines(3, 1)).unwrap();
        let mut expected = Writer::default();
        let decl = &summary.public_decls[0];
        expected.u64(decl.decl_id);
        expected.u8(decl.kind as u8);
        expected.u32(decl.name_index);
        expected.u32(decl.flags);
        expected.u32(decl.first_member);
        expected.u32(decl.member_count);
        expected.u64(decl.abi_hash);
        assert_eq!(declaration_bytes(decl).as_slice(), expected.as_bytes());

        let mut machine = summary.machine_summaries[0];
        machine.ret_lo = -123456789;
        machine.ret_hi = 987654321;
        machine.frame_bytes = 0x12345678;
        machine.code_offset = 0xabcdef01;
        expected.clear();
        expected.u64(machine.decl_id);
        expected.u64(machine.reaches_mask);
        expected.u64(machine.write_frame);
        expected.bytes(&machine.ret_lo.to_le_bytes());
        expected.bytes(&machine.ret_hi.to_le_bytes());
        expected.u64(machine.abi_hash);
        expected.u32(machine.crashes_mask);
        expected.u32(machine.flags);
        expected.u32(machine.frame_bytes);
        expected.u32(machine.code_offset);
        let slot = machine_bytes(&machine);
        assert_eq!(slot.as_slice(), expected.as_bytes());
        assert_eq!(read_machine_summary(&slot), machine);
        let bytes = encode_interface_summary(&summary).unwrap();
        for missing in 1..=MACHINE_SUMMARY_WIRE_BYTES {
            assert!(decode_interface_summary(&bytes[..bytes.len() - missing]).is_err());
        }
    }

    #[test]
    fn decl_members_returns_empty_on_out_of_bounds_or_overflowing_range() {
        let module = build_module_with_machines(1, 2);
        let summary = derive_interface_summary(&module).expect("derive");
        let valid_decl = PublicDeclSummary {
            decl_id: 1,
            kind: PublicDeclKind::Data,
            name_index: 0,
            flags: 0,
            first_member: 0,
            member_count: summary.public_fields.len() as u32,
            abi_hash: 0,
        };
        assert_eq!(
            summary.decl_members(&valid_decl).len(),
            summary.public_fields.len()
        );

        let oob_decl = PublicDeclSummary {
            first_member: summary.public_fields.len() as u32 + 1,
            member_count: 1,
            ..valid_decl
        };
        assert!(summary.decl_members(&oob_decl).is_empty());

        let overflowing_decl = PublicDeclSummary {
            first_member: u32::MAX,
            member_count: u32::MAX,
            ..valid_decl
        };
        assert!(summary.decl_members(&overflowing_decl).is_empty());
    }

    /// Lists the machines whose `abi_hash` and whose content digest differ between two modules.
    fn changed_machines(before: &TerminalModule, after: &TerminalModule) -> (Vec<u64>, Vec<u64>) {
        let before = derive_interface_summary(before).expect("derive before");
        let after = derive_interface_summary(after).expect("derive after");
        assert_eq!(
            before.machine_summaries.len(),
            after.machine_summaries.len()
        );
        let mut abi_changes = Vec::new();
        let mut content_changes = Vec::new();
        for (index, (old, new)) in before
            .machine_summaries
            .iter()
            .zip(&after.machine_summaries)
            .enumerate()
        {
            assert_eq!(old.decl_id, new.decl_id);
            if old.abi_hash != new.abi_hash {
                abi_changes.push(old.decl_id);
            }
            if before.machine_content_digests[index] != after.machine_content_digests[index] {
                content_changes.push(old.decl_id);
            }
        }
        (abi_changes, content_changes)
    }

    #[test]
    fn body_edit_changes_only_that_machines_content_digest() {
        let before = build_module_with_machines(4, 3);
        let mut after = before.clone();
        // Same block and operation counts, one different constant.
        after.machines[1].blocks[0].operations[2].kind = OperationKind::IntegerConstant {
            value: IntegerValue::Unsigned(43),
        };
        assert_eq!(changed_machines(&before, &after), (vec![], vec![2]));
    }

    #[test]
    fn parameter_type_edit_changes_that_machines_abi_hash() {
        let with_parameter = |bits: u16| {
            let mut module = build_module_with_machines(3, 1);
            let machine = &mut module.machines[2];
            machine.declaration.as_mut().unwrap().parameter_types =
                vec![terminal_psi::TerminalIdentityIndex(3)];
            machine.parameters = vec![ValueDeclaration {
                id: ValueId::new(100).unwrap(),
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, bits).unwrap(),
                ),
                qualifications: Default::default(),
            }];
            machine.parameter_order = vec![terminal_psi::BoundaryParameterKind::Scalar];
            module
        };
        // The parameter count is equal; only its width differs.
        assert_eq!(
            changed_machines(&with_parameter(32), &with_parameter(64)),
            (vec![3], vec![3])
        );
    }

    #[test]
    fn contract_clause_edit_changes_that_machines_abi_hash() {
        let with_clause = |proposition: Proposition| {
            let mut module = build_module_with_machines(3, 1);
            module.machines[0].contract.requires = vec![proposition];
            module
        };
        // Both headers have one `requires` clause; only its meaning differs.
        assert_eq!(
            changed_machines(
                &with_clause(Proposition::Truth),
                &with_clause(Proposition::Falsehood)
            ),
            (vec![1], vec![1])
        );
    }

    #[test]
    fn machine_summary_is_exact_64_byte_cache_line() {
        assert_eq!(std::mem::size_of::<MachineSummary>(), 64);
    }

    #[test]
    fn section6_round_trip_and_explicit_trust_admission() {
        let module = build_module_with_machines(8, 12);
        let summary = derive_interface_summary(&module).expect("derive section 6 summary");
        assert_eq!(summary.machine_summaries.len(), 8);
        assert_eq!(summary.machine_content_digests.len(), 8);

        let encoded = encode_interface_summary(&summary).expect("encode section 6");
        let decoded = decode_interface_summary(&encoded).expect("decode section 6");
        assert_eq!(decoded, summary);
        assert_eq!(
            encode_interface_summary(&decoded).expect("re-encode"),
            encoded
        );

        // O(log N) binary-search lookup without HashMap/BTreeMap.
        let (machine5, digest5) = decoded.lookup_machine(5).expect("machine 5 present");
        assert_eq!(machine5.decl_id, 5);
        assert!(!digest5.is_zero());
        assert!(decoded.lookup_machine(999).is_none());

        // stage_trust.md: empty trust policy must refuse even a cleanly decoded summary.
        let empty_policy = InterfaceSummaryTrustPolicy::default();
        assert_eq!(
            admit_interface_summary(decoded.clone(), &empty_policy),
            Err(InterfaceSummaryError::UntrustedArtifact(decoded.semantic))
        );

        // Explicit host trust admits the exact (semantic, abi_hash, content_sha256) triple.
        let policy = InterfaceSummaryTrustPolicy::authorize_summary(&decoded);
        let admitted = admit_interface_summary(decoded.clone(), &policy)
            .expect("explicit host trust admits exact summary");
        assert_eq!(admitted.section(), &decoded);

        // Tampering with ABI hash or content digest must be refused at admission.
        let mut wrong_abi_policy = policy.clone();
        wrong_abi_policy.trusted_artifacts[0].expected_abi_hash =
            InterfaceAbiDigest::from_bytes([0xAA; 32]);
        assert!(matches!(
            admit_interface_summary(decoded.clone(), &wrong_abi_policy),
            Err(InterfaceSummaryError::AbiHashMismatch { .. })
        ));

        let mut wrong_content_policy = policy;
        wrong_content_policy.trusted_artifacts[0].expected_content_sha256 =
            InterfaceContentDigest::from_bytes([0xBB; 32]);
        assert!(matches!(
            admit_interface_summary(decoded, &wrong_content_policy),
            Err(InterfaceSummaryError::ContentDigestMismatch { .. })
        ));
    }

    #[test]
    fn section6_rejects_tampering_bad_tags_reserved_bits_and_trailing_bytes() {
        let module = build_module_with_machines(3, 4);
        let summary = derive_interface_summary(&module).expect("derive");
        let encoded = encode_interface_summary(&summary).expect("encode");

        // Trailing byte rejects.
        let mut with_trailing = encoded.clone();
        with_trailing.push(0);
        assert_eq!(
            decode_interface_summary(&with_trailing),
            Err(InterfaceSummaryError::TrailingBytes(1))
        );

        // Bad magic rejects.
        let mut bad_magic = encoded.clone();
        bad_magic[0] = b'X';
        assert_eq!(
            decode_interface_summary(&bad_magic),
            Err(InterfaceSummaryError::InvalidMagic)
        );

        // Stale/unsupported format marker rejects.
        let mut bad_marker = encoded.clone();
        bad_marker[8..10].copy_from_slice(&2u16.to_le_bytes());
        assert_eq!(
            decode_interface_summary(&bad_marker),
            Err(InterfaceSummaryError::UnsupportedFormatMarker(2))
        );

        // Tampering with a machine's reaches_mask invalidates abi_hash on decode.
        let mut tampered = summary.clone();
        tampered.machine_summaries[0].reaches_mask ^= 1;
        assert!(matches!(
            validate_interface_summary(&tampered),
            Err(InterfaceSummaryError::AbiHashMismatch { .. })
        ));

        // Reserved flag bits fail closed.
        let mut bad_flags = summary.clone();
        bad_flags.machine_summaries[0].flags |= 1 << 31;
        assert!(matches!(
            validate_interface_summary(&bad_flags),
            Err(InterfaceSummaryError::ReservedBits(
                "MachineSummary.flags",
                _
            ))
        ));

        // Reserved crash mask bits fail closed.
        let mut bad_crash = summary;
        bad_crash.machine_summaries[0].crashes_mask |= 1 << 15;
        assert!(matches!(
            validate_interface_summary(&bad_crash),
            Err(InterfaceSummaryError::ReservedBits(
                "MachineSummary.crashes_mask",
                _
            ))
        ));
    }

    #[test]
    fn modular_psi_container_loads_summary_without_decoding_machine_bodies() {
        let small_bodies = build_module_with_machines(16, 4);
        let large_bodies = build_module_with_machines(16, 400);

        let small_summary = derive_interface_summary(&small_bodies).expect("small summary");
        let large_summary = derive_interface_summary(&large_bodies).expect("large summary");

        let small_container =
            encode_modular_psi(&small_bodies, &small_summary).expect("small container");
        let large_container =
            encode_modular_psi(&large_bodies, &large_summary).expect("large container");

        // Same interface -> identical summary byte length even though large_container is much bigger.
        let small_slice = slice_interface_summary_bytes(&small_container).expect("small slice");
        let large_slice = slice_interface_summary_bytes(&large_container).expect("large slice");
        assert_eq!(small_slice.len(), large_slice.len());
        assert!(large_container.len() > small_container.len() * 5);

        // Loading Section 6 must NOT read or decode the `PSITERM\0` body: even a container whose
        // body slot is 100 KiB of corrupt non-PSITERM bytes loads cleanly via Section 6.
        let corrupt_body = vec![0xFFu8; 100_000];
        let container_with_corrupt_body = pack_modular_psi_bytes(large_slice, &corrupt_body);
        let policy = InterfaceSummaryTrustPolicy::authorize_summary(&large_summary);
        let admitted = load_psi_interface_summary(
            &container_with_corrupt_body,
            &policy,
            PsiLoadLimits::default(),
        )
        .expect("load section 6 in O(summary size) without touching body bytes");
        assert_eq!(admitted.section().machine_summaries.len(), 16);
        assert!(decode_module(&corrupt_body).is_err());

        let admitted_large =
            load_psi_interface_summary(&large_container, &policy, PsiLoadLimits::default())
                .expect("load section 6 from valid modular container");
        assert_eq!(admitted_large.section().machine_summaries.len(), 16);

        // Tight max_input_bytes sized to the summary (much smaller than the full container) still succeeds!
        let tight_limits = PsiLoadLimits {
            max_input_bytes: Some((large_slice.len() + 64) as u64),
            work_units: crate::DEFAULT_LOAD_WORK_UNITS,
        };
        assert!((large_container.len() as u64) > tight_limits.max_input_bytes.unwrap());
        let admitted_tight = load_psi_interface_summary(&large_container, &policy, tight_limits)
            .expect("summary load respects O(summary size) input budget");
        assert_eq!(admitted_tight.section(), &large_summary);

        let raw = encode_module(&small_bodies).unwrap();
        assert_eq!(
            slice_semantic_module_bytes(&raw),
            Err(InterfaceSummaryError::InvalidMagic)
        );
        let mut body_only = small_container[..10].to_vec();
        body_only.push(0);
        body_only.extend_from_slice(&(raw.len() as u64).to_le_bytes());
        body_only.extend_from_slice(&raw);
        for slice in [slice_interface_summary_bytes, slice_semantic_module_bytes] {
            assert_eq!(
                slice(&body_only),
                Err(InterfaceSummaryError::InvalidTag(
                    "InterfaceSummaryPresence",
                    0
                ))
            );
        }
    }

    #[test]
    fn benchmark_summary_bulk() {
        let summary = derive_interface_summary(&build_module_with_machines(1024, 1)).unwrap();
        let bytes = encode_interface_summary(&summary).unwrap();
        assert_eq!(decode_interface_summary(&bytes).unwrap(), summary);
        for _ in 0..5 {
            let iterations = 1000;
            let start = Instant::now();
            for _ in 0..iterations {
                std::hint::black_box(
                    encode_interface_summary(std::hint::black_box(&summary)).unwrap(),
                );
            }
            let encode = start.elapsed();
            let start = Instant::now();
            for _ in 0..iterations {
                std::hint::black_box(
                    decode_interface_summary(std::hint::black_box(&bytes)).unwrap(),
                );
            }
            let decode = start.elapsed();
            let megabytes = (bytes.len() * iterations) as f64 / 1e6;
            eprintln!(
                "{} bytes, encode {:.1} MB/s, decode {:.1} MB/s",
                bytes.len(),
                megabytes / encode.as_secs_f64(),
                megabytes / decode.as_secs_f64()
            );
        }
    }

    #[test]
    fn benchmark_section6_summary_vs_full_module_decode() {
        let module = build_module_with_machines(32, 300);
        let summary = derive_interface_summary(&module).expect("derive summary");
        let container = encode_modular_psi(&module, &summary).expect("encode container");
        let summary_bytes = slice_interface_summary_bytes(&container).expect("summary slice");
        let module_bytes = slice_semantic_module_bytes(&container).expect("module slice");
        let policy = InterfaceSummaryTrustPolicy::authorize_summary(&summary);

        let iterations = 20u32;
        let t_enc_start = Instant::now();
        for _ in 0..iterations {
            let encoded = encode_interface_summary(&summary).expect("encode");
            std::hint::black_box(encoded);
        }
        let enc_elapsed = t_enc_start.elapsed();

        let t_sum_start = Instant::now();
        for _ in 0..iterations {
            let admitted =
                load_psi_interface_summary(&container, &policy, PsiLoadLimits::default())
                    .expect("load summary");
            std::hint::black_box(admitted);
        }
        let sum_elapsed = t_sum_start.elapsed();

        let t_full_start = Instant::now();
        for _ in 0..iterations {
            let decoded = decode_module(module_bytes).expect("decode full module");
            std::hint::black_box(decoded);
        }
        let full_elapsed = t_full_start.elapsed();

        eprintln!(
            "section6_bench: machines=32 ops/machine=300 summary_bytes={} module_bytes={} ratio={:.1}x encode_avg_us={:.1} summary_load_avg_us={:.1} full_decode_avg_us={:.1} speedup={:.1}x",
            summary_bytes.len(),
            module_bytes.len(),
            module_bytes.len() as f64 / summary_bytes.len() as f64,
            enc_elapsed.as_secs_f64() * 1e6 / f64::from(iterations),
            sum_elapsed.as_secs_f64() * 1e6 / f64::from(iterations),
            full_elapsed.as_secs_f64() * 1e6 / f64::from(iterations),
            full_elapsed.as_secs_f64() / sum_elapsed.as_secs_f64().max(1e-9),
        );
        assert!(summary_bytes.len() * 10 < module_bytes.len());
    }

    #[test]
    fn encode_modular_psi_rejects_mismatched_content_digest_and_ensure_identity_avoids_collisions()
    {
        let module = build_module_with_machines(2, 2);
        let summary = derive_interface_summary(&module).expect("derive summary");
        assert!(encode_modular_psi(&module, &summary).is_ok());

        let mut tampered_content = summary;
        tampered_content.content_sha256 = InterfaceContentDigest::from_bytes([0x5A; 32]);
        assert!(matches!(
            encode_modular_psi(&module, &tampered_content),
            Err(InterfaceSummaryError::ContentDigestMismatch { .. })
        ));

        let mut identities: Vec<std::sync::Arc<str>> = vec!["".into(), "__anon_2".into()];
        let generated = ensure_identity(&mut identities, 0);
        assert_eq!(generated, 2);
        assert_eq!(identities[2].as_ref(), "__anon_3");
        validate_identities(&identities).expect("generated fallback identity must stay unique");
    }

    #[test]
    fn aligned_zero_copy_view_verifies_alignment_trust_tampering_and_lookup() {
        let module = build_module_with_machines(16, 8);
        let summary = derive_interface_summary(&module).expect("derive summary");
        let aligned = encode_aligned_machine_summaries(&summary).expect("encode aligned summaries");
        let aligned_bytes = aligned.as_bytes();
        assert_eq!(aligned_bytes.as_ptr() as usize % 64, 0);
        assert_eq!(
            aligned_bytes.len(),
            ALIGNED_MACHINE_SUMMARY_HEADER_BYTES + 16 * 64
        );

        let policy = InterfaceSummaryTrustPolicy::authorize_exact(aligned.trusted_artifact());
        let view = AlignedMachineSummaryView::open(aligned_bytes, &policy)
            .expect("aligned zero-copy view opens cleanly");
        assert_eq!(view.len(), 16);
        assert!(!view.is_empty());
        for (index, expected) in summary.machine_summaries.iter().enumerate() {
            assert_eq!(view.get(index), Some(*expected));
            assert_eq!(view.lookup(expected.decl_id), Some(*expected));
        }
        assert_eq!(view.lookup(9999), None);
        assert_eq!(view.iter().collect::<Vec<_>>(), summary.machine_summaries);

        // Untrusted policy fails closed (`stage_trust.md`).
        assert_eq!(
            AlignedMachineSummaryView::open(aligned_bytes, &InterfaceSummaryTrustPolicy::default()),
            Err(InterfaceSummaryError::UntrustedArtifact(aligned.semantic()))
        );

        // Unaligned buffer fails closed before reading header.
        let mut unaligned_storage = vec![0u8; aligned_bytes.len() + 65];
        let base = unaligned_storage.as_ptr() as usize;
        let unaligned_offset = ((64 - (base % 64)) % 64) + 1;
        let unaligned_slice =
            &mut unaligned_storage[unaligned_offset..unaligned_offset + aligned_bytes.len()];
        unaligned_slice.copy_from_slice(aligned_bytes);
        assert!(matches!(
            AlignedMachineSummaryView::open(unaligned_slice, &policy),
            Err(InterfaceSummaryError::UnalignedBuffer {
                required_align: 64,
                ..
            })
        ));

        // Tampering with any byte in the 64-byte-aligned table fails closed with AbiHashMismatch.
        let mut tampered_bytes = aligned_bytes.to_vec();
        tampered_bytes[ALIGNED_MACHINE_SUMMARY_HEADER_BYTES + 8] ^= 1;
        let tampered_buffer = FlatSlab::from_bytes(&tampered_bytes).unwrap();
        assert!(matches!(
            AlignedMachineSummaryView::open(tampered_buffer.as_bytes(), &policy),
            Err(InterfaceSummaryError::AbiHashMismatch { .. })
        ));
    }

    #[test]
    fn benchmark_aligned_zero_copy_view_vs_wire_decode() {
        let module = build_module_with_machines(64, 16);
        let summary = derive_interface_summary(&module).expect("derive summary");
        let wire_bytes = encode_interface_summary(&summary).expect("encode PSISUM");
        let aligned = encode_aligned_machine_summaries(&summary).expect("encode PSIALN");
        let aligned_bytes = aligned.as_bytes();
        let wire_policy = InterfaceSummaryTrustPolicy::authorize_summary(&summary);
        let aligned_policy =
            InterfaceSummaryTrustPolicy::authorize_exact(aligned.trusted_artifact());

        let iterations = 200u32;
        let t_wire = Instant::now();
        for _ in 0..iterations {
            let admitted =
                load_psi_interface_summary(&wire_bytes, &wire_policy, PsiLoadLimits::default())
                    .expect("wire load");
            let found = admitted.section().lookup_machine(32).expect("lookup 32");
            std::hint::black_box(found);
        }
        let wire_elapsed = t_wire.elapsed();

        let t_aligned = Instant::now();
        for _ in 0..iterations {
            let view = AlignedMachineSummaryView::open(aligned_bytes, &aligned_policy)
                .expect("zero-copy open");
            let found = view.lookup(32).expect("zero-copy lookup 32");
            std::hint::black_box(found);
        }
        let aligned_elapsed = t_aligned.elapsed();

        eprintln!(
            "aligned_view_bench: machines=64 wire_bytes={} aligned_bytes={} wire_decode_us={:.1} aligned_open_lookup_us={:.1} speedup={:.2}x",
            wire_bytes.len(),
            aligned_bytes.len(),
            wire_elapsed.as_secs_f64() * 1e6 / f64::from(iterations),
            aligned_elapsed.as_secs_f64() * 1e6 / f64::from(iterations),
            wire_elapsed.as_secs_f64() / aligned_elapsed.as_secs_f64().max(1e-9),
        );
    }
}
