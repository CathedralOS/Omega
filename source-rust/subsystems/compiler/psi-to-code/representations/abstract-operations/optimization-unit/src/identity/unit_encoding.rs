// We encode a `PsiOptimizationUnit` and its `AbstractFunction` slice into
// canonical bytes or a domain-separated digest via `CanonicalBytes`.

use super::carrier_encoding::{
    encode_abstract_result, encode_access, encode_ids, encode_multiplicity, encode_optional,
    encode_scalar_type, encode_structural_parameter, encode_structural_path_segment,
};
use super::operation_encoding::encode_operation;
use super::structural_encoding::{
    encode_entry_claim, encode_projected_qualification_roster, encode_provider_candidate,
    encode_structural_type,
};
use super::{
    AbstractFunctionResult, AcceptedObligationFact, NumericId, OptimizationUnitIdentity,
    PsiOptimizationUnit, StructuralResultDeclaration,
};

// @Volatile: Bump the `.vN` suffix whenever `encode_unit` or any sub-encoder
// changes field order, tags, or included inputs so cached receipts never collide.
const UNIT_IDENTITY_DOMAIN: &[u8] = b"omega.psi-optimization-unit-content.v67\0";
pub fn recompute_psi_optimization_unit_identity(
    unit: &PsiOptimizationUnit,
) -> OptimizationUnitIdentity {
    OptimizationUnitIdentity::from_canonical_bytes(&CanonicalBytes::digest(
        UNIT_IDENTITY_DOMAIN,
        |bytes| encode_unit(bytes, unit),
    ))
}

fn encode_unit(bytes: &mut CanonicalBytes, unit: &PsiOptimizationUnit) {
    bytes.u16(unit.psi.vocabulary_marker.get());
    bytes.bytes(unit.psi.program_fingerprint.as_bytes());
    bytes.u32(unit.work_schedule.marker());
    bytes.id(unit.entry);
    encode_optional(
        bytes,
        unit.scope_provider_closure.as_ref(),
        |bytes, digest| bytes.bytes(digest),
    );
    encode_optional(bytes, unit.lowering_target.as_ref(), |bytes, target| {
        bytes.string(target)
    });
    encode_optional(
        bytes,
        unit.scalar_values_digest.as_ref(),
        |bytes, digest| bytes.bytes(digest),
    );
    bytes.slice(
        unit.structural_types.owned_sequence_bounds(),
        |bytes, (ty, bound)| {
            bytes.id(*ty);
            bytes.u64(*bound);
        },
    );
    bytes.slice(
        unit.structural_types.storage_inputs().package_witnesses,
        |bytes, witness| bytes.id(*witness),
    );
    bytes.slice(
        unit.structural_types.storage_inputs().execution_owners,
        |bytes, home| {
            bytes.id(home.ty());
            bytes.u32(home.bytes());
            bytes.u16(home.alignment());
        },
    );
    bytes.slice(&unit.structural_types, encode_structural_type);
    bytes.slice(unit.structural_types.referents(), |bytes, referent| {
        bytes.id(referent.id);
        bytes.u32(referent.identity.0);
        bytes.u8(u8::from(referent.foreign_descriptor));
        bytes.u8(u8::from(referent.abstract_opaque));
    });
    bytes.slice(
        unit.structural_types.quotient_identity_bytes(),
        |bytes, value| bytes.u8(*value),
    );
    encode_access_view_catalog(bytes, &unit.structural_types);
    // Rows copied verbatim from the Terminal module are already committed
    // by `unit.psi`, the fingerprint of the whole module encoding: the
    // structural domains, services, root service reach and runtime
    // evidence attached from the verified module, and the plan's callable
    // and dynamic-dispatch catalogs (`identities` was never hashed for the
    // same reason). Only the choice of rows enters here: whether the
    // module context is attached, and which boundary declarations the
    // native scope kept.
    encode_optional(bytes, unit.runtime_evidence.as_deref(), |bytes, catalog| {
        bytes.u16(catalog.psi().vocabulary_marker.get());
        bytes.bytes(catalog.psi().program_fingerprint.as_bytes());
    });
    bytes.slice(&unit.boundary_machines, |bytes, boundary| {
        bytes.id(boundary.id)
    });
    bytes.slice(&unit.provider_candidates, encode_provider_candidate);
    bytes.slice(&unit.accepted_obligation_facts, encode_accepted_fact);
    bytes.bytes(&unit.functions.digest);
}

// Zero-allocation 256-bit word-width deterministic sponge for in-process
// optimization-unit content identity. Avoids per-field LE byte packing,
// 8 KiB heap buffering, and cryptographic BLAKE3 compression overhead.
pub(crate) struct FastDigest256 {
    lane0: u64,
    lane1: u64,
    lane2: u64,
    lane3: u64,
    buffer: [u64; 4],
    buffered: usize,
    words: u64,
}

#[inline(always)]
fn avalanche64(mut state: u64) -> u64 {
    state ^= state >> 30;
    state = state.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    state ^= state >> 27;
    state = state.wrapping_mul(0x94d0_49bb_1331_11eb);
    state ^ (state >> 31)
}

impl FastDigest256 {
    const P0: u64 = 0x9e37_79b9_7f4a_7c15;
    const P1: u64 = 0xc2b2_ae3d_27d4_eb4f;
    const P2: u64 = 0x1656_67b1_9e37_79f9;
    const P3: u64 = 0x85eb_ca77_c2b2_ae63;

    #[inline(always)]
    pub(crate) fn new(domain: &[u8]) -> Self {
        let mut digest = Self {
            lane0: 0x243f_6a88_85a3_08d3,
            lane1: 0x1319_8a2e_0370_7344,
            lane2: 0xa409_3822_299f_31d0,
            lane3: 0x082e_fa98_ec4e_6c89,
            buffer: [0; 4],
            buffered: 0,
            words: 0,
        };
        digest.absorb_bytes(domain);
        digest
    }

    #[inline(always)]
    fn mix_four(&mut self, w0: u64, w1: u64, w2: u64, w3: u64) {
        self.lane0 = self
            .lane0
            .wrapping_add(w0.wrapping_mul(Self::P0))
            .rotate_left(27)
            .wrapping_mul(Self::P1);
        self.lane1 = self
            .lane1
            .wrapping_add(w1.wrapping_mul(Self::P1))
            .rotate_left(27)
            .wrapping_mul(Self::P2);
        self.lane2 = self
            .lane2
            .wrapping_add(w2.wrapping_mul(Self::P2))
            .rotate_left(27)
            .wrapping_mul(Self::P3);
        self.lane3 = self
            .lane3
            .wrapping_add(w3.wrapping_mul(Self::P3))
            .rotate_left(27)
            .wrapping_mul(Self::P0);
        self.words = self.words.wrapping_add(4);
    }

    #[inline(always)]
    pub(crate) fn absorb_word(&mut self, word: u64, salt: u64) {
        let mixed = word ^ salt;
        match self.buffered {
            0 => {
                self.buffer[0] = mixed;
                self.buffered = 1;
            }
            1 => {
                self.buffer[1] = mixed;
                self.buffered = 2;
            }
            2 => {
                self.buffer[2] = mixed;
                self.buffered = 3;
            }
            _ => {
                let [w0, w1, w2, _] = self.buffer;
                self.buffered = 0;
                self.mix_four(w0, w1, w2, mixed);
            }
        }
    }

    #[inline]
    pub(crate) fn absorb_bytes(&mut self, bytes: &[u8]) {
        const CHUNK_SALT: u64 = 0x94d0_49bb_1331_11eb;
        let byte_count = bytes.len() as u64;
        self.absorb_word(byte_count, 0x517c_c1b7_2722_0a95);
        let (chunks, remainder) = bytes.as_chunks::<8>();
        if self.buffered == 0 {
            let (quads, leftover) = chunks.as_chunks::<4>();
            for quad in quads {
                self.mix_four(
                    u64::from_le_bytes(quad[0]) ^ CHUNK_SALT,
                    u64::from_le_bytes(quad[1]) ^ CHUNK_SALT,
                    u64::from_le_bytes(quad[2]) ^ CHUNK_SALT,
                    u64::from_le_bytes(quad[3]) ^ CHUNK_SALT,
                );
            }
            for &chunk in leftover {
                self.absorb_word(u64::from_le_bytes(chunk), CHUNK_SALT);
            }
        } else {
            for &chunk in chunks {
                self.absorb_word(u64::from_le_bytes(chunk), CHUNK_SALT);
            }
        }
        if !remainder.is_empty() {
            let mut tail = [0u8; 8];
            tail[..remainder.len()].copy_from_slice(remainder);
            let word = u64::from_le_bytes(tail);
            self.absorb_word(
                word,
                0xbf58_476d_1ce4_e5b9 ^ (remainder.len() as u64).rotate_left(40),
            );
        }
    }

    pub(crate) fn finish(mut self) -> [u8; 32] {
        let total = self.words.wrapping_add(self.buffered as u64);
        let remaining = self.buffered;
        if remaining > 0 {
            self.lane0 = self
                .lane0
                .wrapping_add(self.buffer[0].wrapping_mul(Self::P0))
                .rotate_left(27)
                .wrapping_mul(Self::P1);
        }
        if remaining > 1 {
            self.lane1 = self
                .lane1
                .wrapping_add(self.buffer[1].wrapping_mul(Self::P1))
                .rotate_left(27)
                .wrapping_mul(Self::P2);
        }
        if remaining > 2 {
            self.lane2 = self
                .lane2
                .wrapping_add(self.buffer[2].wrapping_mul(Self::P2))
                .rotate_left(27)
                .wrapping_mul(Self::P3);
        }
        let mut l0 = self.lane0;
        let mut l1 = self.lane1;
        let mut l2 = self.lane2;
        let mut l3 = self.lane3 ^ (remaining as u64).rotate_left(52);
        for round in 0..3u64 {
            let salt = total.wrapping_add(round.wrapping_mul(Self::P0));
            let n0 = avalanche64(l0 ^ l1.rotate_left(13) ^ salt);
            let n1 = avalanche64(l1 ^ l2.rotate_left(29) ^ n0);
            let n2 = avalanche64(l2 ^ l3.rotate_left(43) ^ n1);
            let n3 = avalanche64(l3 ^ n0.rotate_left(17) ^ n2);
            l0 = n0;
            l1 = n1;
            l2 = n2;
            l3 = n3;
        }
        let mut output_bytes = [0u8; 32];
        output_bytes[0..8].copy_from_slice(&l0.to_le_bytes());
        output_bytes[8..16].copy_from_slice(&l1.to_le_bytes());
        output_bytes[16..24].copy_from_slice(&l2.to_le_bytes());
        output_bytes[24..32].copy_from_slice(&l3.to_le_bytes());
        output_bytes
    }
}

pub(super) enum CanonicalBytes {
    Digest(FastDigest256), // Direct word-width 256-bit deterministic hash sink.
    Collect(Vec<u8>), // Materializes raw bytes for nested identity fields, parallel chunks, and unit tests.
}

impl CanonicalBytes {
    fn digest(domain: &[u8], encode: impl FnOnce(&mut Self)) -> [u8; 32] {
        let mut output = Self::Digest(FastDigest256::new(domain));
        encode(&mut output);
        match output {
            Self::Digest(digest) => digest.finish(),
            Self::Collect(_) => unreachable!("digest sink"),
        }
    }

    pub(super) fn collect() -> Self {
        Self::Collect(Vec::new())
    }

    pub(super) fn finish(self) -> Vec<u8> {
        match self {
            Self::Collect(bytes) => bytes,
            _ => unreachable!("collect target precedes byte inspection"),
        }
    }

    #[inline]
    pub(super) fn bytes(&mut self, bytes: &[u8]) {
        match self {
            Self::Digest(encoder) => encoder.absorb_bytes(bytes),
            Self::Collect(buffer) => buffer.extend_from_slice(bytes),
        }
    }

    #[inline]
    pub(super) fn u8(&mut self, value: u8) {
        match self {
            Self::Digest(encoder) => encoder.absorb_word(u64::from(value), 0x1010_2020_3030_4041),
            Self::Collect(buffer) => buffer.push(value),
        }
    }

    #[inline]
    pub(super) fn boolean(&mut self, value: bool) {
        self.u8(u8::from(value));
    }

    #[inline]
    pub(super) fn u16(&mut self, value: u16) {
        match self {
            Self::Digest(encoder) => encoder.absorb_word(u64::from(value), 0x1010_2020_3030_4042),
            Self::Collect(buffer) => buffer.extend_from_slice(&value.to_le_bytes()),
        }
    }

    #[inline]
    pub(super) fn u32(&mut self, value: u32) {
        match self {
            Self::Digest(encoder) => encoder.absorb_word(u64::from(value), 0x1010_2020_3030_4044),
            Self::Collect(buffer) => buffer.extend_from_slice(&value.to_le_bytes()),
        }
    }

    #[inline]
    pub(super) fn u64(&mut self, value: u64) {
        match self {
            Self::Digest(encoder) => encoder.absorb_word(value, 0x1010_2020_3030_4048),
            Self::Collect(buffer) => buffer.extend_from_slice(&value.to_le_bytes()),
        }
    }

    #[inline]
    pub(super) fn u128(&mut self, value: u128) {
        match self {
            Self::Digest(encoder) => {
                encoder.absorb_word(value as u64, 0x1010_2020_3030_4050);
                encoder.absorb_word((value >> 64) as u64, 0x1010_2020_3030_4051);
            }
            Self::Collect(buffer) => buffer.extend_from_slice(&value.to_le_bytes()),
        }
    }

    #[inline(always)]
    pub(super) fn id(&mut self, value: impl NumericId) {
        self.u64(value.get());
    }

    #[inline(always)]
    pub(super) fn len(&mut self, len: usize) {
        self.u64(u64::try_from(len).expect("canonical optimization-unit length fits u64"));
    }

    #[inline(always)]
    pub(super) fn string(&mut self, value: &str) {
        self.len(value.len());
        self.bytes(value.as_bytes());
    }

    #[inline(always)]
    pub(super) fn slice<T>(&mut self, values: &[T], encode: impl Fn(&mut Self, &T)) {
        self.len(values.len());
        for value in values {
            encode(self, value);
        }
    }
}

fn encode_accepted_fact(bytes: &mut CanonicalBytes, fact: &AcceptedObligationFact) {
    bytes.bytes(&fact.identity.bytes());
    bytes.u16(fact.psi.vocabulary_marker.get());
    bytes.bytes(fact.psi.program_fingerprint.as_bytes());
    bytes.bytes(&fact.proof_bundle_fingerprint);
    bytes.id(fact.machine);
    match fact.owner {
        crate::AcceptedObligationOwner::Operation(operation) => {
            bytes.u8(0);
            bytes.id(operation);
        }
        crate::AcceptedObligationOwner::Edge(edge) => {
            bytes.u8(1);
            bytes.id(edge);
        }
        crate::AcceptedObligationOwner::Terminator(block) => {
            bytes.u8(2);
            bytes.id(block);
        }
    }
    bytes.id(fact.obligation);
    bytes.len(fact.proposition.len());
    bytes.bytes(&fact.proposition);
    if let Some(receiving) = &fact.scalar_receiving {
        bytes.u8(1);
        let canonical = super::scalar_receiving_identity_bytes(receiving);
        bytes.len(canonical.len());
        bytes.bytes(&canonical);
    } else {
        bytes.u8(0);
    }
}

pub(crate) fn function_row_digest(function: &abstract_operations::AbstractFunction) -> [u8; 32] {
    CanonicalBytes::digest(b"omega.abstract-function-row.v3\0", |bytes| {
        encode_function(bytes, function);
    })
}

pub(crate) fn combine_function_digests(row_digests: &[[u8; 32]]) -> [u8; 32] {
    let mut encoder =
        wire::digest_encoder::DomainDigestEncoder::new(b"omega.abstract-functions.v2\0");
    encoder.len(row_digests.len());
    for digest in row_digests {
        encoder.raw(digest);
    }
    encoder.finish()
}

#[cfg(test)]
pub(crate) fn function_digest(functions: &[abstract_operations::AbstractFunction]) -> [u8; 32] {
    let row_digests: Vec<[u8; 32]> = functions.iter().map(function_row_digest).collect();
    combine_function_digests(&row_digests)
}

fn encode_parameter(
    bytes: &mut CanonicalBytes,
    parameter: &abstract_operations::AbstractParameter,
) {
    bytes.id(parameter.value);
    encode_scalar_type(bytes, parameter.scalar_type);
}

fn encode_function(bytes: &mut CanonicalBytes, function: &abstract_operations::AbstractFunction) {
    let abstract_operations::AbstractFunction {
        machine,
        attachment,
        entry,
        parameters,
        structural_parameters,
        result,
        entry_claims,
        block_entry_claims,
        published_service_ceiling,
        blocks,
        place_facts,
        inlined_origins,
        secret_values,
    } = function;
    bytes.id(*machine);
    encode_optional(bytes, attachment.as_ref(), |bytes, attachment| {
        bytes.id(*attachment)
    });
    bytes.id(*entry);
    bytes.slice(parameters, encode_parameter);
    bytes.slice(structural_parameters, encode_structural_parameter);
    encode_function_result(bytes, result);
    bytes.slice(entry_claims, encode_entry_claim);
    bytes.slice(block_entry_claims, encode_entry_claim);
    encode_ids(bytes, published_service_ceiling);
    encode_ids(bytes, &secret_values.scalars);
    encode_ids(bytes, &secret_values.packed_types);
    bytes.slice(blocks, |bytes, block| {
        let abstract_operations::AbstractBlock {
            block,
            parameters,
            structural_parameters,
            operations,
        } = block;
        bytes.id(*block);
        bytes.slice(parameters, encode_parameter);
        bytes.slice(structural_parameters, encode_structural_parameter);
        bytes.slice(operations, encode_operation);
    });
    bytes.slice(place_facts, |bytes, fact| {
        bytes.id(fact.place);
        bytes.id(fact.structural_type);
        bytes.u32(fact.byte_size);
        bytes.u16(fact.alignment);
        match fact.reg_class {
            abstract_operations::PlaceRegisterClass::Scalar(scalar) => {
                bytes.u8(1);
                encode_scalar_type(bytes, scalar);
            }
            abstract_operations::PlaceRegisterClass::Vector128 => bytes.u8(2),
            abstract_operations::PlaceRegisterClass::Vector256 => bytes.u8(3),
            abstract_operations::PlaceRegisterClass::Vector512 => bytes.u8(4),
            abstract_operations::PlaceRegisterClass::Aggregate => bytes.u8(5),
        }
        bytes.boolean(fact.escapes_address);
    });
    bytes.slice(inlined_origins.operations(), |bytes, row| {
        bytes.id(row.operation);
        bytes.id(row.origin_machine);
        bytes.id(row.origin_operation);
    });
    bytes.slice(inlined_origins.edges(), |bytes, row| {
        bytes.id(row.edge);
        bytes.id(row.origin_machine);
        bytes.id(row.origin_edge);
    });
    bytes.slice(inlined_origins.blocks(), |bytes, row| {
        bytes.id(row.block);
        bytes.id(row.origin_machine);
        bytes.id(row.origin_block);
    });
    bytes.slice(inlined_origins.values(), |bytes, row| {
        bytes.id(row.value);
        bytes.id(row.origin_machine);
        bytes.id(row.origin_value);
    });
}

fn encode_function_result(bytes: &mut CanonicalBytes, result: &AbstractFunctionResult) {
    match result {
        AbstractFunctionResult::Unit => bytes.u8(1),
        AbstractFunctionResult::Scalar(result) => {
            bytes.u8(2);
            encode_abstract_result(bytes, *result);
        }
        AbstractFunctionResult::Structural(result) => {
            bytes.u8(3);
            encode_structural_result(bytes, result);
        }
    }
}

fn encode_structural_result(bytes: &mut CanonicalBytes, result: &StructuralResultDeclaration) {
    bytes.id(result.place);
    bytes.id(result.structural_type);
    encode_multiplicity(bytes, result.multiplicity);
    encode_ids(bytes, &result.qualifications);
    encode_projected_qualification_roster(bytes, &result.projected_qualifications);
    bytes.slice(&result.reference_sources, |bytes, reference| {
        bytes.slice(&reference.path, encode_structural_path_segment);
        bytes.slice(&reference.sources, |bytes, source| {
            match source {
                terminal_psi::StructuralReferenceOrigin::Parameter(source) => {
                    bytes.u8(1);
                    bytes.id(source.place);
                }
                terminal_psi::StructuralReferenceOrigin::UpgradedParameter(source) => {
                    bytes.u8(3);
                    bytes.id(source.place);
                }
                terminal_psi::StructuralReferenceOrigin::Invocation { carrier_type, .. } => {
                    bytes.u8(2);
                    bytes.id(*carrier_type);
                }
            }
            bytes.u8(match source.extent() {
                semantic_vocabulary::ReferenceOriginExtent::Projected => 1,
                semantic_vocabulary::ReferenceOriginExtent::WithinRegion => 2,
            });
            bytes.slice(source.path(), |bytes, projection| match projection {
                terminal_psi::ReferenceOriginProjection::Exact(segment) => {
                    encode_structural_path_segment(bytes, segment)
                }
                terminal_psi::ReferenceOriginProjection::Element => bytes.u8(9),
            });
            encode_access(bytes, source.access());
        });
    });
}

fn encode_access_view_plans(
    bytes: &mut CanonicalBytes,
    plans: &[terminal_psi::TerminalAccessViewPlan],
) {
    bytes.slice(plans, |bytes, plan| {
        bytes.id(plan.carrier);
        bytes.id(plan.schema);
        for identity in [
            plan.view_identity,
            plan.policy_identity,
            plan.policy_plan_machine_identity,
            plan.schema_identity,
        ] {
            bytes.u32(identity.0);
        }
        bytes.bytes(&plan.placement.content_interpretation().commitment());
        bytes.slice(&plan.fields, |bytes, field| {
            bytes.u32(field.access_slot);
            bytes.u32(field.view_field.0);
            bytes.u32(field.schema_field.0);
            bytes.id(field.accessor);
            bytes.slice(&field.operations, |bytes, operation| {
                bytes.id(operation.boundary);
                bytes.u8(match operation.kind {
                    terminal_psi::TerminalAccessorKind::Read => 0,
                    terminal_psi::TerminalAccessorKind::Take => 1,
                    terminal_psi::TerminalAccessorKind::Write => 2,
                    terminal_psi::TerminalAccessorKind::Swap => 3,
                });
            });
        });
    });
}

fn encode_access_view_catalog(
    bytes: &mut CanonicalBytes,
    catalog: &abstract_operations::StructuralTypeCatalog,
) {
    encode_access_view_plans(bytes, catalog.access_views());
    let lifecycles = catalog.access_lifecycle_identity_bytes();
    bytes.len(lifecycles.len());
    bytes.bytes(lifecycles);
    bytes.slice(catalog.access_view_inputs(), |bytes, input| {
        bytes.id(input.machine);
        bytes.u32(input.position);
        bytes.u32(input.runtime_position);
        for identity in [
            input.carrier_identity,
            input.source_machine_identity,
            input.source_state_identity,
            input.source_parameter_identity,
            input.view_identity,
            input.policy_identity,
            input.policy_plan_machine_identity,
            input.schema_identity,
        ] {
            bytes.u32(identity.0);
        }
        encode_access(bytes, input.access);
        bytes.u8(u8::from(input.binding_is_const));
        bytes.u8(u8::from(input.binding_is_mutable));
        bytes.u64(input.placement_report_fingerprint);
        bytes.bytes(&input.placement_commitment);
    });
}
