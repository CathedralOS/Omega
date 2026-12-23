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
const UNIT_IDENTITY_DOMAIN: &[u8] = b"omega.psi-optimization-unit-content.v64\0";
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

const DIGEST_BUFFER_CAPACITY: usize = 8192;

pub(super) struct BufferedDigestEncoder {
    encoder: wire::digest_encoder::DomainDigestEncoder,
    buffer: Vec<u8>,
}

impl BufferedDigestEncoder {
    fn new(domain: &[u8]) -> Self {
        Self {
            encoder: wire::digest_encoder::DomainDigestEncoder::new(domain),
            buffer: Vec::with_capacity(DIGEST_BUFFER_CAPACITY),
        }
    }

    #[inline]
    fn flush(&mut self) {
        if !self.buffer.is_empty() {
            self.encoder.raw(&self.buffer);
            self.buffer.clear();
        }
    }

    #[inline]
    fn raw(&mut self, bytes: &[u8]) {
        if bytes.len() >= DIGEST_BUFFER_CAPACITY {
            self.flush();
            self.encoder.raw(bytes);
            return;
        }
        if self.buffer.len() + bytes.len() > self.buffer.capacity() {
            self.flush();
        }
        self.buffer.extend_from_slice(bytes);
    }

    fn finish(mut self) -> [u8; 32] {
        self.flush();
        self.encoder.finish()
    }
}

pub(super) enum CanonicalBytes {
    Digest(BufferedDigestEncoder), // Buffers writes into 8 KiB chunks before feeding the domain digest.
    Collect(Vec<u8>), // Materializes raw bytes for nested identity fields, parallel chunks, and unit tests.
}

impl CanonicalBytes {
    fn digest(domain: &[u8], encode: impl FnOnce(&mut Self)) -> [u8; 32] {
        let mut output = Self::Digest(BufferedDigestEncoder::new(domain));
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
            Self::Digest(encoder) => encoder.raw(bytes),
            Self::Collect(buffer) => buffer.extend_from_slice(bytes),
        }
    }

    pub(super) fn u8(&mut self, value: u8) {
        self.bytes(&[value]);
    }

    pub(super) fn boolean(&mut self, value: bool) {
        self.u8(u8::from(value));
    }

    pub(super) fn u16(&mut self, value: u16) {
        self.bytes(&value.to_le_bytes());
    }

    pub(super) fn u32(&mut self, value: u32) {
        self.bytes(&value.to_le_bytes());
    }

    pub(super) fn u64(&mut self, value: u64) {
        self.bytes(&value.to_le_bytes());
    }

    pub(super) fn u128(&mut self, value: u128) {
        self.bytes(&value.to_le_bytes());
    }

    pub(super) fn id(&mut self, value: impl NumericId) {
        self.u64(value.get());
    }

    pub(super) fn len(&mut self, len: usize) {
        self.u64(u64::try_from(len).expect("canonical optimization-unit length fits u64"));
    }

    pub(super) fn string(&mut self, value: &str) {
        self.len(value.len());
        self.bytes(value.as_bytes());
    }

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

pub(crate) fn function_digest(functions: &[abstract_operations::AbstractFunction]) -> [u8; 32] {
    const DOMAIN: &[u8] = b"omega.abstract-functions.v1\0";
    let workers = worker_budget::current_workers();
    if workers <= 1 || functions.len() < 16 {
        return CanonicalBytes::digest(DOMAIN, |bytes| {
            bytes.slice(functions, encode_function);
        });
    }
    use worker_budget::prelude::*;
    // Partition into fine-grained contiguous slices so work stealing balances
    // large functions while preserving exact canonical byte order on merge.
    let chunk_size = functions.len().div_ceil(workers * 8).clamp(1, 64);
    let encoded_chunks: Vec<Vec<u8>> = functions
        .par_chunks(chunk_size)
        .map(|chunk| {
            let estimated_bytes = chunk
                .iter()
                .map(|function| {
                    function
                        .blocks
                        .iter()
                        .map(|block| block.operations.len() * 64 + 64)
                        .sum::<usize>()
                        + 128
                })
                .sum::<usize>();
            let mut bytes = CanonicalBytes::Collect(Vec::with_capacity(estimated_bytes));
            for function in chunk {
                encode_function(&mut bytes, function);
            }
            bytes.finish()
        })
        .collect();
    let mut encoder = wire::digest_encoder::DomainDigestEncoder::new(DOMAIN);
    encoder.len(functions.len());
    for chunk_bytes in &encoded_chunks {
        encoder.raw(chunk_bytes);
    }
    encoder.finish()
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
    bytes.slice(&inlined_origins.operations, |bytes, row| {
        bytes.id(row.operation);
        bytes.id(row.origin_machine);
        bytes.id(row.origin_operation);
    });
    bytes.slice(&inlined_origins.edges, |bytes, row| {
        bytes.id(row.edge);
        bytes.id(row.origin_machine);
        bytes.id(row.origin_edge);
    });
    bytes.slice(&inlined_origins.blocks, |bytes, row| {
        bytes.id(row.block);
        bytes.id(row.origin_machine);
        bytes.id(row.origin_block);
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
