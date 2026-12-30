// Canonical identity byte encoders for the contracts, operands, layouts, and calling plans
// carried unchanged across native forms. Every optional field uses a `0` / `1 + payload` frame
// (`encode_option`) so `None` and `Some(empty)` never produce identical bytes.
// `encode_structural_contract` pointer-caches the serialized `StructuralTypeCatalog` across
// functions in the same plan (`cached_catalog`) via `ptr_eq`, while still binding the catalog's
// canonical Terminal access-view, lifecycle, and placed-formal encodings so a copied or mutated
// catalog cannot borrow another unit's identity.

// Scope boundary: this module only encodes individual contracts, operands, and sub-records;
// enclosing program graphs own domain separation and top-level row ordering. Subordinate modules
// split the encoders by domain (`calling`, `function_abi`, `normalized_foreign`, `structural`,
// and `structural_types`).

pub mod calling;
pub mod function_abi;
pub mod normalized_foreign;
pub mod structural;
pub mod structural_types;

pub use calling::{
    encode_accessor_scalar_demand, encode_boundary_execution_identity, encode_call_plan,
    encode_placement, encode_shape,
};
pub use normalized_foreign::{
    encode_call_binding, encode_locator, encode_machine_function_identity,
    encode_native_callback_argument,
};
pub use structural::{encode_external_execution, encode_provider_execution};
pub use structural_types::{encode_authored_field_storage, encode_structural_place};

use crate::LegalizedStructuralContract;
use crate::{MachineRegister, TargetAccessCallAssociation, TargetAccessCallBinding};
use calling_conventions::ConventionalSumLayout;
use operation_evidence::provenance::PsiProvenance;
use operation_evidence::provenance::WorkSettlement;
use semantic_vocabulary::{IntegerType, IntegerValue};
use structural_types::{
    encode_entry_claim, encode_structural_parameter, encode_structural_type,
    encode_target_structural_parameter,
};
use terminal_psi::{StructuralAccess, TerminalAccessViewInput};

/// Bind the catalog's access views, placement lifecycles and placed formals
/// by their canonical Terminal encodings, the same bytes the sealed module
/// stores them under. The plan is prepared from an accepted module, so these
/// catalogs are canonical; a failure here is a preparation bug.
fn encode_access_view_catalog(
    bytes: &mut Vec<u8>,
    catalog: &structural_storage::structural_type_catalog::StructuralTypeCatalog,
) {
    let views =
        psi_declaration_encoding::access::views::encode_access_view_catalog(catalog.access_views())
            .expect("canonical access-view plans");
    encode_len(bytes, views.len());
    bytes.extend_from_slice(&views);
    let lifecycles = catalog.access_lifecycle_identity_bytes();
    encode_len(bytes, lifecycles.len());
    bytes.extend_from_slice(lifecycles);
    let inputs = psi_declaration_encoding::access::inputs::encode_access_view_input_catalog(
        catalog.access_view_inputs(),
    )
    .expect("canonical placed-formal demands");
    encode_len(bytes, inputs.len());
    bytes.extend_from_slice(&inputs);
}

pub fn encode_runtime_indices(
    bytes: &mut Vec<u8>,
    indices: &[crate::LegalizedRuntimeIndexOperand],
) {
    crate::codec_bytes::push_encoded(bytes, (indices.len() as u32).to_le_bytes());
    for index in indices {
        crate::codec_bytes::push_encoded(bytes, index.operand.value.get().to_le_bytes());
        encode_scalar_type(bytes, index.operand.scalar_type);
        crate::codec_bytes::push_encoded(bytes, index.stride.to_le_bytes());
        encode_option(bytes, index.extent, |bytes, extent| {
            crate::codec_bytes::push_encoded(bytes, extent.to_le_bytes())
        });
        crate::codec_bytes::push_encoded(bytes, index.obligation.get().to_le_bytes());
        bytes.extend_from_slice(&index.accepted_fact.bytes());
    }
}

pub fn encode_work(bytes: &mut Vec<u8>, work: &[WorkSettlement]) {
    encode_len(bytes, work.len());
    for settlement in work {
        match settlement.site {
            PsiProvenance::Operation(operation) => {
                bytes.push(0);
                crate::codec_bytes::push_encoded(bytes, operation.get().to_le_bytes());
            }
            PsiProvenance::Edge(edge) => {
                bytes.push(1);
                crate::codec_bytes::push_encoded(bytes, edge.get().to_le_bytes());
            }
        }
        crate::codec_bytes::push_encoded(bytes, settlement.units.to_le_bytes());
    }
}

// Reserve an 8-byte length prefix up front and backpatch it after streaming the iterator in one pass.
pub fn encode_ids(bytes: &mut Vec<u8>, values: impl IntoIterator<Item = u64>) {
    let iter = values.into_iter();
    let (lower, _) = iter.size_hint();
    bytes.reserve(8 + lower.saturating_mul(8));
    let len_offset = bytes.len();
    bytes.extend_from_slice(&0u64.to_le_bytes());
    let mut count = 0u64;
    for value in iter {
        crate::codec_bytes::push_encoded(bytes, value.to_le_bytes());
        count += 1;
    }
    bytes[len_offset..len_offset + 8].copy_from_slice(&count.to_le_bytes());
}

pub fn encode_len(bytes: &mut Vec<u8>, len: usize) {
    crate::codec_bytes::push_encoded(bytes, (len as u64).to_le_bytes());
}

pub fn encode_option<T>(
    bytes: &mut Vec<u8>,
    value: Option<T>,
    encode: impl FnOnce(&mut Vec<u8>, T),
) {
    match value {
        Some(value) => {
            bytes.push(1);
            encode(bytes, value);
        }
        None => bytes.push(0),
    }
}

pub fn encode_integer(bytes: &mut Vec<u8>, value: IntegerValue) {
    match value {
        IntegerValue::Signed(value) => {
            bytes.push(0);
            crate::codec_bytes::push_encoded(bytes, value.to_le_bytes());
        }
        IntegerValue::Unsigned(value) => {
            bytes.push(1);
            crate::codec_bytes::push_encoded(bytes, value.to_le_bytes());
        }
    }
}

const fn register_wire_bytes(register: MachineRegister) -> [u8; 2] {
    match register {
        MachineRegister::X86Rax => [0, 0],
        MachineRegister::X86Rcx => [1, 0],
        MachineRegister::X86Rdx => [2, 0],
        MachineRegister::X86Rbx => [3, 0],
        MachineRegister::X86Rsp => [4, 0],
        MachineRegister::X86Rbp => [5, 0],
        MachineRegister::X86Rsi => [6, 0],
        MachineRegister::X86Rdi => [7, 0],
        MachineRegister::X86R8 => [8, 0],
        MachineRegister::X86R9 => [9, 0],
        MachineRegister::X86R10 => [10, 0],
        MachineRegister::X86R11 => [11, 0],
        MachineRegister::X86R12 => [12, 0],
        MachineRegister::X86R13 => [13, 0],
        MachineRegister::X86R14 => [14, 0],
        MachineRegister::X86R15 => [15, 0],
        MachineRegister::X86Xmm(index) => [16, index],
        MachineRegister::Aarch64X(index) => [17, index],
        MachineRegister::Aarch64V(index) => [18, index],
        MachineRegister::Alpha(index) => [19, index],
        MachineRegister::RiscvX(index) => [20, index],
        MachineRegister::RiscvF(index) => [21, index],
    }
}

pub fn encode_register(bytes: &mut Vec<u8>, register: MachineRegister) {
    bytes.extend_from_slice(&register_wire_bytes(register));
}

pub fn encode_scalar_type(bytes: &mut Vec<u8>, scalar_type: semantic_vocabulary::ScalarType) {
    match scalar_type {
        semantic_vocabulary::ScalarType::Callable(contract) => {
            bytes.push(3);
            crate::codec_bytes::push_encoded(bytes, contract.get().to_le_bytes());
        }
        semantic_vocabulary::ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE) => {
            bytes.push(0)
        }
        semantic_vocabulary::ScalarType::BooleanBits(width) => {
            bytes.push(4);
            bytes.extend_from_slice(&width.bits().to_le_bytes());
        }
        semantic_vocabulary::ScalarType::Integer(integer) => {
            bytes.push(1);
            encode_integer_type(bytes, integer);
        }
        semantic_vocabulary::ScalarType::IeeeFloat(format) => {
            bytes.push(2);
            bytes.push(match format {
                semantic_vocabulary::IeeeFloatFormat::Binary32 => 0,
                semantic_vocabulary::IeeeFloatFormat::Binary64 => 1,
            });
        }
    }
}

pub fn encode_integer_type(bytes: &mut Vec<u8>, integer: IntegerType) {
    bytes.push(match integer.carrier() {
        semantic_vocabulary::IntegerCarrier::Fixed => 0,
        semantic_vocabulary::IntegerCarrier::Address => 1,
        semantic_vocabulary::IntegerCarrier::Unbounded => 2,
    });
    bytes.push(match integer.sign() {
        semantic_vocabulary::IntegerSign::Signed => 0,
        semantic_vocabulary::IntegerSign::Unsigned => 1,
    });
    // Raw plan fingerprints preserve scoped symbolic metadata; only the
    // published owner's catalog can establish an executable scalar carrier.
    integer.write_width_identity(|part| bytes.extend_from_slice(part));
}

pub fn encode_layout(bytes: &mut Vec<u8>, layout: &ConventionalSumLayout) {
    calling::encode_shape(bytes, layout.shape);
    bytes.push(match layout.discriminant {
        calling_conventions::SumDiscriminantEncoding::Tagged
            if layout.case_tag_values.is_some() =>
        {
            2
        }
        calling_conventions::SumDiscriminantEncoding::Tagged => 0,
        calling_conventions::SumDiscriminantEncoding::ZeroSentinel => 1,
    });
    if let Some(tags) = &layout.case_tag_values {
        encode_len(bytes, tags.len());
        for tag in tags {
            bytes.extend_from_slice(&tag.to_le_bytes());
        }
    }
    crate::codec_bytes::push_encoded(bytes, layout.tag_byte_offset.to_le_bytes());
    calling::encode_shape(bytes, layout.tag_shape);
    encode_len(bytes, layout.common_fields.len());
    for field in &layout.common_fields {
        calling::encode_shape(bytes, field.shape);
        crate::codec_bytes::push_encoded(bytes, field.byte_offset.to_le_bytes());
    }
    crate::codec_bytes::push_encoded(bytes, layout.payload_byte_offset.to_le_bytes());
    encode_len(bytes, layout.cases.len());
    for case in &layout.cases {
        encode_len(bytes, case.fields.len());
        for field in &case.fields {
            calling::encode_shape(bytes, field.shape);
            crate::codec_bytes::push_encoded(bytes, field.byte_offset.to_le_bytes());
        }
    }
}

fn encode_access_input(bytes: &mut Vec<u8>, input: &TerminalAccessViewInput) {
    bytes.extend_from_slice(&input.machine.get().to_le_bytes());
    bytes.extend_from_slice(&input.position.to_le_bytes());
    bytes.extend_from_slice(&input.runtime_position.to_le_bytes());
    for identity in [
        input.carrier_identity,
        input.source_machine_identity,
        input.source_state_identity,
        input.source_parameter_identity,
    ] {
        bytes.extend_from_slice(&identity.0.to_le_bytes());
    }
    bytes.push(match input.access {
        StructuralAccess::Owned => 1,
        StructuralAccess::SharedBorrow => 2,
        StructuralAccess::MutableBorrow => 3,
        StructuralAccess::WriteOnlyBorrow => 4,
    });
    bytes.push(u8::from(input.binding_is_const));
    bytes.push(u8::from(input.binding_is_mutable));
    for identity in [
        input.view_identity,
        input.policy_identity,
        input.policy_plan_machine_identity,
        input.schema_identity,
    ] {
        bytes.extend_from_slice(&identity.0.to_le_bytes());
    }
    bytes.extend_from_slice(&input.placement_report_fingerprint.to_le_bytes());
    bytes.extend_from_slice(&input.placement_commitment);
}

pub fn encode_access_call_bindings(bytes: &mut Vec<u8>, bindings: &[TargetAccessCallBinding]) {
    encode_len(bytes, bindings.len());
    for binding in bindings {
        encode_access_input(bytes, &binding.input);
        bytes.extend_from_slice(&binding.argument_index.to_le_bytes());
        match &binding.association {
            TargetAccessCallAssociation::Captured { schema, carrier } => {
                bytes.push(0);
                bytes.extend_from_slice(&schema.get().to_le_bytes());
                bytes.extend_from_slice(&carrier.get().to_le_bytes());
            }
            TargetAccessCallAssociation::CallerFormal(input) => {
                bytes.push(1);
                encode_access_input(bytes, input);
            }
        }
    }
}

pub fn encode_structural_contract(
    bytes: &mut Vec<u8>,
    function: &LegalizedStructuralContract,
    cached_catalog: &mut Option<(
        structural_storage::structural_type_catalog::StructuralTypeCatalog,
        Vec<u8>,
    )>,
) {
    encode_option(bytes, function.result.as_ref(), |bytes, result| {
        structural::encode_result(bytes, result)
    });
    if let Some((cached, encoded)) = cached_catalog.as_ref()
        && cached.ptr_eq(&function.structural_types)
    {
        bytes.extend_from_slice(encoded);
    } else {
        let start = bytes.len();
        encode_len(bytes, function.structural_types.len());
        for declaration in &function.structural_types {
            encode_structural_type(bytes, declaration);
        }
        encode_len(bytes, function.structural_types.referents().len());
        for referent in function.structural_types.referents() {
            bytes.extend_from_slice(&referent.id.get().to_le_bytes());
            bytes.extend_from_slice(&referent.identity.0.to_le_bytes());
            bytes.push(u8::from(referent.foreign_descriptor));
            bytes.push(u8::from(referent.abstract_opaque));
        }
        encode_access_view_catalog(bytes, &function.structural_types);
        *cached_catalog = Some((function.structural_types.clone(), bytes[start..].to_vec()));
    }
    encode_len(bytes, function.parameters.len());
    for parameter in function.parameters.iter() {
        encode_structural_parameter(bytes, &parameter.semantic);
        encode_target_structural_parameter(bytes, &parameter.target);
    }
    encode_len(bytes, function.structural_places.len());
    for place in function.structural_places.iter() {
        encode_structural_place(bytes, *place);
    }
    encode_len(bytes, function.entry_claims.len());
    for claim in function.entry_claims.iter() {
        encode_entry_claim(bytes, claim);
    }
    encode_len(bytes, function.block_entry_claims.len());
    for claim in function.block_entry_claims.iter() {
        encode_entry_claim(bytes, claim);
    }
    encode_ids(
        bytes,
        function
            .published_service_ceiling
            .iter()
            .map(|service| service.get()),
    );
}

#[cfg(test)]
mod tests;
