// We map each surviving D29 operator-application occurrence to its exact
// machine, object, and final-image byte spans, byte digests, and relocation
// disposition. Checked body calls dispatch either to `fragment_call` (for
// relocation-free fragment publications whose displacements are decoded
// directly) or to `derive_checked_call_span` (for ordinary objects carrying one
// exact text relocation). Exact compiler intrinsics dispatch to
// `fragment_comparison` for fragment-published IEEE float comparisons and to
// `derive_integer_comparison_span` for primitive integer comparisons. Every
// route finishes in `derive_span`, which checks that machine bytes match object
// text identically and that final-image bytes differ from object text only
// inside the declared relocation windows.

// This module only derives physical spans for checked bodies and exact compiler
// intrinsics. `NativeBinding` realizations are refused here because they must
// be proven through their foreign-execution occurrence path, and unsupported
// intrinsic kinds return `Ok(None)` so the caller records an explicit physical
// evidence gap instead of silently skipping custody.

use crate::digest_encoder::content_identity as sha256;
use boundary_applications::BoundaryApplicationRealization;
use native_object::{RelocationKind, RelocationOrigin, RelocationRecord, SectionKind};
use target::{Architecture, NativeTarget};
use target_vocabulary::CallSiteOwner;
use target_vocabulary::foreign_calls::OperatorFact;

pub(super) use super::derivation::evidence::{ranges_overlap, span, text_relocation_overlaps};
use super::{
    NativeByteSpan, OptimizedOperatorOccurrence, PhysicalRelocationDisposition, native_byte_span,
};

pub(super) struct OperatorPhysicalSpan {
    pub machine: NativeByteSpan, // Byte span relative to the owning function's machine code.
    pub object: NativeByteSpan,  // Byte span relative to the object's `.text` section.
    pub object_bytes_digest: [u8; 32], // Content digest of the pre-link object text bytes.
    pub final_image_bytes_digest: [u8; 32], // Content digest of the linked final-image bytes.
    pub relocation: PhysicalRelocationDisposition, // Whether bytes are direct or carry a resolved internal call.
}

pub(super) mod fragment_call;

mod fragment_comparison;

pub(super) fn derive_operator_physical_span(
    occurrence: &OptimizedOperatorOccurrence,
    realization: &BoundaryApplicationRealization,
    target: NativeTarget,
    object: &image_emission::ObjectArtifact,
    image: &[u8],
    fragment_publication: bool,
    operators_sorted: bool,
    operators_order: &[usize],
) -> Result<Option<OperatorPhysicalSpan>, &'static str> {
    let facts = object
        .emission_facts()
        .admission
        .calls()
        .ok_or("missing operator admission")?;
    let operators = facts.operations.operators.as_slice();
    let key = (occurrence.machine(), occurrence.operation());
    let operation = if operators_sorted {
        let position = operators_order_partition_empty(operators, key);
        match (operators.get(position), operators.get(position + 1)) {
            (Some(&(machine, operation_id, _, fact)), next)
                if (machine, operation_id) == key
                    && next.is_none_or(|row| (row.0, row.1) != key) =>
            {
                fact
            }
            _ => return Err("D29 occurrence has no unique admitted operator"),
        }
    } else if !operators_order.is_empty() {
        let position = operators_order
            .partition_point(|&index| (operators[index].0, operators[index].1) < key);
        match (
            operators_order.get(position),
            operators_order.get(position + 1),
        ) {
            (Some(&index), next)
                if (operators[index].0, operators[index].1) == key
                    && next.is_none_or(|&next_idx| {
                        (operators[next_idx].0, operators[next_idx].1) != key
                    }) =>
            {
                operators[index].3
            }
            _ => return Err("D29 occurrence has no unique admitted operator"),
        }
    } else {
        let mut matches = operators
            .iter()
            .filter(|row| row.0 == key.0 && row.1 == key.1);
        let (Some(&(_, _, _, operation)), None) = (matches.next(), matches.next()) else {
            return Err("D29 occurrence has no unique admitted operator");
        };
        operation
    };
    match realization {
        BoundaryApplicationRealization::NativeBinding { .. } => {
            Err("native boundary operator needs its exact foreign execution occurrence")
        }
        BoundaryApplicationRealization::NongenericCheckedBody { .. }
        | BoundaryApplicationRealization::SpecializedCheckedBody { .. } => {
            if fragment_publication {
                fragment_call::derive(occurrence, operation, target, object, image)
            } else {
                derive_checked_call_span(occurrence, operation, target, object, image)
            }
        }
        BoundaryApplicationRealization::ExactCompilerIntrinsic { execution } => {
            if fragment_publication && operation == OperatorFact::FloatComparison {
                return fragment_comparison::derive(occurrence, object, image);
            }
            if operation == OperatorFact::IntegerComparison {
                return derive_integer_comparison_span(occurrence, execution, object, image);
            }
            Ok(None)
        }
    }
}

fn derive_checked_call_span(
    occurrence: &OptimizedOperatorOccurrence,
    operation: OperatorFact,
    target: NativeTarget,
    object: &image_emission::ObjectArtifact,
    image: &[u8],
) -> Result<Option<OperatorPhysicalSpan>, &'static str> {
    let OperatorFact::Direct(expected_callee) = operation else {
        return Ok(None);
    };
    let function = object
        .function_on_machine(occurrence.machine())
        .ok_or("D29 checked call names an absent object function")?;
    let mut calls = function.internal_unit_calls.iter().filter_map(|call| {
        (call.owner == CallSiteOwner::Operation(occurrence.operation())
            && call.operation_ordinal == occurrence.operation_ordinal())
        .then_some((call.target, call.code_offset, call.byte_count))
    });
    let Some((callee, code_offset, byte_count)) = calls.next() else {
        return Ok(None);
    };
    if calls.next().is_some() {
        return Err("D29 checked call rejoins multiple emitted call records");
    }
    let object_offset = function
        .text_offset
        .checked_add(code_offset)
        .ok_or("D29 checked call object span overflow")?;
    let object_end = object_offset
        .checked_add(byte_count)
        .ok_or("D29 checked call object end overflow")?;
    let target_function = object
        .function_on_machine(expected_callee)
        .ok_or("D29 checked call names an absent object callee")?;
    let mut overlapping = object
        .relocations()
        .records()
        .map(|(_, relocation)| relocation)
        .filter(|relocation| {
            relocation.section == SectionKind::Text
                && relocation
                    .offset
                    .checked_add(relocation.byte_width)
                    .is_none_or(|relocation_end| {
                        ranges_overlap(object_offset, object_end, relocation.offset, relocation_end)
                    })
        });
    let Some(relocation) = overlapping.next() else {
        return Err("D29 checked call does not contain one exact internal relocation");
    };
    if overlapping.next().is_some() {
        return Err("D29 checked call does not contain one exact internal relocation");
    }
    validate_checked_call_relocation(
        expected_callee,
        callee,
        byte_count,
        target.architecture,
        function.symbol,
        target_function.symbol,
        occurrence.operation(),
        object_offset,
        object_end,
        relocation,
    )?;
    derive_span(
        function,
        code_offset,
        byte_count,
        object,
        image,
        PhysicalRelocationDisposition::ResolvedInternalCall,
        &[(relocation.offset, relocation.byte_width)],
    )
    .map(Some)
}

fn validate_checked_call_relocation(
    expected_callee: semantic_vocabulary::MachineId,
    emitted_callee: semantic_vocabulary::MachineId,
    byte_count: usize,
    architecture: Architecture,
    caller_symbol: native_object::ObjectSymbolHandle,
    callee_symbol: native_object::ObjectSymbolHandle,
    operation: semantic_vocabulary::OperationId,
    object_offset: usize,
    object_end: usize,
    relocation: &RelocationRecord,
) -> Result<(), &'static str> {
    let expected_kind = match architecture {
        Architecture::Aarch64 => RelocationKind::Aarch64Branch26,
        Architecture::X86_64 => RelocationKind::X86_64Relative32,
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err("target does not support native fragment relocations");
        }
    };
    if emitted_callee != expected_callee
        || byte_count == 0
        || relocation.origin
            != (RelocationOrigin::SemanticOperation {
                function_symbol_handle: caller_symbol,
                operation_identity: operation.get(),
            })
        || relocation.section != SectionKind::Text
        || relocation.symbol_handle != callee_symbol
        || relocation.addend != 0
        || relocation.kind != expected_kind
        || relocation.byte_width != 4
        || relocation.offset < object_offset
        || relocation
            .offset
            .checked_add(relocation.byte_width)
            .is_none_or(|relocation_end| relocation_end > object_end)
    {
        return Err(
            "D29 checked call relocation changed callee, owner, target, addend, kind, or span",
        );
    }
    Ok(())
}

fn derive_integer_comparison_span(
    occurrence: &OptimizedOperatorOccurrence,
    execution: &native_intrinsics::CompilerIntrinsicExecutionIdentity,
    object: &image_emission::ObjectArtifact,
    image: &[u8],
) -> Result<Option<OperatorPhysicalSpan>, &'static str> {
    if !matches!(
        execution,
        native_intrinsics::CompilerIntrinsicExecutionIdentity::PrimitiveIntegerComparison { .. }
    ) {
        return Err("D29 integer comparison rejoined a mismatched intrinsic realization");
    }
    let function = object
        .function_on_machine(occurrence.machine())
        .ok_or("D29 integer comparison names an absent object function")?;
    let mut attributed = object
        .semantic_code_attribution_for_ordinal(function.machine, occurrence.operation_ordinal())
        .iter()
        .filter(|row| {
            row.attribution.site
                == machine_code::SemanticCodeSite::Operation(occurrence.operation())
                && function
                    .text_offset
                    .checked_add(row.attribution.code_offset)
                    == Some(row.text_offset)
        });
    let Some(row) = attributed.next() else {
        return Ok(None);
    };
    if attributed.next().is_some() || row.attribution.byte_count == 0 {
        return Err("D29 integer comparison rejoins ambiguous or empty attribution");
    }
    let object_offset = row.text_offset;
    let object_end = object_offset
        .checked_add(row.attribution.byte_count)
        .ok_or("D29 integer comparison object end overflow")?;
    if text_relocation_overlaps(object, (object_offset, object_end)) {
        return Err("D29 integer comparison overlaps a relocation");
    }
    derive_span(
        function,
        row.attribution.code_offset,
        row.attribution.byte_count,
        object,
        image,
        PhysicalRelocationDisposition::DirectInstructionBytes,
        &[],
    )
    .map(Some)
}

fn derive_span(
    function: &image_emission::ObjectFunction,
    code_offset: usize,
    byte_count: usize,
    object: &image_emission::ObjectArtifact,
    image: &[u8],
    disposition: PhysicalRelocationDisposition,
    relocations: &[(usize, usize)],
) -> Result<OperatorPhysicalSpan, &'static str> {
    let object_offset = function
        .text_offset
        .checked_add(code_offset)
        .ok_or("D29 physical child object span overflow")?;
    let machine = native_byte_span(code_offset, byte_count);
    let object_span = native_byte_span(object_offset, byte_count);
    let machine_bytes = span(function.bytes(object), machine)?;
    let object_bytes = span(object.text_bytes(), object_span)?;
    let final_image_bytes = span(image, object_span)?;
    if machine_bytes != object_bytes {
        return Err("D29 physical child changed before object custody");
    }
    for &(relocation_offset, relocation_width) in relocations {
        let relative_start = relocation_offset
            .checked_sub(object_offset)
            .ok_or("D29 relocation precedes its physical child")?;
        let relative_end = relative_start
            .checked_add(relocation_width)
            .ok_or("D29 relocation span overflow")?;
        if relative_end > byte_count {
            return Err("D29 relocation leaves its physical child");
        }
    }
    if relocations.is_empty() {
        if object_bytes != final_image_bytes {
            return Err("D29 direct physical child changed before final image custody");
        }
    } else if object_bytes.iter().zip(final_image_bytes).enumerate().any(
        |(index, (before, after))| {
            before != after
                && !relocations.iter().any(|&(offset, width)| {
                    let start = offset - object_offset;
                    index >= start && index < start + width
                })
        },
    ) {
        return Err("D29 physical child bytes changed outside its relocation windows");
    }
    Ok(OperatorPhysicalSpan {
        machine,
        object: object_span,
        object_bytes_digest: sha256(object_bytes),
        final_image_bytes_digest: sha256(final_image_bytes),
        relocation: disposition,
    })
}

#[cfg(test)]
mod tests;

fn operators_order_partition_empty<M: Ord, O: Ord, A, F>(
    operators: &[(M, O, A, F)],
    key: (M, O),
) -> usize {
    operators.partition_point(|row| row.0 < key.0 || (row.0 == key.0 && row.1 < key.1))
}
