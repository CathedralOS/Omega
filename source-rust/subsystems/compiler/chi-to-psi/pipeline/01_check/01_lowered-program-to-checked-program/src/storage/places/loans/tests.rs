// Positive and negative twin tests for loan checking, runtime-indexed
// descriptor authorization, joined immutable-image reborrows, caller-storage
// retention, representation views, and malformed-IR `ForeignIdentity` refusals.

use super::*;
use crate::RouteVerdict;
use terminal_check_tables::{Checked, RefusalReason};
use terminal_psi::{OperationKind, StructuralPathSegment};

fn elaborate_entry(source: &str) -> Checked<terminal_check_tables::program::Elaboration> {
    Ok(crate::test_pipeline::lower_entry_with_core(source))
}

fn judge_entry(source: &str) -> Checked<RouteVerdict> {
    crate::judge(elaborate_entry(source))
}

#[test]
fn runtime_indexed_view_array_lends_element_and_excludes_direct_backing() {
    let positive = r#"
data Slot<'s> {
    view: @'s mutable [u64];
}
machine set_value(cell: @mutable u64, value: u64) {
    $cell = value;
}
machine entry(slot: u64, elem: u64) -> u64
requires slot < 2u64
{
    mutable left: [u64; 2] = [1u64, 2u64];
    mutable right: [u64; 2] = [3u64, 4u64];
    let slots: [Slot; 2] = [
        Slot { view: @mutable left[0..2] },
        Slot { view: @mutable right[0..2] }
    ];
    let outcome: u64 = match elem < slots[slot].view.length {
        true -> {
            set_value(@mutable slots[slot].view[elem], 7u64);
            slots[slot].view[elem]
        },
        false -> 0u64
    };
    outcome
}
"#;
    let verdict = judge_entry(positive);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "lending an element of a view stored in a runtime-indexed array must be accepted: {verdict:?}"
    );

    // Negative twin: mutating `left[0]` directly while `slots` retains its mutable
    // view and is subsequently used must conflict.
    let negative = r#"
data Slot<'s> {
    view: @'s mutable [u64];
}
machine set_value(cell: @mutable u64, value: u64) {
    $cell = value;
}
machine entry(slot: u64, elem: u64) -> u64
requires slot < 2u64
{
    mutable left: [u64; 2] = [1u64, 2u64];
    mutable right: [u64; 2] = [3u64, 4u64];
    let slots: [Slot; 2] = [
        Slot { view: @mutable left[0..2] },
        Slot { view: @mutable right[0..2] }
    ];
    left[0] = 5u64;
    let outcome: u64 = match elem < slots[slot].view.length {
        true -> {
            set_value(@mutable slots[slot].view[elem], 7u64);
            slots[slot].view[elem]
        },
        false -> 0u64
    };
    outcome
}
"#;
    let verdict = judge_entry(negative);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "mutating array storage while a runtime-indexed view array borrows it must conflict: {verdict:?}"
    );
}

#[test]
fn joined_provider_view_retains_its_storage_parent() {
    let source = r#"
public data Row {
    bytes: [u8; 2];
    length: u64;
}

public boundary trait Pages {
    machine bytes<'row>(row: @'row Row) -> @'row[u8] reaches none;
}

machine view<'row>(row: @'row Row) -> @'row[u8]
    reaches Pages
{
    transition {
        row.length == 0 -> "",
        row.length <= 2 -> @row.bytes[0..row.length],
        _ -> Pages::bytes(row)
    }
}

machine measure(bytes: @[u8]) -> u64 {
    bytes.length
}

public machine entry(row: @mutable Row) -> u64
    reaches Pages
{
    let chosen: @[u8] = view(row);
    measure(chosen)
}
"#;
    let verdict = judge_entry(source);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "the provider and inline alternatives each have their own permission: {verdict:?}"
    );

    let conflicting = source.replace(
        "    measure(chosen)",
        "    row.bytes[0] = 7u8;\n    measure(chosen)",
    );
    let verdict = judge_entry(&conflicting);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "the provider alternative must not release the inline borrow: {verdict:?}"
    );
}

#[test]
fn joined_byte_view_keeps_the_index_captured_at_a_call_terminator() {
    let source = r#"
data Row { bytes: [u8; 2]; length: u64; }
machine prefix(row: @Row, flag: bool8) -> @[u8] {
    transition flag && row.length <= 2 {
        true -> (@row.bytes[0..row.length]),
        false -> "inner"
    }
}
machine measure(bytes: @[u8]) -> u64 {
    bytes.length
}
machine entry(rows: @mutable [Row], index: u64, flag: bool8) -> u64 {
    let selected: @[u8] = match index < rows.length {
        true -> prefix(@rows[index], flag),
        false -> "outer"
    };
    measure(selected)
}
"#;
    let shared = source.replace("@mutable [Row]", "@[Row]");
    for readable in [source, shared.as_str()] {
        let verdict = judge_entry(readable);
        assert!(
            matches!(verdict, Ok(RouteVerdict::Accepted(_))),
            "both levels of selection preserve the original row and image bytes: {verdict:?}"
        );
    }

    let conflicting = source.replace(
        "    measure(selected)",
        "    match index < rows.length { true -> { rows[index].bytes[0] = 9u8; }, false -> {} };\n    measure(selected)",
    );
    let verdict = judge_entry(&conflicting);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "the selected row must still exclude writes until the last use: {verdict:?}"
    );
}

#[test]
fn returning_a_second_indexed_reference_preserves_its_element_selection() {
    let source = r#"
data Row { value: u64; }
data Group { rows: [Row; 8]; }
data Table { groups: [Group; 8]; }

machine get(group: @Group, index: u64) -> @Row
    requires index < 8
{
    (@group.rows[index])
}
machine read(row: @Row) -> u64 {
    row.value
}
machine entry(table: @Table, outer: u64, inner: u64) -> u64
    requires outer < 8 && inner < 8
{
    let row: @Row = get(@table.groups[outer], inner);
    read(row)
}
"#;
    let verdict = judge_entry(source);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "following an element returned by an indexed caller: {verdict:?}"
    );
}

#[test]
fn reborrowing_nested_field_windows_preserves_the_caller_index() {
    let source = r#"
data Row { bytes: [u8; 8]; length: u64; }
machine trim(row: @Row) -> @[u8] {
    let outcome: @[u8] = match row.length <= 8 {
        true -> {
            let path: @[u8] = @row.bytes[0..row.length];
            let offset: u64 = count(path);
            match offset > 0 {
                true -> (@path[0..offset - 1]),
                false -> ""
            }
        },
        false -> ""
    };
    outcome
}
machine count(path: @[u8]) -> u64
    ensures result <= path.length
{
    transition path.length > 0 {
        true -> (path.length - 1),
        false -> 0
    }
}
machine part(row: @Row) -> @[u8] {
    let path: @[u8] = trim(row);
    let end: u64 = count(path);
    @path[0..end]
}
machine consume(column: u64, bytes: @[u8]) -> u64 {
    bytes.length
}
machine entry(rows: @[Row], index: u64) -> u64 {
    let selected: @[u8] = match index < rows.length {
        true -> part(@rows[index]),
        false -> ""
    };
    consume(count("test"), selected)
}
"#;
    let verdict = judge_entry(source);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "slicing the returned window must keep the caller's row: {verdict:?}"
    );

    let conflicting = source.replace("rows: @[Row]", "rows: @mutable [Row]").replace(
        "    consume(count(\"test\"), selected)",
        "    match index < rows.length { true -> { rows[index].bytes[0] = 9u8; }, false -> {} };\n    consume(count(\"test\"), selected)",
    );
    let verdict = judge_entry(&conflicting);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "slicing the result must keep the row borrowed: {verdict:?}"
    );
}

#[test]
fn joined_byte_literal_views_can_be_reborrowed() {
    let positive = r#"
machine first_byte(bytes: @[u8]) -> u8
requires bytes.length >= 2u64
{
    bytes[0]
}
machine entry(flag: bool8) -> u8 {
    let view: @[u8] = match flag {
        true -> "alpha",
        false -> "beta"
    };
    first_byte(view[0..2])
}
"#;
    let verdict = judge_entry(positive);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "reborrowing a joined byte-literal view must be accepted: {verdict:?}"
    );
}

#[test]
fn representation_view_validity_failures_reject_as_violations_not_unsupported() {
    // Positive twin: total-to-total shared view recast.
    let positive = r#"
data Raw { value: u32; }
data Signed { value: i32; }
machine observe(storage: @Raw) -> i32 {
    let view: @Signed = storage as @Signed;
    view.value
}
machine entry() -> i32 {
    let raw: Raw = Raw { value: 7u32 };
    observe(@raw)
}
"#;
    let verdict = judge_entry(positive);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "total-to-total shared view recast must be accepted: {verdict:?}"
    );

    // Negative twin 1: shared recast to a record with a `requires` invariant.
    let non_total_target = r#"
data Raw { value: u32; }
data NonNeg
requires self.value >= 0,
{ value: i32; }
machine observe(storage: @Raw) -> i32 {
    let view: @NonNeg = storage as @NonNeg;
    view.value
}
machine entry() -> i32 {
    let raw: Raw = Raw { value: 0u32 };
    observe(@raw)
}
"#;
    let verdict = judge_entry(non_total_target);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { violations, .. })
                if violations.iter().any(|violation| violation.statement.contains(
                    "reference view requires target validity not established by its source bits"
                ))
        ),
        "shared recast to non-total target must reject as a Violation, not Unsupported: {verdict:?}"
    );

    // Negative twin 2: writable recast from a non-total source (`bool`).
    let non_total_source = r#"
machine corrupt_flag(flag: @mutable bool8) {
    let raw: @mutable u8 = flag as @mutable u8;
    $raw = 2u8;
}
machine entry() {
    mutable flag: bool8 = true;
    corrupt_flag(@mutable flag);
}
"#;
    let verdict = judge_entry(non_total_source);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { violations, .. })
                if violations.iter().any(|violation| violation.statement.contains(
                    "writable reference view cannot preserve the source's validity"
                ))
        ),
        "writable recast from non-total source must reject as a Violation, not Unsupported: {verdict:?}"
    );
}

#[test]
fn malformed_non_zero_whole_reference_view_offset_is_foreign_identity() {
    let source = r#"
data Raw { value: u32; }
data Signed { value: i32; }
machine entry(storage: @Raw) -> i32 {
    let offset: u64 = 1u64;
    let view: @Signed = storage as @Signed;
    transition offset == 1u64 { true -> view.value, false -> 0i32 }
}
"#;
    let mut elaboration = elaborate_entry(source).expect("elaborate valid recast");
    let machine = elaboration
        .module
        .machines
        .iter_mut()
        .find(|candidate_machine| {
            candidate_machine.blocks.iter().any(|candidate_block| {
                candidate_block.operations.iter().any(|operation| {
                    matches!(
                        operation.kind,
                        OperationKind::EstablishReference {
                            storage: Some(_),
                            ..
                        }
                    )
                })
            })
        })
        .expect("machine with EstablishReference storage view");
    let non_zero = machine
        .blocks
        .iter()
        .flat_map(|candidate_block| &candidate_block.operations)
        .find_map(|operation| match operation.kind {
            OperationKind::IntegerConstant {
                value: semantic_vocabulary::IntegerValue::Unsigned(1),
            } => operation
                .result
                .as_scalar()
                .map(|scalar_result| scalar_result.id),
            OperationKind::CpuSupports { .. }
            | OperationKind::ActivateTaskRegister { .. }
            | OperationKind::PackedIntegerUnary { .. }
            | OperationKind::PackedIntegerBinary { .. }
            | OperationKind::PackedIntegerTernary { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReloadSegmentDescriptors { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::EstablishNativeCodeLayout { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::BorrowAt { .. }
            | OperationKind::UpgradeMutability { .. }
            | OperationKind::StorageAddress { .. }
            | OperationKind::StorageAlignment { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::GlobalDescriptorTable { .. }
            | OperationKind::FxState { .. }
            | OperationKind::EstablishAccessReference { .. }
            | OperationKind::EstablishReference { .. }
            | OperationKind::ReleaseReference { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishActivationClaim { .. }
            | OperationKind::ReleaseActivationClaim { .. }
            | OperationKind::SplitActivationClaim { .. }
            | OperationKind::MergeActivationClaim { .. }
            | OperationKind::EstablishStructuralArray { .. }
            | OperationKind::EstablishZeroedStructural { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::EstablishPrimitiveLocal { .. }
            | OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::StructuralByteSequenceFieldLength { .. }
            | OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | OperationKind::WriteOnlyPrimitiveStore { .. }
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::StructuralByteSequenceFieldStore { .. }
            | OperationKind::StructuralByteViewFieldStore { .. }
            | OperationKind::StructuralByteSequenceFieldRead { .. }
            | OperationKind::StructuralScalarFieldStore { .. }
            | OperationKind::MoveStructuralField { .. }
            | OperationKind::StoreStructuralField { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::EstablishStructuralCase { .. }
            | OperationKind::StructuralCaseMembership { .. }
            | OperationKind::MoveStructuralValue { .. }
            | OperationKind::DecomposeStructuralValue { .. }
            | OperationKind::TransformContent { .. }
            | OperationKind::StructuralLeafCopy { .. }
            | OperationKind::StructuralCaseLeafCopy { .. }
            | OperationKind::EstablishByteSequenceConcatenation { .. }
            | OperationKind::EstablishByteSequenceLiteral { .. }
            | OperationKind::ByteSequenceLength { .. }
            | OperationKind::ByteSequenceRead { .. }
            | OperationKind::ByteSequenceWrite { .. }
            | OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. }
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ElementViewRead { .. }
            | OperationKind::ElementViewSubslice { .. }
            | OperationKind::ElementViewFixedArray { .. }
            | OperationKind::ElementViewWrite { .. }
            | OperationKind::EstablishTrivialAffineLocal { .. }
            | OperationKind::EstablishRecord { .. }
            | OperationKind::SelectMachine { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::BoundaryCall { .. }
            | OperationKind::PortWrite { .. }
            | OperationKind::RegisterAccess { .. }
            | OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::ScalarStructuralField { .. }
            | OperationKind::BooleanNot { .. }
            | OperationKind::BooleanEqual { .. }
            | OperationKind::IntegerEqual { .. }
            | OperationKind::IntegerLessThan { .. }
            | OperationKind::IntegerLessOrEqual { .. }
            | OperationKind::IntegerBitwiseNot { .. }
            | OperationKind::IntegerBitOp { .. }
            | OperationKind::IntegerWiden { .. }
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::IntegerBitwiseAnd { .. }
            | OperationKind::IntegerBitwiseOr { .. }
            | OperationKind::IntegerBitwiseXor { .. }
            | OperationKind::WrappingIntegerShiftLeft { .. }
            | OperationKind::WrappingIntegerShiftRight { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | OperationKind::ExactIntegerAdd { .. }
            | OperationKind::ExactIntegerSubtract { .. }
            | OperationKind::ExactIntegerMultiply { .. }
            | OperationKind::ExactIntegerDivide { .. }
            | OperationKind::ExactIntegerRemainder { .. }
            | OperationKind::WrappingIntegerDivide { .. }
            | OperationKind::WrappingIntegerRemainder { .. }
            | OperationKind::SaturatingIntegerDivide { .. }
            | OperationKind::SaturatingIntegerRemainder { .. }
            | OperationKind::WrappingIntegerAdd { .. }
            | OperationKind::SaturatingIntegerAdd { .. }
            | OperationKind::WrappingIntegerSubtract { .. }
            | OperationKind::SaturatingIntegerSubtract { .. }
            | OperationKind::WrappingIntegerMultiply { .. }
            | OperationKind::SaturatingIntegerMultiply { .. }
            | OperationKind::TrappingInteger { .. }
            | OperationKind::AtomicAccess { .. }
            | OperationKind::AtomicFence { .. }
            | OperationKind::ScalarSelect { .. }
            | OperationKind::ScalarClassify { .. }
            | OperationKind::ScalarDeclassify { .. }
            | OperationKind::ReclassifyStorage { .. } => None,
        })
        .expect("u64 constant 1");
    for block in &mut machine.blocks {
        for operation in &mut block.operations {
            if let OperationKind::EstablishReference {
                storage: Some(view),
                ..
            } = &mut operation.kind
            {
                view.byte_offset = non_zero;
            }
        }
    }
    let verdict = crate::judge(Ok(elaboration));
    assert!(
        matches!(
            &verdict,
            Err(refused) if refused.reason == RefusalReason::ForeignIdentity
        ),
        "tampered non-zero whole-region view offset must fail as ForeignIdentity, not Unsupported: {verdict:?}"
    );
}

#[test]
fn malformed_release_reference_crossing_referent_is_foreign_identity() {
    let source = r#"
machine entry() -> i64 {
    mutable value: i64 = 42;
    let borrow: @i64 = @value;
    let observed: i64 = $borrow;
    value = 7;
    observed + value
}
"#;
    let elaboration = elaborate_entry(source).expect("elaborate valid borrow release");
    let module = &elaboration.module;
    let lowered = module.machines.first().expect("entry machine");
    let tables = elaboration
        .tables
        .machines
        .get(lowered.id)
        .expect("entry tables");
    let graph = crate::graph::Graph::new(lowered.id, lowered, tables).expect("entry graph");
    let types = tables.values.map(|_, row| row.scalar_type);
    let descriptors = reference_graph(module, lowered.id).expect("entry descriptors");
    let mut references = super::super::DescriptorAnalysis::with_borrowed_storage_slots(
        &module.types.structural_types,
        &descriptors,
    );
    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    let storage = Storage::new(
        lowered.id,
        lowered,
        module,
        &[],
        &graph,
        tables,
        &types,
        &type_index,
        &mut references,
    )
    .expect("entry storage");
    let (release_op, release_source) = lowered
        .blocks
        .iter()
        .flat_map(|candidate_block| &candidate_block.operations)
        .find_map(|operation| match &operation.kind {
            OperationKind::ReleaseReference { source, .. } => Some((operation.id, *source)),
            OperationKind::CpuSupports { .. }
            | OperationKind::ActivateTaskRegister { .. }
            | OperationKind::PackedIntegerUnary { .. }
            | OperationKind::PackedIntegerBinary { .. }
            | OperationKind::PackedIntegerTernary { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReloadSegmentDescriptors { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::EstablishNativeCodeLayout { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::BorrowAt { .. }
            | OperationKind::UpgradeMutability { .. }
            | OperationKind::StorageAddress { .. }
            | OperationKind::StorageAlignment { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::GlobalDescriptorTable { .. }
            | OperationKind::FxState { .. }
            | OperationKind::EstablishAccessReference { .. }
            | OperationKind::EstablishReference { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishActivationClaim { .. }
            | OperationKind::ReleaseActivationClaim { .. }
            | OperationKind::SplitActivationClaim { .. }
            | OperationKind::MergeActivationClaim { .. }
            | OperationKind::EstablishStructuralArray { .. }
            | OperationKind::EstablishZeroedStructural { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::EstablishPrimitiveLocal { .. }
            | OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::StructuralByteSequenceFieldLength { .. }
            | OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | OperationKind::WriteOnlyPrimitiveStore { .. }
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::StructuralByteSequenceFieldStore { .. }
            | OperationKind::StructuralByteViewFieldStore { .. }
            | OperationKind::StructuralByteSequenceFieldRead { .. }
            | OperationKind::StructuralScalarFieldStore { .. }
            | OperationKind::MoveStructuralField { .. }
            | OperationKind::StoreStructuralField { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::EstablishStructuralCase { .. }
            | OperationKind::StructuralCaseMembership { .. }
            | OperationKind::MoveStructuralValue { .. }
            | OperationKind::DecomposeStructuralValue { .. }
            | OperationKind::TransformContent { .. }
            | OperationKind::StructuralLeafCopy { .. }
            | OperationKind::StructuralCaseLeafCopy { .. }
            | OperationKind::EstablishByteSequenceConcatenation { .. }
            | OperationKind::EstablishByteSequenceLiteral { .. }
            | OperationKind::ByteSequenceLength { .. }
            | OperationKind::ByteSequenceRead { .. }
            | OperationKind::ByteSequenceWrite { .. }
            | OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. }
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ElementViewRead { .. }
            | OperationKind::ElementViewSubslice { .. }
            | OperationKind::ElementViewFixedArray { .. }
            | OperationKind::ElementViewWrite { .. }
            | OperationKind::EstablishTrivialAffineLocal { .. }
            | OperationKind::EstablishRecord { .. }
            | OperationKind::SelectMachine { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::BoundaryCall { .. }
            | OperationKind::PortWrite { .. }
            | OperationKind::RegisterAccess { .. }
            | OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::ScalarStructuralField { .. }
            | OperationKind::BooleanNot { .. }
            | OperationKind::BooleanEqual { .. }
            | OperationKind::IntegerEqual { .. }
            | OperationKind::IntegerLessThan { .. }
            | OperationKind::IntegerLessOrEqual { .. }
            | OperationKind::IntegerBitwiseNot { .. }
            | OperationKind::IntegerBitOp { .. }
            | OperationKind::IntegerWiden { .. }
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::IntegerBitwiseAnd { .. }
            | OperationKind::IntegerBitwiseOr { .. }
            | OperationKind::IntegerBitwiseXor { .. }
            | OperationKind::WrappingIntegerShiftLeft { .. }
            | OperationKind::WrappingIntegerShiftRight { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | OperationKind::ExactIntegerAdd { .. }
            | OperationKind::ExactIntegerSubtract { .. }
            | OperationKind::ExactIntegerMultiply { .. }
            | OperationKind::ExactIntegerDivide { .. }
            | OperationKind::ExactIntegerRemainder { .. }
            | OperationKind::WrappingIntegerDivide { .. }
            | OperationKind::WrappingIntegerRemainder { .. }
            | OperationKind::SaturatingIntegerDivide { .. }
            | OperationKind::SaturatingIntegerRemainder { .. }
            | OperationKind::WrappingIntegerAdd { .. }
            | OperationKind::SaturatingIntegerAdd { .. }
            | OperationKind::WrappingIntegerSubtract { .. }
            | OperationKind::SaturatingIntegerSubtract { .. }
            | OperationKind::WrappingIntegerMultiply { .. }
            | OperationKind::SaturatingIntegerMultiply { .. }
            | OperationKind::TrappingInteger { .. }
            | OperationKind::AtomicAccess { .. }
            | OperationKind::AtomicFence { .. }
            | OperationKind::ScalarSelect { .. }
            | OperationKind::ScalarClassify { .. }
            | OperationKind::ScalarDeclassify { .. }
            | OperationKind::ReclassifyStorage { .. } => None,
        })
        .expect("fixture must contain a ReleaseReference operation");
    let err = storage
        .released_reference(
            release_source,
            &[StructuralPathSegment::Referent],
            Construct::Operation(release_op),
        )
        .expect_err("ReleaseReference crossing Referent must be refused");
    assert_eq!(
        err.reason,
        RefusalReason::ForeignIdentity,
        "malformed ReleaseReference crossing Referent must return ForeignIdentity: {err:?}"
    );
}

#[test]
fn compositional_four_layer_returned_ref_branch_join_index_field_subslice_and_conflict() {
    let positive = r#"
data Row {
    label: [u8; 8];
    length: u64;
}
data Group {
    rows: [Row; 4];
}
data Table {
    groups: [Group; 4];
    unrelated: u64;
}

machine pick_group(table: @Table, outer: u64) -> @Group
    requires outer < 4u64
{
    (@table.groups[outer])
}

machine label_slice(row: @Row) -> @[u8] {
    transition row.length <= 8u64 {
        true -> (@row.label[0..row.length]),
        false -> ""
    }
}

machine measure(bytes: @[u8]) -> u64 {
    bytes.length
}

machine entry(
    primary: @mutable Table,
    secondary: @mutable Table,
    choose_primary: bool8,
    outer: u64,
    inner: u64,
    cut: u64
) -> u64
    requires outer < 4u64 && inner < 4u64
{
    let group: @Group = match choose_primary {
        true -> pick_group(primary, outer),
        false -> pick_group(secondary, outer)
    };
    let row: @Row = @group.rows[inner];
    let slice: @[u8] = label_slice(row);
    let narrowed: @[u8] = match cut <= slice.length {
        true -> (@slice[0..cut]),
        false -> (@slice[0..slice.length])
    };
    measure(narrowed)
}
"#;
    let verdict = judge_entry(positive);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "4-layer returned ref -> branch join -> runtime index -> field -> subslice must be accepted: {verdict:?}"
    );

    let negative = positive.replace(
        "    measure(narrowed)",
        "    primary.groups[outer].rows[inner].label[0] = 9u8;\n    measure(narrowed)",
    );
    let verdict = judge_entry(&negative);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "overlapping write to a possible branch-joined source row before last use must conflict: {verdict:?}"
    );
}

#[test]
fn compositional_branch_joined_view_subslice_and_literal_fallback_preserves_conflicts() {
    let positive = r#"
data Row {
    bytes: [u8; 8];
    length: u64;
}

machine row_prefix(row: @Row, flag: bool8) -> @[u8] {
    transition flag && row.length <= 8u64 {
        true -> (@row.bytes[0..row.length]),
        false -> "inner"
    }
}

machine measure(bytes: @[u8]) -> u64 {
    bytes.length
}

machine entry(
    left: @mutable [Row],
    right: @mutable [Row],
    use_left: bool8,
    flag: bool8,
    index: u64,
    cut: u64
) -> u64
    requires index < left.length && index < right.length
{
    let selected: @[u8] = match use_left {
        true -> row_prefix(@left[index], flag),
        false -> row_prefix(@right[index], flag)
    };
    let narrowed: @[u8] = match cut <= selected.length {
        true -> (@selected[0..cut]),
        false -> (@selected[0..selected.length])
    };
    measure(narrowed)
}
"#;
    let verdict = judge_entry(positive);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "branch-joined returned field subslice + literal fallback + nested subslice must be accepted: {verdict:?}"
    );

    let negative = positive.replace(
        "    measure(narrowed)",
        "    match index < right.length { true -> { right[index].bytes[0] = 7u8; }, false -> {} };\n    measure(narrowed)",
    );
    let verdict = judge_entry(&negative);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "overlapping write to right branch backing while narrowed subslice is live must conflict: {verdict:?}"
    );
}
