// Positive and negative twin tests for constant-offset multi-tap loads
// (`slice[index + offset]`) and branchless `SelectI64` (min/max/clamp and
// general compare+select) across x86-64 (AVX-512 -> AVX2 -> AVX/SSE) and
// AArch64 NEON.

use super::*;
use optimization_core::AcceptedObligationFactIdentity;
use selected_instructions::{
    SelectI64Condition, SelectedInstructionKind as Kind,
    instructions::{IntegerBinary512, SseIntegerOp},
};
use semantic_vocabulary::ObligationId;
use target::{TargetProfile, X86FeatureSet, X86TargetFeature};

impl LoopBody<'_> {
    fn load_indexed(
        &mut self,
        pointer: VirtualRegisterId,
        index: VirtualRegisterId,
        byte_size: u8,
        extent: Option<u64>,
    ) -> VirtualRegisterId {
        let loaded = self.define(
            Kind::LoadIndexed {
                byte_offset: 0,
                byte_size,
                scale: byte_size,
                signed: true,
            },
            self.keys.scaled_indexed_load.unwrap(),
            &[pointer, index],
        );
        let role = match extent {
            Some(bound) => SelectedMemoryAccessRole::ReadIndexedPrimitive {
                index: ValueId::new(2).unwrap(),
                stride: u32::from(byte_size),
                extent: Some(bound),
                obligation: ObligationId::new(1).unwrap(),
                accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
            },
            None => SelectedMemoryAccessRole::ReadPlace,
        };
        self.record_access(pointer, byte_size, role);
        loaded
    }

    fn store_indexed(&mut self, byte_size: u8, value: VirtualRegisterId) {
        let destination = VirtualRegisterId(0);
        self.emit(
            Kind::StoreIndexed {
                byte_offset: 0,
                byte_size,
                scale: byte_size,
            },
            self.keys.store_indexed.unwrap(),
            &[destination, self.index, value],
        );
        self.record_access(destination, byte_size, SelectedMemoryAccessRole::WritePlace);
    }

    fn tap_index(&mut self, offset: u8) -> VirtualRegisterId {
        self.define(
            Kind::ExactAddI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::unsigned(offset.into()),
                obligation: ObligationId::new(u64::from(offset)).unwrap(),
                accepted_fact: selected_instructions::SelectedPayloads::default()
                    .exact_facts
                    .push(AcceptedObligationFactIdentity::from_bytes([offset; 32])),
            },
            self.keys.add_i64_immediate,
            &[self.index],
        )
    }

    fn compare_select(
        &mut self,
        compared: VirtualRegisterId,
        bound: i128,
        condition: SelectI64Condition,
        when_true: VirtualRegisterId,
        when_false: VirtualRegisterId,
    ) -> VirtualRegisterId {
        self.emit(
            Kind::CompareI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    IntegerValue::Signed(bound),
                )
                .expect("selected immediate fits 64 bits"),
            },
            self.keys.compare_i64_immediate,
            &[compared],
        );
        self.define(
            Kind::SelectI64 { condition },
            self.keys.select_i64.unwrap(),
            &[when_true, when_false],
        )
    }

    fn clamp_bound(
        &mut self,
        input: VirtualRegisterId,
        bound: i128,
        condition: SelectI64Condition,
    ) -> VirtualRegisterId {
        let limit = self.define(
            Kind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    IntegerValue::Signed(bound),
                )
                .expect("selected immediate fits 64 bits"),
            },
            self.keys.materialize_i64,
            &[],
        );
        self.compare_select(input, bound, condition, input, limit)
    }
}

/// Builds a 3-tap i32 stencil: `dst[index] = src[index] + src[index + 1] + src[index + 2]`.
fn build_multi_tap_stencil_fixture(
    target: NativeTarget,
    alias_src_with_dst: bool,
    constant_limit: Option<u64>,
    source_extent: Option<u64>,
) -> LoopFixture {
    counted_loop(
        target,
        LoopLayout::Indexed,
        alias_src_with_dst,
        constant_limit,
        |body| {
            let source = VirtualRegisterId(if alias_src_with_dst { 0 } else { 1 });
            let first = body.load_indexed(source, body.index, 4, source_extent);
            let next_index = body.tap_index(1);
            let second = body.load_indexed(source, next_index, 4, source_extent);
            let last_index = body.tap_index(2);
            let third = body.load_indexed(source, last_index, 4, source_extent);
            let partial = body.add(first, second);
            let sum = body.add(partial, third);
            body.store_indexed(4, sum);
            next_index
        },
    )
}

/// Builds a clamp loop: `dst[index] = min(max(src[index], 0), 100)`.
fn build_clamp_select_fixture(target: NativeTarget, constant_limit: Option<u64>) -> LoopFixture {
    counted_loop(target, LoopLayout::Indexed, false, constant_limit, |body| {
        let loaded = body.load_indexed(VirtualRegisterId(1), body.index, 4, None);
        let lower = body.clamp_bound(loaded, 0, SelectI64Condition::I64GreaterThan);
        let clamped = body.clamp_bound(lower, 100, SelectI64Condition::I64LessThan);
        body.store_indexed(4, clamped);
        body.advance(1)
    })
}

/// Builds `dst[index] = (a[index] > 10) ? b[index] : c[index]`.
/// Adding an unextended value before the comparison makes the high bits unknown.
fn build_general_select_fixture(
    target: NativeTarget,
    byte_size: u8,
    poison_high_bits: bool,
) -> LoopFixture {
    counted_loop(target, LoopLayout::Indexed, false, Some(64), |body| {
        let mut compared = body.load_indexed(VirtualRegisterId(1), body.index, byte_size, None);
        let when_true = body.load_indexed(VirtualRegisterId(2), body.index, byte_size, None);
        let when_false = body.load_indexed(VirtualRegisterId(3), body.index, byte_size, None);
        if poison_high_bits {
            compared = body.add(compared, when_true);
        }
        let selected = body.compare_select(
            compared,
            10,
            SelectI64Condition::I64GreaterThan,
            when_true,
            when_false,
        );
        body.store_indexed(byte_size, selected);
        body.advance(1)
    })
}

fn run_autovec(
    function: &mut SelectedFunction,
    structural: &LegalizedStructuralContract,
    isa: LoopIsa,
    target: NativeTarget,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) {
    vectorize_scalar_loops(
        function,
        Some(structural),
        LoopPass::Selection {
            allow_vector128_copy: true,
            isa,
        },
        target,
        constraints,
        catalog,
    )
    .unwrap();
    verify_selected_function_invariants_with_scratch(
        function,
        &mut SelectedInvariantScratch::new(),
    )
    .unwrap();
}

#[test]
fn multi_tap_stencil_vectorizes_across_x86_widths_and_aarch64_neon() {
    // 1. x86-64 AVX-512 (ZMM): emits PackedLoadInteger512 (tap 0) and PackedLoad512 { byte_offset: 4 / 8 }.
    let (mut zmm_fn, structural, constraints, catalog) =
        build_multi_tap_stencil_fixture(NativeTarget::linux_x64(), false, Some(64), Some(66));
    run_autovec(
        &mut zmm_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx512f),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let zmm_kinds: Vec<Kind> = zmm_fn
        .instructions()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(
        zmm_kinds.contains(&Kind::PackedLoadInteger512 { lane_bytes: 4 }),
        "expected tap-0 ZMM load"
    );
    assert!(
        zmm_kinds.contains(&Kind::PackedLoad512 { byte_offset: 4 }),
        "expected tap-1 ZMM load at byte_offset 4"
    );
    assert!(
        zmm_kinds.contains(&Kind::PackedLoad512 { byte_offset: 8 }),
        "expected tap-2 ZMM load at byte_offset 8"
    );
    assert!(
        zmm_kinds.contains(&Kind::PackedStoreInteger512 { lane_bytes: 4 }),
        "expected ZMM store"
    );

    // 2. x86-64 AVX2 (YMM): emits PackedLoad256Indexed with exact SIB displacements 0, 4, 8.
    let (mut avx2_fn, structural, constraints, catalog) =
        build_multi_tap_stencil_fixture(NativeTarget::linux_x64(), false, None, None);
    run_autovec(
        &mut avx2_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx2),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let avx2_kinds: Vec<Kind> = avx2_fn
        .instructions()
        .map(|instruction| instruction.kind)
        .collect();
    for expected_offset in [0, 4, 8] {
        assert!(
            avx2_kinds.contains(&Kind::PackedLoad256Indexed {
                byte_offset: expected_offset,
                scale: 4,
            }),
            "expected AVX2 tap load at byte_offset {expected_offset}"
        );
    }

    // 3. x86-64 SSE2 (XMM): emits PackedLoad128Indexed with exact SIB displacements 0, 4, 8.
    let (mut sse_fn, structural, constraints, catalog) =
        build_multi_tap_stencil_fixture(NativeTarget::linux_x64(), false, None, None);
    run_autovec(
        &mut sse_fn,
        &structural,
        LoopIsa::for_target(Some(TargetProfile::LinuxX64), X86FeatureSet::EMPTY),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let sse_kinds: Vec<Kind> = sse_fn
        .instructions()
        .map(|instruction| instruction.kind)
        .collect();
    for expected_offset in [0, 4, 8] {
        assert!(
            sse_kinds.contains(&Kind::PackedLoad128Indexed {
                byte_offset: expected_offset,
                scale: 4,
            }),
            "expected SSE tap load at byte_offset {expected_offset}"
        );
    }

    // 4. AArch64 NEON: pre-biases tap pointers with AddressOffset { byte_offset: 4 / 8 }
    //    and emits PackedLoad128Indexed / PackedLoad128.
    let (mut neon_fn, structural, constraints, catalog) =
        build_multi_tap_stencil_fixture(NativeTarget::macos_arm64(), false, None, None);
    run_autovec(
        &mut neon_fn,
        &structural,
        LoopIsa::Neon,
        NativeTarget::macos_arm64(),
        &constraints,
        &catalog,
    );
    let neon_kinds: Vec<Kind> = neon_fn
        .instructions()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(
        neon_kinds.contains(&Kind::AddressOffset { byte_offset: 4 }),
        "expected NEON preheader tap-1 bias"
    );
    assert!(
        neon_kinds.contains(&Kind::AddressOffset { byte_offset: 8 }),
        "expected NEON preheader tap-2 bias"
    );
    assert!(
        neon_kinds.iter().any(|kind| matches!(
            kind,
            Kind::PackedLoad128Indexed { .. } | Kind::PackedLoad128 { .. }
        )),
        "expected NEON packed loads"
    );
}

#[test]
fn multi_tap_stencil_rejects_out_of_bounds_and_aliasing_offsets_fail_closed() {
    // Negative twin 1: fixed extent 16 with loop limit 16 and tap +2 (16 + 2 = 18 > 16) -> REJECT.
    let (mut oob_fn, structural, constraints, catalog) =
        build_multi_tap_stencil_fixture(NativeTarget::linux_x64(), false, Some(16), Some(16));
    let before_oob = oob_fn.clone();
    run_autovec(
        &mut oob_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx2),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    assert_eq!(
        oob_fn, before_oob,
        "out-of-bounds multi-tap offset must fail closed without mutating the loop"
    );

    // Positive twin 1: fixed extent 16 with loop limit 14 and tap +2 (14 + 2 = 16 <= 16) -> ACCEPT.
    let (mut in_bounds_fn, structural, constraints, catalog) =
        build_multi_tap_stencil_fixture(NativeTarget::linux_x64(), false, Some(14), Some(16));
    let initial_blocks = in_bounds_fn.blocks.len();
    run_autovec(
        &mut in_bounds_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx2),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    assert!(
        in_bounds_fn.blocks.len() > initial_blocks,
        "in-bounds multi-tap offset (14 + 2 <= 16) should vectorize"
    );

    // Negative twin 2: same-slice self-read with offset k != 0 (`dst[i] = dst[i] + dst[i+1] + dst[i+2]`) -> REJECT.
    for (target, isa) in [
        (
            NativeTarget::linux_x64(),
            LoopIsa::for_target(
                Some(TargetProfile::LinuxX64),
                X86FeatureSet::from_feature(X86TargetFeature::Avx2),
            ),
        ),
        (NativeTarget::macos_arm64(), LoopIsa::Neon),
    ] {
        let (mut alias_fn, structural, constraints, catalog) =
            build_multi_tap_stencil_fixture(target, true, Some(64), Some(66));
        let before_alias = alias_fn.clone();
        run_autovec(
            &mut alias_fn,
            &structural,
            isa,
            target,
            &constraints,
            &catalog,
        );
        assert_eq!(
            alias_fn, before_alias,
            "aliasing multi-tap self-read must fail closed on {target:?}"
        );
    }
}

#[test]
fn branchless_select_clamp_lowers_across_avx512_avx2_sse41_and_neon() {
    // 1. x86-64 AVX-512: MaxSignedDword + MinSignedDword on ZMM.
    let (mut zmm_fn, structural, constraints, catalog) =
        build_clamp_select_fixture(NativeTarget::linux_x64(), Some(64));
    run_autovec(
        &mut zmm_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx512f),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let zmm_kinds: Vec<Kind> = zmm_fn
        .instructions()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(zmm_kinds.contains(&Kind::PackedIntegerBinary512 {
        operation: IntegerBinary512::MaxSignedDword,
    }));
    assert!(zmm_kinds.contains(&Kind::PackedIntegerBinary512 {
        operation: IntegerBinary512::MinSignedDword,
    }));

    // 2. x86-64 AVX2: PackedMaxI32x8Reg + PackedMinI32x8Reg on YMM.
    let (mut avx2_fn, structural, constraints, catalog) =
        build_clamp_select_fixture(NativeTarget::linux_x64(), Some(64));
    run_autovec(
        &mut avx2_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx2),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let avx2_kinds: Vec<Kind> = avx2_fn
        .instructions()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(avx2_kinds.contains(&Kind::PackedMaxI32x8Reg));
    assert!(avx2_kinds.contains(&Kind::PackedMinI32x8Reg));

    // 3. x86-64 SSE4.1: PackedSseBinary128Reg Max/MinDoublewordsSigned on XMM.
    let (mut sse41_fn, structural, constraints, catalog) =
        build_clamp_select_fixture(NativeTarget::linux_x64(), Some(64));
    run_autovec(
        &mut sse41_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Sse4_1),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let sse41_kinds: Vec<Kind> = sse41_fn
        .instructions()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(sse41_kinds.contains(&Kind::PackedSseBinary128Reg {
        operation: SseIntegerOp::MaxDoublewordsSigned,
    }));
    assert!(sse41_kinds.contains(&Kind::PackedSseBinary128Reg {
        operation: SseIntegerOp::MinDoublewordsSigned,
    }));

    // 4. Negative twin: x86-64 baseline SSE2 (no SSE4.1) rejects i32 min/max fail-closed.
    let (mut sse2_fn, structural, constraints, catalog) =
        build_clamp_select_fixture(NativeTarget::linux_x64(), Some(64));
    let before_sse2 = sse2_fn.clone();
    run_autovec(
        &mut sse2_fn,
        &structural,
        LoopIsa::for_target(Some(TargetProfile::LinuxX64), X86FeatureSet::EMPTY),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    assert_eq!(
        sse2_fn, before_sse2,
        "baseline SSE2 without SSE4.1 must not emit pminsd/pmaxsd"
    );

    // 5. AArch64 NEON: PackedMaxI32x4Reg + PackedMinI32x4Reg.
    let (mut neon_fn, structural, constraints, catalog) =
        build_clamp_select_fixture(NativeTarget::macos_arm64(), Some(64));
    run_autovec(
        &mut neon_fn,
        &structural,
        LoopIsa::Neon,
        NativeTarget::macos_arm64(),
        &constraints,
        &catalog,
    );
    let neon_kinds: Vec<Kind> = neon_fn
        .instructions()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(neon_kinds.contains(&Kind::PackedMaxI32x4Reg));
    assert!(neon_kinds.contains(&Kind::PackedMinI32x4Reg));
}

#[test]
fn branchless_general_select_vectorizes_on_x86_and_neon_and_rejects_unproved_high_bits() {
    // 1. AArch64 NEON i32 select: PackedCmpGtI32x4Reg + PackedBitSelectI16x8Reg (bsl).
    let (mut neon_fn, structural, constraints, catalog) =
        build_general_select_fixture(NativeTarget::macos_arm64(), 4, false);
    run_autovec(
        &mut neon_fn,
        &structural,
        LoopIsa::Neon,
        NativeTarget::macos_arm64(),
        &constraints,
        &catalog,
    );
    let neon_kinds: Vec<Kind> = neon_fn
        .instructions()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(neon_kinds.contains(&Kind::PackedCmpGtI32x4Reg));
    assert!(neon_kinds.contains(&Kind::PackedBitSelectI16x8Reg));

    // 2. x86-64 AVX-512/AVX2 i32 select cleanly descends to 128-bit AVX (PackedCmpGtI32x4Reg + PackedBitSelectI16x8Reg).
    let (mut x86_i32_fn, structural, constraints, catalog) =
        build_general_select_fixture(NativeTarget::linux_x64(), 4, false);
    run_autovec(
        &mut x86_i32_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx512f),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let x86_i32_kinds: Vec<Kind> = x86_i32_fn
        .instructions()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(x86_i32_kinds.contains(&Kind::PackedCmpGtI32x4Reg));
    assert!(x86_i32_kinds.contains(&Kind::PackedBitSelectI16x8Reg));

    // 3. x86-64 AVX2 i16 select stays at 256-bit (PackedCmpGtI16x16Reg + And/AndNot/Or).
    let (mut x86_i16_fn, structural, constraints, catalog) =
        build_general_select_fixture(NativeTarget::linux_x64(), 2, false);
    run_autovec(
        &mut x86_i16_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx2),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let x86_i16_kinds: Vec<Kind> = x86_i16_fn
        .instructions()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(x86_i16_kinds.contains(&Kind::PackedCmpGtI16x16Reg));
    assert!(x86_i16_kinds.contains(&Kind::PackedAndU8x32Reg));
    assert!(x86_i16_kinds.contains(&Kind::PackedAndNotU8x32Reg));
    assert!(x86_i16_kinds.contains(&Kind::PackedOrU8x32Reg));

    // 4. Negative twin: x86-64 baseline SSE2 (no AVX) rejects general select fail-closed.
    let (mut sse2_fn, structural, constraints, catalog) =
        build_general_select_fixture(NativeTarget::linux_x64(), 4, false);
    let before_sse2 = sse2_fn.clone();
    run_autovec(
        &mut sse2_fn,
        &structural,
        LoopIsa::for_target(Some(TargetProfile::LinuxX64), X86FeatureSet::EMPTY),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    assert_eq!(
        sse2_fn, before_sse2,
        "baseline SSE2 without AVX must reject VEX compare+select fail-closed"
    );

    // 5. Negative twin: comparing a value with unproved high bits (unextended WrappingAddI64) fails closed.
    let (mut poisoned_fn, structural, constraints, catalog) =
        build_general_select_fixture(NativeTarget::macos_arm64(), 4, true);
    let before_poisoned = poisoned_fn.clone();
    run_autovec(
        &mut poisoned_fn,
        &structural,
        LoopIsa::Neon,
        NativeTarget::macos_arm64(),
        &constraints,
        &catalog,
    );
    assert_eq!(
        poisoned_fn, before_poisoned,
        "comparing unextended 64-bit wrapping sum must fail closed"
    );

    // 6. x86-64 AVX-512F + AVX-512DQ i32 select emits 512-bit ZMM compare + blend.
    let (mut zmm_i32_fn, structural, constraints, catalog) =
        build_general_select_fixture(NativeTarget::linux_x64(), 4, false);
    run_autovec(
        &mut zmm_i32_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx512f).with(X86TargetFeature::Avx512dq),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let zmm_i32_kinds: Vec<Kind> = zmm_i32_fn
        .instructions()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(zmm_i32_kinds.contains(&Kind::PackedIntegerBinary512 {
        operation: selected_instructions::instructions::IntegerBinary512::CmpGtSignedDword,
    }));
    assert!(zmm_i32_kinds.contains(&Kind::PackedIntegerBinary512 {
        operation: selected_instructions::instructions::IntegerBinary512::And,
    }));
    assert!(zmm_i32_kinds.contains(&Kind::PackedIntegerBinary512 {
        operation: selected_instructions::instructions::IntegerBinary512::AndNot,
    }));
    assert!(zmm_i32_kinds.contains(&Kind::PackedIntegerBinary512 {
        operation: selected_instructions::instructions::IntegerBinary512::Or,
    }));

    // 7. x86-64 AVX-512BW i16 select emits 512-bit ZMM compare + blend without requiring AVX-512DQ.
    let (mut zmm_i16_fn, structural, constraints, catalog) =
        build_general_select_fixture(NativeTarget::linux_x64(), 2, false);
    run_autovec(
        &mut zmm_i16_fn,
        &structural,
        LoopIsa::for_target(
            Some(TargetProfile::LinuxX64),
            X86FeatureSet::from_feature(X86TargetFeature::Avx512bw),
        ),
        NativeTarget::linux_x64(),
        &constraints,
        &catalog,
    );
    let zmm_i16_kinds: Vec<Kind> = zmm_i16_fn
        .instructions()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(zmm_i16_kinds.contains(&Kind::PackedIntegerBinary512 {
        operation: selected_instructions::instructions::IntegerBinary512::CmpGtSignedWord,
    }));
    assert!(zmm_i16_kinds.contains(&Kind::PackedIntegerBinary512 {
        operation: selected_instructions::instructions::IntegerBinary512::And,
    }));
}
