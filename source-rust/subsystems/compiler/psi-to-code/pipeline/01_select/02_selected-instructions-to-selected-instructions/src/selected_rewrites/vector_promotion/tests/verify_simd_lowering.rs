use super::*;
use crate::simd_lowering_verifier::*;

fn request(feature: Feature, required_bits: u16) -> SimdLoweringRequest {
    SimdLoweringRequest {
        machine: MachineId::new(1).unwrap(),
        proof: SimdProof::X86(X86FeatureSet::from_feature(feature).with_implied()),
        required_bits,
    }
}

#[test]
fn actual_byte_add_promotion_must_reach_the_proved_width() {
    let mut function = binary_pair(Kind::PackedAddU8x32Reg, false);
    let target = NativeTarget::linux_x64();
    promote(&mut function, Feature::Avx2);
    verify_simd_lowering(&function, target, request(Feature::Avx2, 256)).unwrap();
    let required = request(Feature::Avx512bw, 512);
    assert_eq!(
        verify_simd_lowering(&function, target, required),
        Err(SimdLoweringViolation {
            request: required,
            target,
            kind: SimdFailureKind::NarrowerThanProvedWidth,
            widest_bits: 256,
        })
    );
    promote(&mut function, Feature::Avx512bw);
    verify_simd_lowering(&function, target, required).unwrap();
}

fn jump(block: &mut SelectedBlock, destination: u32) {
    let mut instruction = terminator_instruction(&block.terminator).clone();
    instruction.kind = Kind::Jump;
    block.terminator = SelectedTerminator::Jump {
        instruction,
        successor: SelectedSuccessor {
            block: SelectedBlockId(destination),
            source_target: BlockId::new(u64::from(destination) + 1).unwrap(),
            psi_edge: Some(EdgeId::new(1).unwrap()),
            role: SelectedSuccessorRole::Semantic,
            bindings: vec![],
            structural_bindings: vec![],
            structural_case: None,
            work: vec![],
        },
    };
}

#[test]
fn scalar_cycle_survives_vector_preheader_and_spans_blocks() {
    let mut function = binary_pair(Kind::PackedAddU8x32Reg, false);
    let target = NativeTarget::linux_x64();
    let required = request(Feature::Avx2, 256);
    let mut body = halves(1, None).blocks[0].clone();
    body.id = SelectedBlockId(1);
    jump(&mut function.blocks[0], 1);
    jump(&mut body, 1);
    function.blocks.push(body.clone());
    let expected = Err(SimdLoweringViolation {
        request: required,
        target,
        kind: SimdFailureKind::ScalarLoopFallback,
        widest_bits: 256,
    });
    assert_eq!(verify_simd_lowering(&function, target, required), expected);
    body.id = SelectedBlockId(2);
    body.instructions.clear();
    function.blocks.push(body);
    jump(&mut function.blocks[1], 2);
    assert_eq!(verify_simd_lowering(&function, target, required), expected);
    jump(&mut function.blocks[2], 0);
    verify_simd_lowering(&function, target, required).unwrap();
}

#[test]
fn missing_machine_and_unreachable_vectors_cannot_discharge_request() {
    let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
    let required = request(Feature::Avx2, 256);
    let expected = Err(SimdLoweringViolation {
        request: required,
        target: plan.target,
        kind: SimdFailureKind::MissingVectorInstruction,
        widest_bits: 0,
    });
    assert_eq!(verify_plan(&plan, &[required]), expected);
    let mut function = halves(1, None);
    let mut dead = binary_pair(Kind::PackedAddU8x32Reg, false).blocks[0].clone();
    dead.id = SelectedBlockId(1);
    function.blocks.push(dead);
    plan.functions.push(function);
    verify_plan(&plan, &[]).unwrap();
    assert_eq!(verify_plan(&plan, &[required]), expected);
}

#[test]
fn neon_composition_requires_declared_parts() {
    let mut function = halves(1, None);
    let target = NativeTarget::linux_arm64();
    let required = |allow_composition| SimdLoweringRequest {
        machine: function.machine,
        required_bits: 256,
        proof: SimdProof::Neon {
            features: target::Aarch64FeatureSet::BASELINE_AARCH64,
            allow_composition,
        },
    };
    let composed = required(true);
    let native = required(false);
    function.blocks[0].instructions[0].kind = Kind::PackedAddU8x16Reg;
    assert_eq!(
        verify_simd_lowering(&function, target, composed)
            .unwrap_err()
            .kind,
        SimdFailureKind::NarrowerThanProvedWidth
    );
    function.blocks[0].instructions[1].kind = Kind::PackedAddU8x16Reg;
    verify_simd_lowering(&function, target, composed).unwrap();
    assert_eq!(
        verify_simd_lowering(&function, target, native)
            .unwrap_err()
            .kind,
        SimdFailureKind::NarrowerThanProvedWidth
    );
}

#[test]
fn proof_must_cover_the_target_and_actual_register_width() {
    let function = binary_pair(Kind::PackedAddU8x32Reg, false);
    for (target, feature) in [
        (NativeTarget::linux_arm64(), Feature::Avx2),
        (NativeTarget::linux_x64(), Feature::Sse2),
    ] {
        assert_eq!(
            verify_simd_lowering(&function, target, request(feature, 256))
                .unwrap_err()
                .kind,
            SimdFailureKind::InvalidProof
        );
    }
}
