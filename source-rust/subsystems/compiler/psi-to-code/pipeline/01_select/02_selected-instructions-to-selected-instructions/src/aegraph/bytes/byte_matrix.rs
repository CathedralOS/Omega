// Generates deterministic single-region scalar workloads to stress-test the production
// extractor and verify each rewritten region against a wrapping 64-bit reference evaluator.
use super::*;
use register_environment::baseline_target_register_environment;
use selected_instructions::{ShiftDirection, ShiftedAluOp};
use target::NativeTarget;

const INPUTS: usize = 8;
// At most 13 input instructions. Leave room for emitted temporaries and copies.
const REGISTERS: usize = 64;
pub(super) const CASES: usize = 6usize.pow(6) * 2 * 4 * 4;

struct Case {
    operators: [usize; 6], // Six operator slots, each in 0..6 (add, sub, mul, and, or, xor).
    scale_by_five: bool,   // Selects `* 5` vs `<< 2` on the left arm to vary LEA/mul fusion.
    branch: usize,         // Right-arm shape in 0..4 (shl2, mul5, left*2, or first*inputs[7]).
    demand: usize,         // Output tuple shape in 0..4; demand 3 duplicates `result` via a copy.
}

impl Case {
    fn new(index: usize) -> Self {
        // CASES has only factors 2 and 3. This coprime stride visits every
        // tuple once, covering every branch/demand pair in each 32 visits.
        let mut ordinal = (index as u64 * 922_711 % CASES as u64) as usize;
        let mut digit = |radix: usize| {
            let value = ordinal % radix;
            ordinal /= radix;
            value
        };
        Self {
            demand: digit(4),
            branch: digit(4),
            scale_by_five: digit(2) != 0,
            operators: std::array::from_fn(|_| digit(6)),
        }
    }

    // Evaluate the source expression with 64-bit wrapping semantics, without
    // using the emitted operands, optimizer, cost model or oracle.
    fn reference(&self, inputs: [u64; INPUTS]) -> [u64; 3] {
        let apply = |slot: usize, left: u64, right: u64| match self.operators[slot] {
            0 => left.wrapping_add(right),
            1 => left.wrapping_sub(right),
            2 => left.wrapping_mul(right),
            3 => left & right,
            4 => left | right,
            5 => left ^ right,
            _ => unreachable!(),
        };
        let first = apply(0, inputs[0], inputs[1]);
        let shared = apply(1, first, inputs[2]);
        let left =
            inputs[3].wrapping_add(shared.wrapping_mul(if self.scale_by_five { 5 } else { 4 }));
        let right = inputs[4].wrapping_add(match self.branch {
            0 => shared.wrapping_mul(4),
            1 => shared.wrapping_mul(5),
            2 => left.wrapping_mul(2),
            3 => first.wrapping_mul(inputs[7]),
            _ => unreachable!(),
        });
        let joined = apply(4, apply(2, left, inputs[5]), apply(3, right, inputs[6]));
        let result = apply(5, joined, shared);
        match self.demand {
            0 => [result, 0, 0],
            1 => [shared, result, 0],
            2 => [left, right, result],
            3 => [result, result, 0],
            _ => unreachable!(),
        }
    }

    fn emit(&self, rows: &EmitRows<'_>, region: &mut Vec<SelectedInstruction>) -> Vec<usize> {
        // Here class numbers are only placeholders for operand registers in
        // the target row builder. Production constructs its own graph below.
        let mut push = |node| {
            let destination = (INPUTS + region.len()) as u32;
            let instruction = rows
                .build_instruction(
                    node,
                    VirtualRegisterId(destination),
                    SelectedInstructionId(region.len() as u32),
                    SelectedInstructionProvenance::default(),
                    |source| Some(VirtualRegisterId(source.0)),
                )
                .unwrap();
            region.push(instruction);
            EClassId(destination)
        };
        let binary = |slot: usize, left, right| match self.operators[slot] {
            0 => ENode::Add(left, right),
            1 => ENode::Sub(left, right),
            2 => ENode::Mul(left, right),
            3 => ENode::And(left, right),
            4 => ENode::Or(left, right),
            5 => ENode::Xor(left, right),
            _ => unreachable!(),
        };
        let first = push(binary(0, EClassId(0), EClassId(1)));
        let shared = push(binary(1, first, EClassId(2)));
        let scaled = if self.scale_by_five {
            let factor = push(ENode::Const(5));
            push(ENode::Mul(shared, factor))
        } else {
            push(ENode::ShlImm(shared, 2))
        };
        let left = push(ENode::Add(EClassId(3), scaled));
        let second = match self.branch {
            0 => push(ENode::ShlImm(shared, 2)),
            1 => {
                let factor = push(ENode::Const(5));
                push(ENode::Mul(shared, factor))
            }
            2 => push(ENode::Add(left, left)),
            3 => push(ENode::Mul(first, EClassId(7))),
            _ => unreachable!(),
        };
        let right = push(ENode::Add(EClassId(4), second));
        let left_arm = push(binary(2, left, EClassId(5)));
        let right_arm = push(binary(3, right, EClassId(6)));
        let joined = push(binary(4, left_arm, right_arm));
        let result = push(binary(5, joined, shared)).0 as usize;
        match self.demand {
            0 => vec![result],
            1 => vec![shared.0 as usize, result],
            2 => vec![left.0 as usize, right.0 as usize, result],
            3 => {
                region.push(rows.build_copy(
                    VirtualRegisterId(result as u32),
                    VirtualRegisterId(result as u32 + 1),
                    SelectedInstructionId(region.len() as u32),
                    SelectedInstructionProvenance::default(),
                ));
                vec![result, result + 1]
            }
            _ => unreachable!(),
        }
    }
}

// Interpret the actual selected rows, including fused instructions and copies.
// No flags are live across this pure region. Reject any unmodelled operation.
fn execute(region: &[SelectedInstruction], inputs: [u64; INPUTS]) -> [u64; REGISTERS] {
    use SelectedInstructionKind::*;
    let mut values = [0; REGISTERS];
    values[..INPUTS].copy_from_slice(&inputs);
    for instruction in region {
        let (destination, operands) = instruction.operands.split_last().unwrap();
        let read = |index: usize| values[operands[index].virtual_register.0 as usize];
        #[allow(clippy::wildcard_enum_match_arm)] // Fail closed outside this scalar subset.
        let result = match instruction.kind {
            MaterializeI64 { value }
                if let IntegerValue::Unsigned(number) = value.into_integer_value() =>
            {
                u64::try_from(number).unwrap()
            }
            CopyI64 => read(0),
            WrappingAddI64 => read(0).wrapping_add(read(1)),
            WrappingSubtractI64 => read(0).wrapping_sub(read(1)),
            WrappingMultiplyI64 => read(0).wrapping_mul(read(1)),
            WrappingMultiplyI64Immediate { immediate }
            | ExactMultiplyI64Immediate { immediate, .. } => {
                read(0).wrapping_mul(i64::from(immediate) as u64)
            }
            BitwiseAndI64 => read(0) & read(1),
            BitwiseOrI64 => read(0) | read(1),
            BitwiseXorI64 => read(0) ^ read(1),
            ShiftLeftI64Immediate { shift } => read(0) << shift,
            AddShiftedLeftI64 { shift } => read(0).wrapping_add(read(1) << shift),
            MultiplyAddI64 => read(0).wrapping_mul(read(1)).wrapping_add(read(2)),
            ShiftedAluI64 {
                op,
                shift_kind: ShiftDirection::Left,
                shift,
            } => {
                let shifted = read(1) << shift;
                match op {
                    ShiftedAluOp::Add => read(0).wrapping_add(shifted),
                    ShiftedAluOp::Subtract => read(0).wrapping_sub(shifted),
                    ShiftedAluOp::BitwiseAnd => read(0) & shifted,
                    ShiftedAluOp::BitwiseOr => read(0) | shifted,
                    ShiftedAluOp::BitwiseXor => read(0) ^ shifted,
                }
            }
            other => panic!("unsupported matrix operation {other:?}"),
        };
        values[destination.virtual_register.0 as usize] = result;
    }
    values
}

fn check(
    index: usize,
    case: &Case,
    environment: &ValidatedTargetRegisterEnvironment,
    rows: &EmitRows<'_>,
    region: &[SelectedInstruction],
    outputs: &[usize],
) {
    // Demand 3 requires two distinct destinations even though both values
    // agree. A zip against the padded reference alone can miss a lost output.
    assert_eq!(
        outputs.len(),
        [1, 2, 3, 2][case.demand],
        "matrix output count in case {index}"
    );
    for (position, output) in outputs.iter().enumerate() {
        assert!(
            !outputs[..position].contains(output),
            "repeated matrix output register in case {index}"
        );
    }
    let mut defined = [false; REGISTERS];
    defined[..INPUTS].fill(true);
    for instruction in region {
        assert!(
            is_pure_aegraph_inst(
                instruction,
                &[1; REGISTERS],
                &[Some(RegFileClass::Gpr); REGISTERS],
                selected_instruction_analyses::AvailableFeatures::None,
                &[false; REGISTERS],
                &[],
                &[],
                rows,
            ),
            "impure row in case {index}"
        );
        let constraint = environment.constraint(instruction.constraint).unwrap();
        assert_eq!(instruction.implicit_uses, constraint.implicit_uses);
        assert_eq!(instruction.implicit_defs, constraint.implicit_defs);
        assert_eq!(instruction.clobbers, constraint.clobbers);
        assert_eq!(instruction.operands.len(), constraint.operands.len());
        for (operand, spec) in instruction.operands.iter().zip(&constraint.operands) {
            assert_eq!(operand.operand, spec.operand);
            assert_eq!(operand.access, spec.access);
            assert_eq!(operand.class, spec.class);
            assert_eq!(operand.fixed_view, spec.fixed_view);
            assert_eq!(operand.tied_to, spec.tied_to);
            assert_eq!(operand.early_clobber, spec.early_clobber);
        }
        let (destination, sources) = instruction.operands.split_last().unwrap();
        for source in sources {
            assert!(
                defined[source.virtual_register.0 as usize],
                "undefined read in case {index}"
            );
        }
        assert!(
            !std::mem::replace(&mut defined[destination.virtual_register.0 as usize], true),
            "multiple definitions in case {index}"
        );
    }
    assert!(
        outputs.iter().all(|&output| defined[output]),
        "missing result in case {index}"
    );
    let mut state = index as u64 + 1;
    for sample in 0..16 {
        let inputs = std::array::from_fn(|position| match sample {
            0 => 0,
            1 => u64::MAX,
            2 => 1,
            3 => 1 << 63,
            4 => (1 << 63) - 1,
            5 => [0xaaaa_aaaa_aaaa_aaaa, 0x5555_5555_5555_5555][position % 2],
            6 => [u64::MAX, 1, 0, 1 << 63][position % 4],
            7 => 1 << (9 * position),
            _ => {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state
            }
        });
        let expected = case.reference(inputs);
        let actual = execute(region, inputs);
        for (&output, value) in outputs.iter().zip(expected) {
            assert_eq!(
                actual[output], value,
                "matrix result mismatch on {:?} case {index} output {output} inputs {inputs:?}",
                rows.arch
            );
        }
    }
}

#[test]
#[should_panic(expected = "matrix result mismatch")]
fn misdirecting_only_the_duplicate_result_fails_validation() {
    mutate_results(1, |region, _| {
        let copy = region.last_mut().unwrap();
        assert_eq!(copy.kind, SelectedInstructionKind::CopyI64);
        copy.operands[0].virtual_register = VirtualRegisterId(0);
    });
}

#[test]
#[should_panic(expected = "matrix output count")]
fn dropping_the_duplicate_result_fails_validation() {
    mutate_results(1, |_, outputs| {
        outputs.pop();
    });
}

#[test]
#[should_panic(expected = "matrix output count")]
fn adding_an_unrequested_result_fails_validation() {
    mutate_results(2, |_, outputs| {
        assert_eq!(outputs.len(), 3);
        outputs.push(0);
    });
}

#[test]
#[should_panic(expected = "repeated matrix output register")]
fn aliasing_the_duplicate_result_fails_validation() {
    mutate_results(1, |_, outputs| outputs[1] = outputs[0]);
}

fn mutate_results(index: usize, mutate: impl FnOnce(&mut [SelectedInstruction], &mut Vec<usize>)) {
    let target = NativeTarget::linux_arm64();
    let environment = baseline_target_register_environment(target).unwrap();
    let rows = EmitRows::resolve(
        &environment,
        &environment.selected_keys(),
        target.architecture,
    )
    .unwrap();
    let case = Case::new(index);
    assert_eq!(case.demand, if index == 1 { 3 } else { 2 });
    let mut region = Vec::new();
    let mut outputs = case.emit(&rows, &mut region);
    mutate(&mut region, &mut outputs);
    check(index, &case, &environment, &rows, &region, &outputs);
}

// Preserve the pairwise prefix. Starting with its uncovered triples, repeatedly
// select the case in 847..5925 covering the most new triples, breaking ties
// by lower index. These are the selected indices, sorted for reproducibility.
// Swap instead of copying so larger runs never repeat a case or lose its seed.
const PAIR_PREFIX: usize = 847;
const SUPPLEMENT: &[usize] = &[
    1269, 1305, 1393, 1397, 1398, 1405, 1501, 1661, 1725, 1757, 1778, 1874, 1899, 1927, 2034, 2373,
    2533, 2554, 2616, 2631, 2681, 2706, 2716, 2747, 2748, 2751, 2752, 2809, 2837, 2876, 2882, 2900,
    2917, 2922, 2930, 2948, 2952, 2955, 2957, 2985, 2992, 2993, 3007, 3017, 3030, 3037, 3042, 3052,
    3097, 3120, 3124, 3134, 3156, 3166, 3204, 3228, 3231, 3254, 3258, 3267, 3272, 3276, 3280, 3290,
    3293, 3357, 3396, 3410, 3421, 3481, 3592, 3641, 3865, 3897, 3912, 3956, 3976, 3990, 4011, 4036,
    4157, 4228, 4242, 4250, 4318, 4335, 4388, 4421, 4477, 4541, 4555, 4566, 4580, 4612, 4637, 4668,
    4683, 4685, 4694, 4722, 4781, 4825, 4829, 4876, 4926, 4957, 4986, 4989, 5074, 5125, 5145, 5220,
    5221, 5234, 5252, 5285, 5337, 5377, 5393, 5402, 5412, 5434, 5441, 5483, 5497, 5501, 5527, 5541,
    5572, 5586, 5594, 5598, 5657, 5661, 5669, 5732, 5744, 5747, 5757, 5821, 5857, 5868, 5924,
];

fn case_index(position: usize) -> usize {
    if position < PAIR_PREFIX || position > SUPPLEMENT[SUPPLEMENT.len() - 1] {
        return position;
    }
    if let Some(&index) = SUPPLEMENT.get(position - PAIR_PREFIX) {
        return index;
    }
    SUPPLEMENT
        .binary_search(&position)
        .map_or(position, |slot| PAIR_PREFIX + slot)
}

// We count the settings actually consumed by emission independently of the
// generator's stride; one bit per full tuple detects repeats even in a full sweep.
struct Coverage {
    seen: Vec<u64>,       // One bit per full tuple in 0..CASES; panics on any duplicate.
    pairs: [[u64; 9]; 9], // Pairwise setting bitsets across the 9 dimensions (max 6*6 = 36 bits).
    triples: [[u64; 4]; 84], // 84 choices of three positions, each with at most 6^3 = 216 bits.
}

impl Coverage {
    fn new() -> Self {
        Self {
            seen: vec![0; CASES.div_ceil(64)],
            pairs: [[0; 9]; 9],
            triples: [[0; 4]; 84],
        }
    }

    fn record(&mut self, case: &Case) {
        let mut settings = [0; 9];
        settings[..6].copy_from_slice(&case.operators);
        settings[6] = usize::from(case.scale_by_five);
        settings[7] = case.branch;
        settings[8] = case.demand;
        let mut key = 0;
        let mut triple = 0;
        for (position, radix) in [6, 6, 6, 6, 6, 6, 2, 4, 4].into_iter().enumerate() {
            let value = settings[position];
            assert!(value < radix, "invalid matrix setting");
            key = key * radix + value;
            for (prior, &other) in settings[..position].iter().enumerate() {
                self.pairs[position][prior] |= 1 << (6 * value + other);
                for &earlier in &settings[..prior] {
                    let bit = (6 * value + other) * 6 + earlier;
                    self.triples[triple][bit / 64] |= 1 << (bit % 64);
                    triple += 1;
                }
            }
        }
        let mask = 1 << (key % 64);
        let word = &mut self.seen[key / 64];
        assert_eq!(*word & mask, 0, "duplicate matrix case");
        *word |= mask;
    }

    fn triple_count(&self) -> u32 {
        self.triples
            .iter()
            .flatten()
            .map(|bits| bits.count_ones())
            .sum()
    }

    fn pair_count(&self) -> u32 {
        self.pairs
            .iter()
            .flatten()
            .map(|bits| bits.count_ones())
            .sum()
    }
}

#[test]
fn qualification_covers_each_pair_of_matrix_settings() {
    let mut coverage = Coverage::new();
    for index in 0..846 {
        coverage.record(&Case::new(index));
    }
    assert_eq!(coverage.pair_count(), 931);
    coverage.record(&Case::new(846));
    assert_eq!(coverage.pair_count(), 932);
    assert!(std::panic::catch_unwind(move || coverage.record(&Case::new(0))).is_err());
}

#[test]
fn supplement_covers_all_triples_without_repeating_cases() {
    assert!(SUPPLEMENT.is_sorted());
    assert!(SUPPLEMENT[0] >= PAIR_PREFIX + SUPPLEMENT.len());
    for position in 0..=SUPPLEMENT[SUPPLEMENT.len() - 1] {
        assert_eq!(case_index(case_index(position)), position);
    }
    let mut coverage = Coverage::new();
    for index in 0..PAIR_PREFIX {
        coverage.record(&Case::new(index));
    }
    assert_eq!(coverage.triple_count(), 10_349);
    for position in PAIR_PREFIX..PAIR_PREFIX + SUPPLEMENT.len() {
        coverage.record(&Case::new(case_index(position)));
    }
    assert_eq!(coverage.triple_count(), 10_904);
}

pub(super) fn generate(
    target: NativeTarget,
    count: usize,
    mut visit: impl FnMut(usize, String),
) -> (u32, u32) {
    assert!((1..=CASES).contains(&count));
    let environment = baseline_target_register_environment(target).unwrap();
    let rows = EmitRows::resolve(
        &environment,
        &environment.selected_keys(),
        target.architecture,
    )
    .unwrap();
    let model = TargetCostModel::for_architecture(target.architecture);
    let mut scratch = RegionScratch::new(REGISTERS);
    let mut temporaries = Vec::new();
    let mut region = Vec::with_capacity(13);
    let mut coverage = Coverage::new();
    for position in 0..count {
        let index = case_index(position);
        region.clear();
        temporaries.clear();
        let case = Case::new(index);
        coverage.record(&case);
        let outputs = case.emit(&rows, &mut region);
        check(index, &case, &environment, &rows, &region, &outputs);
        let mut uses = [0; REGISTERS];
        for instruction in &region {
            for source in instruction.operands.split_last().unwrap().1 {
                uses[source.virtual_register.0 as usize] += 1;
            }
        }
        for &output in &outputs {
            uses[output] += 1;
        }
        let mut capture = byte_capture::Capture::default();
        let mut next_instruction = region.len() as u32;
        let mut next_register = INPUTS as u32 + next_instruction;
        let proposal = scratch.optimize_pure_region(
            &region,
            RegionContext {
                known_flags: None,
                virtual_register_capacity: REGISTERS,
                total_uses: &uses,
                known_consts: &[None; REGISTERS],
                entry_ranges: &[None; REGISTERS],
                entry_range_lanes: None,
                is_vec128: &[false; REGISTERS],
                banks: &[Some(crate::aegraph::RegFileClass::Gpr); REGISTERS],
                features: selected_instruction_analyses::AvailableFeatures::Aarch64(
                    target::Aarch64FeatureSet::BASELINE_AARCH64,
                ),
                emit_rows: &rows,
                model: &model,
                gpr64_class: rows.mat_row.operands[0].class,
            },
            (&mut next_instruction, &mut next_register),
            &mut temporaries,
            Some(&mut capture),
        );
        let rewrite = proposal
            .as_ref()
            .map(|(instructions, _)| instructions.as_slice());
        if let Some(retained) = rewrite {
            check(index, &case, &environment, &rows, retained, &outputs);
        }
        visit(position, capture.row(target.architecture, &region, rewrite));
    }
    (coverage.pair_count(), coverage.triple_count())
}
