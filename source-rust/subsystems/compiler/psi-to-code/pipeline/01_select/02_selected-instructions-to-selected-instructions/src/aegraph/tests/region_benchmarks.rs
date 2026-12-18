// Micro-benchmarks and paired boundary tests for `aegraph` region separators,
// keeping fixture construction and invariant verification outside timed loops.
use super::*;
use register_environment::baseline_target_register_environment;
use selected_instructions::SelectedInstructionKind::*;
use target::NativeTarget;

struct Fixture<'env> {
    environment: &'env ValidatedTargetRegisterEnvironment,
    keys: SelectedConstraintKeys,
    instructions: Vec<SelectedInstruction>,
}

impl Fixture<'_> {
    fn append(
        &mut self,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        inputs: &[u32],
    ) -> u32 {
        let position = self.instructions.len() as u32;
        let result = PARAMETERS + position;
        let row = self.environment.constraint(key).unwrap();
        let mut registers: Vec<_> = inputs.iter().copied().map(VirtualRegisterId).collect();
        registers.push(VirtualRegisterId(result));
        assert_eq!(row.operands.len(), registers.len());
        self.instructions.push(SelectedInstruction {
            id: SelectedInstructionId(position),
            kind,
            constraint: key,
            operands: make_operands(row, &registers),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        });
        result
    }

    fn load(&mut self, base: u32) -> u32 {
        self.append(
            Load64 { byte_offset: 0 },
            self.keys.load64.unwrap(),
            &[base],
        )
    }

    fn add(&mut self, left: u32, right: u32) -> u32 {
        self.append(WrappingAddI64, self.keys.add_i64, &[left, right])
    }

    fn scale(&mut self, index: u32) -> u32 {
        self.append(
            ShiftLeftI64Immediate { shift: 2 },
            self.keys.extend_integer_word,
            &[index],
        )
    }

    fn xor(&mut self, left: u32, right: u32) -> u32 {
        self.append(BitwiseXorI64, self.keys.subtract_i64, &[left, right])
    }
}

#[derive(Clone, Copy, Debug)]
enum Shape {
    Copies,
    Shift,
    Indexed,
    Mix { groups: usize },
    Immediate,
}

const SHAPES: &[Shape] = &[
    Shape::Copies,
    Shape::Shift,
    Shape::Indexed,
    Shape::Mix { groups: 1 },
    Shape::Mix { groups: 16 },
    Shape::Immediate,
];

impl Shape {
    fn separator(self, body: &mut Fixture<'_>) -> u32 {
        match self {
            Self::Copies | Self::Shift | Self::Indexed => body.load(ADDRESS),
            Self::Mix { .. } => {
                let address = body.append(
                    AddressOffset { byte_offset: 8 },
                    body.keys.address_offset.unwrap(),
                    &[ADDRESS],
                );
                body.load(address)
            }
            Self::Immediate => body.append(
                BitwiseXorI64Immediate { mask: 0xff },
                body.keys.extend_integer_word,
                &[RIGHT],
            ),
        }
    }
}

fn shapes(target: NativeTarget) -> impl Iterator<Item = Shape> {
    SHAPES.iter().copied().filter(move |shape| {
        !matches!(shape, Shape::Immediate) || target.architecture == Architecture::Aarch64
    })
}

const PARAMETERS: u32 = 3;
const LEFT: u32 = 0;
const RIGHT: u32 = 1;
const ADDRESS: u32 = 2;

fn fixture(
    target: NativeTarget,
    shape: Shape,
    separated: bool,
) -> (
    SelectedFunction,
    ValidatedTargetRegisterEnvironment,
    SelectedConstraintKeys,
    RegisterClassId,
) {
    let environment = baseline_target_register_environment(target).unwrap();
    let mut body = Fixture {
        keys: environment.selected_keys(),
        environment: &environment,
        instructions: Vec::new(),
    };
    // Only move the independent separator. Both inputs compute the same
    // return value and keep the separator's result live.
    let early = (!separated).then(|| shape.separator(&mut body));
    let producer = match shape {
        Shape::Shift => body.scale(LEFT),
        Shape::Indexed => body.append(
            MaterializeI64 {
                value: IntegerValue::Unsigned(8),
            },
            body.keys.materialize_i64,
            &[],
        ),
        Shape::Copies => body.append(CopyI64, body.keys.copy_i64, &[LEFT]),
        Shape::Mix { .. } | Shape::Immediate => body.add(LEFT, RIGHT),
    };
    let mut result = early.unwrap_or_else(|| shape.separator(&mut body));
    match shape {
        Shape::Shift => result = body.add(result, producer),
        Shape::Indexed => {
            // The compiler frequently passes a product to excluded address
            // and load instructions. Both address users must keep the index.
            let index = body.append(
                WrappingMultiplyI64,
                body.keys.multiply_i64,
                &[LEFT, producer],
            );
            let mut load = |base| {
                body.append(
                    LoadIndexed {
                        byte_offset: 0,
                        byte_size: 8,
                        scale: 1,
                        signed: false,
                    },
                    body.keys.load_indexed.unwrap(),
                    &[base, index],
                )
            };
            let first = load(result);
            let second = load(RIGHT);
            result = body.xor(first, second);
        }
        Shape::Copies => {
            let copied = body.append(CopyI64, body.keys.copy_i64, &[producer]);
            result = body.xor(result, copied);
        }
        Shape::Mix { .. } | Shape::Immediate => {
            // Prism has sums feeding six consumers across AddressOffset
            // or an immediate XOR. Grow the tail with fresh sums.
            let groups = if let Shape::Mix { groups } = shape {
                groups
            } else {
                1
            };
            let mut sum = producer;
            for group in 0..groups {
                if group != 0 {
                    sum = body.add(result, LEFT);
                }
                for _ in 0..3 {
                    result = body.add(result, sum);
                    result = body.xor(result, sum);
                }
            }
        }
    }
    super::tests::build_single_block_fn(
        target,
        PARAMETERS,
        body.instructions.len() as u32,
        body.instructions,
        VirtualRegisterId(result),
    )
}

#[test]
fn paired_inputs_preserve_the_separator_and_pass_verification() {
    fn separators(function: &SelectedFunction) -> Vec<SelectedInstruction> {
        function.blocks[0]
            .instructions
            .iter()
            .filter(|instruction| {
                matches!(
                    instruction.kind,
                    Load64 { .. }
                        | LoadIndexed { .. }
                        | AddressOffset { .. }
                        | BitwiseXorI64Immediate { .. }
                )
            })
            .cloned()
            .collect()
    }
    for target in [NativeTarget::windows_x64(), NativeTarget::macos_arm64()] {
        for shape in shapes(target) {
            for separated in [false, true] {
                let (mut function, environment, keys, class) = fixture(target, shape, separated);
                selected_instructions::verify_selected_function_invariants(&function).unwrap();
                let original = separators(&function);
                optimize_function_aegraph(&mut function, &environment, &keys, class, None);
                selected_instructions::verify_selected_function_invariants(&function).unwrap();
                assert_eq!(separators(&function), original);
                let count = function.blocks[0].instructions.len();
                let extra = usize::from(separated && !cfg!(feature = "region-lookback"));
                match shape {
                    Shape::Shift | Shape::Copies => assert_eq!(count, 2 + extra),
                    Shape::Indexed => assert_eq!(count, 5 + extra),
                    Shape::Mix { .. } | Shape::Immediate => {}
                }
            }
        }
    }
}

#[test]
fn a_use_beyond_the_consumer_region_keeps_the_shared_definition() {
    for target in [NativeTarget::windows_x64(), NativeTarget::macos_arm64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        let mut body = Fixture {
            environment: &environment,
            keys: environment.selected_keys(),
            instructions: Vec::new(),
        };
        let offset = body.scale(LEFT);
        let first = body.load(ADDRESS);
        let sum = body.add(first, offset);
        let second = body.load(RIGHT);
        let end = body.add(second, offset);
        let result = body.xor(sum, end);
        let (mut function, environment, keys, class) = super::tests::build_single_block_fn(
            target,
            PARAMETERS,
            body.instructions.len() as u32,
            body.instructions,
            VirtualRegisterId(result),
        );
        let original = function.blocks[0].instructions.clone();
        optimize_function_aegraph(&mut function, &environment, &keys, class, None);
        selected_instructions::verify_selected_function_invariants(&function).unwrap();
        // Both consumers keep reading the same definition across the loads.
        // x86 can replace the untied shift with one four-byte multiply.
        let selected = &function.blocks[0].instructions;
        assert_eq!(&selected[1..], &original[1..]);
        assert_eq!(selected[0].operands, original[0].operands);
        assert_eq!(selected[0].provenance, original[0].provenance);
        let expected = match target.architecture {
            Architecture::X86_64 => WrappingMultiplyI64Immediate { immediate: 4 },
            Architecture::Aarch64
            | Architecture::Alpha
            | Architecture::Riscv64
            | Architecture::Wasm32
            | Architecture::Wasm64 => original[0].kind,
        };
        assert_eq!(selected[0].kind, expected);
    }
}

#[cfg(not(feature = "dag-profile"))]
#[test]
fn time_region_boundaries() {
    use std::hint::black_box;
    use std::time::Instant;
    // Exercise the timing path in ordinary tests with one input per sample.
    const BATCH: usize = if cfg!(debug_assertions) { 1 } else { 256 };
    for target in [NativeTarget::windows_x64(), NativeTarget::macos_arm64()] {
        for shape in shapes(target) {
            for separated in [false, true] {
                let (input, environment, keys, class) = fixture(target, shape, separated);
                let mut output = input.clone();
                let optimize = |function: &mut SelectedFunction| {
                    optimize_function_aegraph(function, &environment, &keys, class, None)
                };
                optimize(&mut output);
                selected_instructions::verify_selected_function_invariants(&output).unwrap();
                let mut samples = [0u128; 11];
                for sample in &mut samples {
                    let mut batch = vec![input.clone(); BATCH];
                    let start = Instant::now();
                    for function in &mut batch {
                        black_box(optimize(black_box(function)));
                    }
                    *sample = start.elapsed().as_nanos() / BATCH as u128;
                    black_box(&batch);
                }
                samples.sort_unstable();
                eprintln!(
                    "{:?} {shape:?} separated={separated} instructions={}->{} median_ns={} range_ns={}..{}",
                    target.architecture,
                    input.blocks[0].instructions.len(),
                    output.blocks[0].instructions.len(),
                    samples[5],
                    samples[0],
                    samples[10]
                );
            }
        }
    }
}
