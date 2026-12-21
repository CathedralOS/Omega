// We measure the real machine-code encoding length (in bytes) of a single
// `ENode`, `SelectedInstruction`, or instruction sequence for x86-64 and
// AArch64. `Encoding` assigns each distinct virtual register a fresh low
// physical register from its bank (`rax`/`rcx`/`rdx`/`rbx` or `xmm0`..`xmm3`
// on x86-64; `x0`..`x3` or `q0`..`q3` on AArch64) while preserving repeated
// source operands so alias-sensitive encodings pick the right form, looks up
// the unique baseline alternative in the ISA machine-effect catalog
// (`baseline_key`), and invokes the real ISA encoder to get the exact byte count.

// These counts reflect a fixed low-register binding before register allocation:
// we deliberately do not model post-allocation coalescing, REX-requiring high
// registers, spills, or opt-in `OptimizationSelected` alternatives (such as
// x86 `xor`-zeroing, which clobbers RFLAGS). Any unsupported architecture,
// barrier/memory form, tied operand, or ambiguous alternative returns `None`
// rather than guessing a byte length.

// Exhaustive roster and shifted-register encoder audits live in the test-only
// `catalog` submodule (`catalog.rs` and `catalog/shifted.rs`).

use super::*;
use register_environment::baseline_target_register_environment;
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instruction_analyses::machine_effects::{
    machine_semantic_kind, prepared_machine_effect_catalog,
};
use selected_instructions::{
    MachineAlternativeApplicability, MachineAlternativeKey, MachineBarrier,
    MachineEffectDeclaration, MachineMemoryEffect,
};
use target::NativeTarget;

// A row's price depends on its complete instruction kind (including immediates),
// constraint and low-register binding. The binding uses the operand class and
// the first position of the same virtual register. Validate every row before
// sharing a price, even if its kind and operand count have already occurred.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Encoding {
    architecture: Architecture,
    kind: SelectedInstructionKind,
    constraint: register_model::RegisterConstraintKey,
    bindings: [Option<(RegisterClassId, u8)>; 4],
}

impl Encoding {
    fn of(architecture: Architecture, instruction: &SelectedInstruction) -> Option<Self> {
        let operands = &instruction.operands;
        if operands.len() > 4 {
            return None;
        }
        let (result, inputs) = operands.split_last()?;
        if result.access != RegisterOperandAccess::Def
            || inputs.iter().any(|input| {
                input.access != RegisterOperandAccess::Use
                    || input.virtual_register == result.virtual_register
            })
            || operands.iter().enumerate().any(|(index, operand)| {
                usize::from(operand.operand) != index
                    || operand.fixed_view.is_some()
                    || operand.tied_to.is_some()
            })
        {
            return None;
        }
        let mut bindings = [None; 4];
        for (index, operand) in operands.iter().enumerate() {
            let slot = operands[..index]
                .iter()
                .position(|earlier| earlier.virtual_register == operand.virtual_register)
                .unwrap_or(index);
            bindings[index] = Some((operand.class, slot as u8));
        }
        Some(Self {
            architecture,
            kind: instruction.kind,
            constraint: instruction.constraint,
            bindings,
        })
    }

    fn bytes(&self) -> Option<u32> {
        // Pure DAG rows have no ABI operands. Use the same baseline environment
        // on every host, including when comparing two targets in one process.
        let (target, names, vector_names) = match self.architecture {
            Architecture::X86_64 => (
                NativeTarget::linux_x64(),
                ["rax", "rcx", "rdx", "rbx"],
                ["xmm0", "xmm1", "xmm2", "xmm3"],
            ),
            Architecture::Aarch64 => (
                NativeTarget::linux_arm64(),
                ["x0", "x1", "x2", "x3"],
                ["q0", "q1", "q2", "q3"],
            ),
            Architecture::Alpha
            | Architecture::Riscv64
            | Architecture::Wasm32
            | Architecture::Wasm64 => return None,
        };
        let environment = baseline_target_register_environment(target).ok()?;
        let physical = environment.physical();
        let mut views = [RegisterViewId(0); 4];
        let mut count = 0;
        for (index, (class, position)) in self.bindings.into_iter().flatten().enumerate() {
            let slot = usize::from(position);
            let class = physical.model().class(class)?;
            let view = [names[slot], vector_names[slot]]
                .into_iter()
                .find_map(|name| {
                    let view = physical.model().view_named(name)?.id;
                    class.views.contains(&view).then_some(view)
                })?;
            views[index] = view;
            count = index + 1;
        }

        // Read the baseline alternative from the ISA catalog. In particular,
        // x86 subtraction and multiplication have distinct alias partitions.
        // An optimization-selected alternative needs separate evidence.
        let effects = prepared_machine_effect_catalog(target, environment.constraints()).ok()?;
        let declaration = effects
            .catalog()
            .declaration_by_semantic(machine_semantic_kind(self.kind))?;
        if declaration.constraint != self.constraint
            || declaration.barrier != MachineBarrier::None
            || declaration.memory != MachineMemoryEffect::NoneV1
        {
            return None;
        }
        let views = &views[..count];
        let key = baseline_key(declaration, physical, views)?;
        let length = match self.architecture {
            Architecture::X86_64 => {
                isa_x86_64::encode_x86_64_selected_form(physical, self.kind, key, views)
                    .ok()?
                    .bytes()
                    .len()
            }
            Architecture::Aarch64 => {
                isa_aarch64::encode_aarch64_selected_form(physical, self.kind, key, views)
                    .ok()?
                    .bytes()
                    .len()
            }
            Architecture::Alpha
            | Architecture::Riscv64
            | Architecture::Wasm32
            | Architecture::Wasm64 => return None,
        };
        u32::try_from(length).ok()
    }
}

// The tree, placement repairs and final comparison often price the same
// forms. Keep a small rotating window on the stack for this region only.
// Eviction changes only how often we call the encoder.
#[derive(Default)]
pub(super) struct RegionPrices {
    entries: [Option<(Encoding, u32)>; 8],
    next: usize,
}

impl RegionPrices {
    fn price(&mut self, arch: Architecture, instruction: &SelectedInstruction) -> Option<u32> {
        let encoding = Encoding::of(arch, instruction)?;
        for (previous, bytes) in self.entries.iter().flatten() {
            if *previous == encoding {
                return Some(*bytes);
            }
        }
        let bytes = encoding.bytes()?;
        self.entries[self.next] = Some((encoding, bytes));
        self.next = (self.next + 1) % self.entries.len();
        Some(bytes)
    }

    /// A synthetic definition must be distinct from every source. Canonical
    /// child identities preserve repeated operands when selecting an alias form.
    pub(super) fn node_bytes(
        &mut self,
        graph: &AeGraph,
        rows: &EmitRows<'_>,
        node: ENode,
    ) -> Option<u32> {
        if matches!(node, ENode::External(_) | ENode::ExternalVec(_)) {
            return Some(0);
        }
        let row = rows.build_instruction(
            node,
            VirtualRegisterId(u32::MAX),
            SelectedInstructionId(0),
            SelectedInstructionProvenance::default(),
            |child| Some(VirtualRegisterId(graph.find_const(child).0)),
        )?;
        self.price(rows.arch, &row)
    }

    pub(super) fn sequence_bytes(
        &mut self,
        arch: Architecture,
        rows: &[SelectedInstruction],
    ) -> Option<u64> {
        rows.iter().try_fold(0u64, |total, row| {
            total.checked_add(u64::from(self.price(arch, row)?))
        })
    }
}

#[cfg(any(test, feature = "dag-bytes", feature = "dag-profile"))]
pub(super) fn node_bytes(graph: &AeGraph, rows: &EmitRows<'_>, node: ENode) -> Option<u32> {
    RegionPrices::default().node_bytes(graph, rows, node)
}

#[cfg(any(test, feature = "dag-bytes", feature = "dag-trial"))]
pub(super) fn sequence_bytes(arch: Architecture, rows: &[SelectedInstruction]) -> Option<u64> {
    RegionPrices::default().sequence_bytes(arch, rows)
}

#[cfg(any(test, feature = "dag-bytes"))]
pub(super) fn encoded_bytes(arch: Architecture, instruction: &SelectedInstruction) -> Option<u32> {
    Encoding::of(arch, instruction)?.bytes()
}

/// The pre-allocation model has no proof of dead flags or opt-in rules.
/// Resolve baseline alternatives from the actual register footprints. An
/// invalid predicate, ambiguity or missing alternative makes the row unpriced.
fn baseline_key(
    declaration: &MachineEffectDeclaration,
    physical: &ValidatedPhysicalRegisterModel,
    views: &[RegisterViewId],
) -> Option<MachineAlternativeKey> {
    use MachineAlternativeApplicability as Applies;
    let view = |index: u16| views.get(usize::from(index)).copied();
    let aliases = |left, right| Some(physical.model().aliases(view(left)?, view(right)?));
    let mut chosen = None;
    for alternative in declaration.alternatives.iter() {
        let applicable = match alternative.applicability {
            Applies::Always => true,
            Applies::ResultAliasesOperand { result, operand } => aliases(result, operand)?,
            Applies::ResultAliasesOperandAndDistinctFromOperand {
                result,
                aliased_operand,
                distinct_operand,
            } => {
                (
                    aliases(result, aliased_operand)?,
                    aliases(result, distinct_operand)?,
                ) == (true, false)
            }
            Applies::ResultAliasesOperands {
                result,
                left,
                right,
            } => (aliases(result, left)?, aliases(result, right)?) == (true, true),
            Applies::ResultDistinctFromOperands {
                result,
                left,
                right,
            } => (aliases(result, left)?, aliases(result, right)?) == (false, false),
            Applies::AtLeastOneOperandDoesNotAliasView {
                left,
                right,
                excluded_view,
            } => {
                physical.model().view(excluded_view)?;
                let operands = [view(left)?, view(right)?];
                operands
                    .into_iter()
                    .any(|operand| !physical.model().aliases(operand, excluded_view))
            }
            Applies::OptimizationSelected { .. } => false,
        };
        if applicable && chosen.replace(alternative.key).is_some() {
            return None;
        }
    }
    chosen
}

#[cfg(test)]
mod catalog;

#[cfg(test)]
mod tests {
    use super::*;

    pub(super) fn selected(target: NativeTarget, node: ENode) -> SelectedInstruction {
        let environment = baseline_target_register_environment(target).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            &environment.selected_keys(),
            target.architecture,
        )
        .unwrap();
        rows.build_instruction(
            node,
            VirtualRegisterId(3),
            SelectedInstructionId(0),
            SelectedInstructionProvenance::default(),
            |class| Some(VirtualRegisterId(class.0)),
        )
        .unwrap()
    }

    #[test]
    fn distinct_product_uses_move_and_imul_on_x86_and_one_word_on_arm() {
        for (target, expected) in [
            (NativeTarget::linux_x64(), 7),
            (NativeTarget::macos_arm64(), 4),
        ] {
            for right in [EClassId(0), EClassId(1)] {
                let product = selected(target, ENode::Mul(EClassId(0), right));
                assert_eq!(encoded_bytes(target.architecture, &product), Some(expected));
            }
        }
        let fused = selected(
            NativeTarget::macos_arm64(),
            ENode::Madd {
                lhs: EClassId(0),
                rhs: EClassId(1),
                addend: EClassId(2),
            },
        );
        assert_eq!(encoded_bytes(Architecture::Aarch64, &fused), Some(4));
        assert_eq!(encoded_bytes(Architecture::X86_64, &fused), None);
    }

    #[test]
    fn immediate_bits_change_the_measured_length() {
        for (target, small, large) in [
            (NativeTarget::linux_x64(), 5, 10),
            (NativeTarget::linux_arm64(), 4, 12),
        ] {
            let measure =
                |value| encoded_bytes(target.architecture, &selected(target, ENode::Const(value)));
            assert_eq!(measure(0), Some(small));
            assert_eq!(measure(0x1234_0000_5678_9abc), Some(large));
        }
    }

    #[test]
    fn x86_move_price_is_the_shortest_lossless_immediate() {
        let target = NativeTarget::linux_x64();
        for bits in [
            0,
            0x7fff_ffff,
            0x8000_0000,
            0xffff_ffff,
            0x1_0000_0000,
            0xffff_ffff_7fff_ffff,
            0xffff_ffff_8000_0000,
            u64::MAX,
        ] {
            // Compare independent candidates at the fixed low-register binding.
            let low = bits & 0xffff_ffff;
            let extended = if low & 0x8000_0000 == 0 {
                low
            } else {
                low | 0xffff_ffff_0000_0000
            };
            let expected = [(low, 5), (extended, 7), (bits, 10)]
                .into_iter()
                .filter_map(|(written, price)| (written == bits).then_some(price))
                .min();
            let row = selected(target, ENode::Const(bits));
            assert_eq!(
                encoded_bytes(target.architecture, &row),
                expected,
                "{bits:#x}"
            );
        }
    }

    #[test]
    fn output_copy_prices_match_replay() {
        for (target, expected) in [
            (NativeTarget::linux_x64(), 3),
            (NativeTarget::linux_arm64(), 4),
        ] {
            let environment = baseline_target_register_environment(target).unwrap();
            let rows = EmitRows::resolve(
                &environment,
                &environment.selected_keys(),
                target.architecture,
            )
            .unwrap();
            let copy = rows.build_copy(
                VirtualRegisterId(0),
                VirtualRegisterId(1),
                SelectedInstructionId(0),
                SelectedInstructionProvenance::default(),
            );
            assert_eq!(encoded_bytes(target.architecture, &copy), Some(expected));
        }
    }

    #[test]
    fn unsupported_bindings_have_no_byte_count() {
        let target = NativeTarget::linux_x64();
        let mut product = selected(target, ENode::Mul(EClassId(0), EClassId(1)));
        assert_eq!(encoded_bytes(Architecture::Alpha, &product), None);
        assert_eq!(encoded_bytes(Architecture::Riscv64, &product), None);
        assert_eq!(encoded_bytes(Architecture::Wasm32, &product), None);
        product.operands[2].tied_to = Some(0);
        assert_eq!(encoded_bytes(target.architecture, &product), None);
    }

    #[test]
    fn region_prices_follow_the_encoder_across_aliases_immediates_and_eviction() {
        let mut prices = RegionPrices::default();
        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            let arch = target.architecture;
            let mut product = selected(target, ENode::Mul(EClassId(0), EClassId(1)));
            for source in [1, 0, 1] {
                product.operands[1].virtual_register = VirtualRegisterId(source);
                assert_eq!(prices.price(arch, &product), encoded_bytes(arch, &product));
            }
            product.operands[2].tied_to = Some(0);
            assert_eq!(prices.price(arch, &product), None);
            product.operands[2].tied_to = None;
            product.operands[2].virtual_register = VirtualRegisterId(0);
            assert_eq!(prices.price(arch, &product), None);

            for value in (0..16).map(|value| value << 32).chain([0, 1, u64::MAX]) {
                let literal = selected(target, ENode::Const(value));
                assert_eq!(prices.price(arch, &literal), encoded_bytes(arch, &literal));
            }
        }
    }

    #[test]
    fn packed_zero_uses_a_vector_register() {
        let packed = selected(NativeTarget::macos_arm64(), ENode::VecZero);
        assert_eq!(encoded_bytes(Architecture::Aarch64, &packed), Some(4));
    }
}
