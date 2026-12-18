// Support for `image`: verifies decoded x86-64 index producers for 4-byte
// biased-difference loads and 8-byte masked word-array loads.
#[path = "index/address.rs"]
mod address;
#[path = "index/input.rs"]
mod input;
use super::consumers::stack_slot;
use iced_x86::{
    Code, FlowControl, Instruction, InstructionInfoFactory, OpAccess, OpKind, Register,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::aegraph::byte_site_replay) enum Inputs {
    Joined { fallback: u32, lane: u8 }, // Guarded byte-or-fallback join on row `lane`
    Row { lane: u8 },                   // Direct adjacent-row byte pair on `lane`
    // Each bit in `terms` names one scalar formal in a sum without repeated terms.
    Loop { scalars: u8, terms: u8 },
}

#[cfg(test)]
fn direct_prefix(bytes: &[u8]) -> Vec<u8> {
    let mut code = vec![
        0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x48, 0x83, 0xec, 24, 0x48,
        0x8b, 0x01, // data
        0x48, 0x8d, 0x0c, 0x3a, // rcx = base + width
        0x48, 0x89, 0xd6, // rsi = base
        0x48, 0x89, 0xc2,
    ]; // rdx = data
    code.extend_from_slice(bytes);
    code
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::aegraph::byte_site_replay) enum Update {
    Increment,
    Decrement,
}
impl Update {
    pub(in crate::aegraph::byte_site_replay) fn threshold(self, bits: u8) -> u8 {
        match self {
            Self::Increment => (1u8 << bits) - 1,
            Self::Decrement => 1,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::aegraph::byte_site_replay) enum Calculation {
    Bias {
        immediate: i64,
        parameter: Inputs,
    },
    Mask {
        bits: u8,
        offset: u64,
        end: u64,
        scalars: u8,
        update: Update,
    },
}

pub(super) struct Flow<'rows> {
    rows: &'rows [Instruction],
    invariants: Vec<(usize, address::State, address::State)>, // Cached `(header, seed, stable)` loop invariants
    differences: Vec<(usize, usize)>, // Sorted `(load_pos, sub_pos)` enforcing monotonic order
    joined: Vec<(usize, usize, usize)>, // Sorted `(sub_pos, constant_pos, byte_pos)` triples
    branches: Vec<(u64, usize)>,      // Sorted `(target_ip, branch_pos)` for reverse CFG lookup
}

impl<'rows> Flow<'rows> {
    pub(super) fn new(rows: &'rows [Instruction]) -> Self {
        let mut branches: Vec<_> = rows
            .iter()
            .enumerate()
            .filter(|(_, row)| {
                matches!(
                    row.flow_control(),
                    FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch
                )
            })
            .map(|(position, row)| (row.near_branch_target(), position))
            .collect();
        branches.sort_unstable();
        Self {
            rows,
            branches,
            invariants: Vec::new(),
            differences: Vec::new(),
            joined: Vec::new(),
        }
    }

    // The incoming fallthrough must be the only edge for adjacent pairs.
    fn prior(&self, position: usize) -> Instruction {
        assert!(
            self.branches
                .binary_search_by_key(&self.rows[position].ip(), |edge| edge.0)
                .is_err(),
            "branch into index calculation"
        );
        let preceding = self.rows[position - 1];
        assert_eq!(preceding.flow_control(), FlowControl::Next);
        assert!(!preceding.has_segment_prefix());
        preceding
    }

    fn bias(&mut self, position: usize, mut index: Register, expected: i64, parameter: Inputs) {
        let mut cursor = position;
        let mut extend = self.prior(cursor);
        if extend.code() == Code::Mov_r64_rm64 {
            // The only instruction between the spill and reload is the literal LEA.
            assert_eq!(extend.op0_register(), index);
            let slot = stack_slot(extend, Code::Mov_r64_rm64);
            let pointer = self.prior(cursor - 1);
            assert!(pointer.is_ip_rel_memory_operand() && pointer.code() == Code::Lea_r64_m);
            let spill = self.prior(cursor - 2);
            assert_eq!(
                stack_slot(spill, Code::Mov_rm64_r64),
                slot,
                "index spill slot"
            );
            index = spill.op1_register();
            cursor -= 3;
            extend = self.prior(cursor);
        } else if extend.is_ip_rel_memory_operand() {
            assert_eq!(extend.code(), Code::Lea_r64_m);
            cursor -= 1;
            extend = self.prior(cursor);
        }
        assert_eq!(extend.code(), Code::Movsxd_r64_rm32);
        assert_eq!(extend.op0_register(), index, "wrong sign-extended index");
        assert!(extend.op1_register().is_gpr32());
        let add = self.prior(cursor - 1);
        assert_eq!(add.code(), Code::Lea_r64_m);
        assert_eq!(add.op0_register(), extend.op1_register().full_register());
        assert_ne!(index, Register::RSP);
        assert_ne!(add.op0_register(), Register::RSP);
        assert!(add.memory_base().is_gpr64() && add.memory_index() == Register::None);
        assert_eq!(add.memory_displacement64() as i64, expected, "index bias");
        let source = self.difference(cursor - 2, add.memory_base(), parameter);
        let order = self
            .differences
            .partition_point(|&(load, _)| load < position);
        if order > 0 {
            assert!(
                self.differences[order - 1].1 < source,
                "reused or reordered difference before {position}"
            );
        }
        if let Some(&(_, next)) = self.differences.get(order) {
            assert!(
                source < next,
                "reused or reordered difference after {position}"
            );
        }
        self.differences.insert(order, (position, source));
    }

    // Walk every predecessor until the first write to any alias. Require
    // a single reaching definition and refuse unmodeled call boundaries.
    fn mask(
        &self,
        position: usize,
        index: Register,
        bits: u8,
        field: std::ops::Range<u64>,
        scalars: u8,
        update: Update,
    ) {
        let mut pending = vec![position];
        let mut visited = vec![false; self.rows.len()];
        let mut factory = InstructionInfoFactory::new();
        let mut writer = None;
        while let Some(cursor) = pending.pop() {
            if std::mem::replace(&mut visited[cursor], true) {
                continue;
            }
            let destination = self.rows[cursor].ip();
            let start = self.branches.partition_point(|edge| edge.0 < destination);
            let limit = self.branches.partition_point(|edge| edge.0 <= destination);
            if cursor > 0 {
                assert!(
                    !matches!(
                        self.rows[cursor - 1].flow_control(),
                        FlowControl::Call | FlowControl::IndirectCall
                    ),
                    "call before masked index"
                );
            }
            let previous = cursor.checked_sub(1).filter(|&before| {
                matches!(
                    self.rows[before].flow_control(),
                    FlowControl::Next | FlowControl::ConditionalBranch
                )
            });
            assert!(
                previous.is_some() || limit > start,
                "missing mask definition"
            );
            for before in previous
                .into_iter()
                .chain(self.branches[start..limit].iter().map(|edge| edge.1))
            {
                let row = self.rows[before];
                let writes = factory.info(&row).used_registers().iter().any(|usage| {
                    usage.register().full_register() == index
                        && !matches!(usage.access(), OpAccess::Read | OpAccess::CondRead)
                });
                if !writes {
                    pending.push(before);
                    continue;
                }
                assert_eq!(*writer.get_or_insert(before), before, "ambiguous mask");
                assert_eq!(row.code(), Code::And_rm32_imm8);
                assert_eq!(row.op0_kind(), OpKind::Register);
                assert_eq!(row.op0_register().full_register(), index);
                assert_eq!(
                    row.immediate8to32() as u32,
                    (1u32 << bits) - 1,
                    "index mask"
                );
                let read = self.prior(before);
                assert_eq!(read.code(), Code::Mov_r64_rm64);
                assert_eq!(read.op0_register(), index);
                assert!(read.memory_base().is_gpr64() && read.memory_index().is_gpr64());
                assert_eq!(read.memory_index_scale(), 8);
                assert_eq!(read.memory_displacement64(), field.start);
            }
        }
        self.masked_address(
            writer.expect("no reaching index mask") - 1,
            scalars,
            update,
            field.end,
        );
    }

    pub(super) fn check(&mut self, end: u64, calculation: Calculation) {
        let position = self
            .rows
            .binary_search_by_key(&end, Instruction::next_ip)
            .unwrap();
        self.prior(position);
        let index = self.rows[position].memory_index();
        match calculation {
            Calculation::Bias {
                immediate,
                parameter,
            } => self.bias(position, index, immediate, parameter),
            Calculation::Mask {
                bits,
                offset,
                end,
                scalars,
                update,
            } => self.mask(position, index, bits, offset..end, scalars, update),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use iced_x86::{Decoder, DecoderOptions};

    fn verify(bytes: &[u8], calculation: Calculation, changes: &[(usize, u8)]) {
        let check = |code: &[u8]| {
            let prefixed;
            let code = if matches!(calculation, Calculation::Bias { .. }) {
                prefixed = direct_prefix(code);
                &prefixed[..]
            } else {
                prefixed = [&direct_prefix(&[])[..14], code].concat();
                &prefixed[..]
            };
            let instructions = [code, &[0xc3]].concat();
            let rows: Vec<_> = Decoder::new(64, &instructions, DecoderOptions::NONE)
                .into_iter()
                .collect();
            Flow::new(&rows).check(code.len() as u64, calculation);
        };
        check(bytes);
        for &(position, replacement) in changes {
            let mut changed = bytes.to_vec();
            changed[position] = replacement;
            assert!(
                std::panic::catch_unwind(|| check(&changed)).is_err(),
                "accepted mutation at {position}"
            );
        }
    }

    #[test]
    fn byte_index_matches_signed_bias_across_spill() {
        verify(
            &[
                0x0f, 0xb6, 0x1c, 0x32, // movzx ebx,[rdx+rsi]
                0x0f, 0xb6, 0x04, 0x0a, // movzx eax,[rdx+rcx]
                0x48, 0x29, 0xd8, // sub rax,rbx
                0x48, 0x8d, 0x40, 3, // lea rax,[rax+3]
                0x48, 0x63, 0xc0, // movsxd rax,eax
                0x48, 0x89, 0x44, 0x24, 8, // spill
                0x48, 0x8d, 5, 0, 0, 0, 0, // literal
                0x48, 0x8b, 0x4c, 0x24, 8, // reload into rcx
                0x8b, 4, 0x88,
            ],
            Calculation::Bias {
                immediate: 3,
                parameter: Inputs::Row { lane: 0 },
            },
            &[
                (3, 0x0a),
                (7, 0x32),
                (7, 0x0b),
                (5, 0xbe),
                (9, 1),
                (10, 0xc0),
                (14, 4),
                (17, 0xc2),
                (20, 0x54),
                (34, 16),
                (37, 0x90),
            ],
        );
    }

    #[test]
    fn byte_masked_index_tracks_both_stack_sources() {
        let bytes = [
            0x48, 0x8b, 0x5c, 0x24, 88, // argument seven above a 24-byte frame
            0x48, 0x89, 0x7c, 0x24, 8, // save index
            0x48, 0x8b, 0x44, 0x24, 8, // reload index
            0x48, 0x8b, 0x44, 0xc3, 8, // read table word
            0x83, 0xe0, 31, 0x48, 0x83, 0xf8, 1, 0x73, 2, 0xeb, 9, // if nonzero
            0x48, 0x8d, 0x48, 0xff, 0x48, 0x89, 0x4c, 0xfb, 8, // decrement and store
            0x48, 0x8d, 0x0d, 0, 0, 0, 0, 0x48, 0x8b, 4, 0xc1,
        ];
        verify(
            &bytes,
            Calculation::Mask {
                bits: 5,
                offset: 8,
                end: 32,
                scalars: 7,
                update: Update::Decrement,
            },
            &[
                (4, 80),
                (7, 0x74),
                (14, 16),
                (18, 0xc2),
                (18, 0xcb),
                (26, 2),
                (27, 0x72),
                (30, 8),
                (34, 1),
                (37, 0x44),
                (38, 0xfa),
                (39, 16),
            ],
        );
    }

    #[test]
    fn byte_masked_array_excludes_overlapping_writes() {
        verify(
            &[
                0x49, 0x89, 0x50, 8, // qword immediately before [16,40)
                0x41, 0x88, 0x50, 40, // byte immediately after
                0x49, 0x8b, 0x44, 0xf8, 16, 0x83, 0xe0, 31, 0x48, 0x83, 0xf8, 31, 0x73, 9, 0x48,
                0x8d, 0x48, 1, 0x49, 0x89, 0x4c, 0xf8, 16, 0x48, 0x8d, 0x0d, 0, 0, 0, 0, 0x48,
                0x8b, 4, 0xc1,
            ],
            Calculation::Mask {
                bits: 5,
                offset: 16,
                end: 40,
                scalars: 4,
                update: Update::Increment,
            },
            &[(3, 9), (3, 16), (3, 24), (3, 39), (7, 16), (7, 39)],
        );
    }
    #[test]
    fn byte_masked_update_requires_a_fresh_read_after_store() {
        verify(
            &[
                0x49, 0x8b, 0x44, 0xf8, 8, 0x83, 0xe0, 31, // load and mask
                0x48, 0x83, 0xf8, 31, 0x73, 9, // skip at limit
                0x48, 0x8d, 0x48, 1, 0x49, 0x89, 0x4c, 0xf8, 8, 0x75,
                0xe7, // loop through the load
                0x48, 0x8d, 0x0d, 0, 0, 0, 0, 0x48, 0x8b, 4, 0xc1,
            ],
            Calculation::Mask {
                bits: 5,
                offset: 8,
                end: 32,
                scalars: 4,
                update: Update::Increment,
            },
            &[(24, 0xef), (24, 0xf5), (24, 0xf9)],
        );
    }
    #[test]
    fn byte_masked_index_requires_one_writer_across_both_paths() {
        verify(
            &[
                0x49, 0x8b, 0x44, 0xf8, 8, // mov rax,[r8+rdi*8+8]
                0x83, 0xe0, 31, // and eax,31
                0x74, 2, // skip xor on one path
                0x31, 0xc9, 0x48, 0x83, 0xf8, 31, 0x73, 9, // skip at limit
                0x48, 0x8d, 0x48, 1, 0x49, 0x89, 0x4c, 0xf8, 8, 0x48, 0x8d, 0x0d, 0, 0, 0, 0, 0x48,
                0x8b, 4, 0xc1,
            ],
            Calculation::Mask {
                bits: 5,
                offset: 8,
                end: 32,
                scalars: 4,
                update: Update::Increment,
            },
            &[
                (3, 0xf9),
                (3, 0xf0),
                (3, 0xb8),
                (4, 16),
                (7, 63),
                (11, 0xc0),
                (15, 30),
                (16, 0x72),
                (17, 4),
                (21, 2),
                (25, 0xf0),
                (37, 0xd1),
            ],
        );
    }
}
