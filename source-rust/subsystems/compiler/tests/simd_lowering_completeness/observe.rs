use selected_instructions::{
    SelectedFunction, SelectedInstructionKind as Kind, SelectedInstructionPlan,
    terminator_successors,
};
use semantic_vocabulary::MachineId;

use crate::probes::Probe;

#[derive(Default, Debug)]
pub struct Evidence {
    cycle: bool,
    compute: [usize; 3],
    load: usize,
    store: usize,
    scalar_loads: usize,
    scalar_stores: usize,
}

fn cyclic(function: &SelectedFunction) -> bool {
    // Topological elimination is insensitive to block order and counts a self edge.
    let mut incoming = vec![0usize; function.blocks.len()];
    let successors = function
        .blocks
        .iter()
        .map(|block| {
            terminator_successors(&block.terminator)
                .into_iter()
                .map(|edge| {
                    let index = function
                        .block_index(edge.block)
                        .expect("missing selected successor");
                    incoming[index] += 1;
                    index
                })
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let mut ready = incoming
        .iter()
        .enumerate()
        .filter_map(|(index, &count)| (count == 0).then_some(index))
        .collect::<Vec<_>>();
    while let Some(index) = ready.pop() {
        for &next in &successors[index] {
            incoming[next] -= 1;
            if incoming[next] == 0 {
                ready.push(next);
            }
        }
    }
    incoming.iter().any(|&count| count != 0)
}

// Slicing and joining halves are real operations only for these probes.
// In other bodies they are often scaffolding around a narrow fallback.
fn halves(name: &str) -> bool {
    matches!(
        name,
        "low" | "high" | "from_halves" | "low_lane" | "high_lane" | "concat_pair"
    ) || name.starts_with("join_")
}

impl Evidence {
    pub fn visit(
        &mut self,
        plan: &SelectedInstructionPlan,
        machine: MachineId,
        path: &mut Vec<MachineId>,
        widths: &[u16],
        probe: &Probe,
    ) {
        if path.contains(&machine) {
            self.cycle = true;
            return;
        }
        path.push(machine);
        let function = plan.function(machine).expect("missing selected callee");
        self.cycle |= cyclic(function);
        for row in function.instructions_and_terminators() {
            let kind = row.kind;
            if let Some(target) = kind.call_target() {
                self.visit(
                    plan,
                    target.machine().expect("indirect SIMD call"),
                    path,
                    widths,
                    probe,
                );
                continue;
            }
            let scalar_access = kind
                .pointer_access()
                .map(|(store, _, bytes)| (store, bytes))
                .or_else(|| {
                    kind.direct_frame_access()
                        .map(|(_, store, _, bytes)| (store, bytes))
                })
                .or_else(|| {
                    kind.indexed_memory()
                        .map(|access| (access.is_store(), usize::from(access.byte_size)))
                });
            // A narrow SIMD input, broadcast or scalar reduction result can
            // legitimately have fewer than 16 bytes.
            let packed_input = matches!(
                kind,
                Kind::PackedLoad64ZeroExtend { .. } | Kind::PackedBroadcastLoad64To256 { .. }
            );
            let packed_result = (probe.name.starts_with("reduce_") || probe.name == "to_f16x8")
                && matches!(
                    kind,
                    Kind::PackedStore32 { .. }
                        | Kind::PackedStore64 { .. }
                        | Kind::PackedLoad32ZeroExtend { .. }
                );
            if let Some((store, _)) =
                scalar_access.filter(|(_, bytes)| *bytes <= 8 && !packed_input && !packed_result)
            {
                if store {
                    self.scalar_stores += 1
                } else {
                    self.scalar_loads += 1
                }
            }
            let width = row
                .operands
                .iter()
                .map(|operand| widths[usize::from(operand.class.0)])
                .max()
                .unwrap_or_default();
            self.record(kind, width, probe);
        }
        path.pop();
    }

    fn record(&mut self, kind: Kind, width: u16, probe: &Probe) {
        use Kind::*;
        let load = matches!(
            kind,
            PackedLoad128 { .. }
                | PackedLoad128Pair { .. }
                | PackedLoad256 { .. }
                | PackedLoad512 { .. }
                | PackedLoadInteger512 { .. }
                | PackedLoad128Indexed { .. }
                | PackedLoad256Indexed { .. }
                | PackedLoad128Frame { .. }
                | PackedLoad128FramePair { .. }
                | PackedLoad64ZeroExtend { .. }
        );
        let store = matches!(
            kind,
            PackedStore128 { .. }
                | PackedStore128Streaming { .. }
                | PackedStore128Pair { .. }
                | PackedStore256 { .. }
                | PackedStore512 { .. }
                | PackedStoreInteger512 { .. }
                | PackedStore128Indexed { .. }
                | PackedStore256Indexed { .. }
                | PackedStore128Frame { .. }
                | PackedStore128FramePair { .. }
                | PackedStore64 { .. }
        );
        let width = match kind {
            CountOnesU32 | CountOnesU64 | Sse42CountOnesU32 | Sse42CountOnesU64
                if probe.module == "bit_manipulation" =>
            {
                128
            }
            PackedUsdotAddU8I8x16ToI32x4
            | PackedAesEncryptRound
            | PackedAesEncryptLastRound
            | PackedAesDecryptRound
            | PackedAesDecryptLastRound
            | PackedSha256Message1
            | PackedSha256Message2
            | PackedSha256Rounds2 => 128,
            PackedLoad64ZeroExtend { .. } | PackedStore64 { .. }
                if probe.width != 64
                    && !matches!(probe.name.as_str(), "load_low4" | "store_low4") =>
            {
                return;
            }
            ScalarFloatBinaryReg { .. }
            | ScalarFloatUnaryReg { .. }
            | ScalarFloatCompareReg { .. }
            | ScalarFloatCompareFlags { .. }
            | CopyFloat64
            | Float64ToVector128
            | Vector128ToFloat64
            | MaterializeScalarFloatImmediate { .. }
            | Float32ToBits
            | Float64ToBits
            | BitsToFloat32
            | BitsToFloat64
            | LoadFloat64Frame { .. }
            | StoreFloat64Frame { .. } => return,
            PackedAddF32x16 | PackedMulF32x16 | PackedFmaF32x16 | PackedUsdotAddU8I8x64ToI32x16 => {
                512
            }
            PackedExtract256Of512Reg { .. }
            | PackedInsertHigh256Of512Reg
            | PackedExtractLow128Of256Reg
            | PackedExtractHigh128Of256Reg
            | PackedInsertHigh128Of256Reg
                if !halves(&probe.name) =>
            {
                return;
            }
            PackedFromGpr64Pair if probe.name == "from_u64_pair" => width,
            PackedToGpr64 | PackedHighToGpr64
                if matches!(probe.name.as_str(), "low_u64" | "high_u64") =>
            {
                width
            }
            PackedCopy128Reg
            | PackedCopy256Reg
            | PackedCopy512Reg
            | PackedMaterializeZero
            | PackedMaterializeZero256
            | PackedMaterializeZero512
            | PackedSseMaterializeZero
            | PackedFromGpr64ZeroExtend
            | PackedFromGpr64Pair
            | PackedToGpr64
            | PackedHighToGpr64
            | PackedLoad32ZeroExtend { .. }
            | PackedStore32 { .. }
            | PackedLoad32ZeroExtendIndexed
            | PackedLoad32ScaledIndexed { .. }
            | PackedStore32Indexed
            | PackedLoad64ZeroExtendIndexed { .. }
            | PackedStore64Indexed { .. } => return,
            _ if matches!(kind, selected_instructions::dedicated_selected_forms!()) => width,
            _ => return,
        };
        let index = match width {
            128 => 0,
            256 => 1,
            512 => 2,
            _ => return,
        };
        if load {
            self.load = self.load.max(usize::from(width));
        } else if store {
            self.store = self.store.max(usize::from(width));
        } else {
            self.compute[index] += 1;
        }
    }

    pub fn gap(&self, profile: target::TargetProfile, probe: &Probe) -> Option<String> {
        let arm = profile == target::TargetProfile::MacosArm64;
        // On x86-64, extracting a memory-passed vector half lowers directly to
        // a half-width packed load+store rather than a wasted full-width load
        // plus lane-crossing extract.
        let half_extract = !arm
            && probe.width >= 256
            && matches!(
                probe.name.as_str(),
                "low" | "high" | "low_lane" | "high_lane"
            );
        let required = if arm {
            128
        } else if half_extract {
            probe.width / 2
        } else {
            probe.width.max(128)
        };
        let transfers = matches!(
            probe.name.as_str(),
            "load"
                | "load_low4"
                | "store_low4"
                | "store"
                | "store_stream"
                | "from_slice"
                | "store_slice"
                | "from_slice_le"
                | "store_slice_le"
                | "from_le_bytes"
                | "to_le_bytes"
                | "store_le_bytes"
                | "from_raw_u8x16"
                | "to_bytes_u8x16"
                | "from_u32x4"
                | "to_u32x4"
                | "from_u64x2"
                | "to_u64x2"
                | "from_u8x16"
                | "to_u8x16"
                | "from_u8x32"
                | "to_u8x32"
                | "from_u8x64"
                | "to_u8x64"
        ) || (arm && probe.width > 128 && halves(&probe.name))
            || half_extract;
        // An incidental full-width store cannot rescue a split load,
        // nor can loading a wide input rescue narrow arithmetic.
        let observed = if transfers {
            if half_extract {
                self.load.min(self.store)
            } else if probe.name.starts_with("store")
                || (probe.name.starts_with("to_") && !(arm && probe.width == 128))
            {
                self.store
            } else {
                self.load
            }
        } else {
            self.compute
                .iter()
                .rposition(|&count| count > 0)
                .map_or(0, |index| 128 << index)
        };
        if self.cycle {
            return Some("control-flow or call cycle".into());
        }
        if observed == 0 {
            return Some(
                if transfers {
                    "no packed transfer"
                } else {
                    "no packed computation"
                }
                .into(),
            );
        }
        if observed != required {
            return Some(format!(
                "{observed}-bit operation for {required}-bit vector"
            ));
        }
        // A single narrow packed result may pass through two frame slots
        // on the way to the return register.
        if (self.scalar_loads >= 2 || self.scalar_stores >= 2)
            && !(probe.returns_four_bytes() && self.scalar_loads <= 2 && self.scalar_stores <= 2)
        {
            return Some("repeated scalar memory accesses alongside packed operations".into());
        }
        None
    }
}

#[test]
fn reject_scalar_and_half_width_work_behind_wide_moves() {
    use target::TargetProfile::WindowsX64;
    let probes =
        crate::probes::inventory(&crate::harness::repo_root().join("source/library/hardware/simd"));
    let probe = probes
        .iter()
        .find(|probe| probe.module == "u8x64" && probe.name == "min")
        .unwrap();
    let mut evidence = Evidence::default();
    evidence.record(Kind::PackedStore512 { byte_offset: 0 }, 512, probe);
    assert!(evidence.gap(WindowsX64, probe).is_some());
    for _ in 0..2 {
        evidence.record(Kind::PackedMinU8x32Reg, 256, probe);
    }
    evidence.record(Kind::PackedInsertHigh256Of512Reg, 512, probe);
    assert_eq!(
        evidence.gap(WindowsX64, probe).as_deref(),
        Some("256-bit operation for 512-bit vector")
    );

    let mut native = Evidence {
        compute: [0, 0, 1],
        ..Default::default()
    };
    assert_eq!(native.gap(WindowsX64, probe), None);
    native.scalar_loads = 64;
    assert!(native.gap(WindowsX64, probe).is_some());
    native.scalar_loads = 0;
    native.cycle = true;
    assert!(native.gap(WindowsX64, probe).is_some());

    let half_256 = probes
        .iter()
        .find(|probe| probe.module == "i16x16" && probe.name == "high")
        .unwrap();
    let direct_half = Evidence {
        load: 128,
        store: 128,
        ..Default::default()
    };
    assert_eq!(direct_half.gap(WindowsX64, half_256), None);
    let scalar_half = Evidence {
        load: 128,
        store: 128,
        scalar_loads: 4,
        ..Default::default()
    };
    assert!(scalar_half.gap(WindowsX64, half_256).is_some());

    let half_512 = probes
        .iter()
        .find(|probe| probe.module == "u8x64" && probe.name == "high")
        .unwrap();
    assert_eq!(
        direct_half.gap(WindowsX64, half_512).as_deref(),
        Some("128-bit operation for 256-bit vector")
    );
    let direct_256_half = Evidence {
        load: 256,
        store: 256,
        ..Default::default()
    };
    assert_eq!(direct_256_half.gap(WindowsX64, half_512), None);
}
