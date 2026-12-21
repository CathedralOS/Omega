//! Share the loop selector's lane mappings and destructive SSE constraints
//! with straight-line trees. Each input must die at its sole consumer.
use super::*;
use selected_instructions::SelectedInstructionKind as Kind;
use target::X86TargetFeature as Feature;

type Form = (Kind, RegisterConstraintKey);

pub struct StraightLinePack<'input> {
    memory: VectorMemory,
    constraints: &'input SelectedSelectionConstraints,
    isa: LoopIsa,
    lane_bytes: u8,
}

impl<'input> StraightLinePack<'input> {
    pub fn new(
        isa: LoopIsa,
        bytes: u8,
        lane_bytes: u8,
        constraints: &'input SelectedSelectionConstraints,
        profile: &'static crate::simd_cost::SimdProfile,
    ) -> Option<Self> {
        if !matches!(lane_bytes, 1 | 2 | 4) {
            return None;
        }
        let keys = &constraints.keys;
        let (width, load, store) = match (isa, bytes) {
            (LoopIsa::Neon, 16) => (
                VectorWidth::Bits128,
                keys.packed_load_128?,
                keys.packed_store_128?,
            ),
            (LoopIsa::X86(features), 16) if features.contains(Feature::Sse2) => (
                VectorWidth::Bits128,
                keys.packed_load_128?,
                keys.packed_store_128?,
            ),
            (LoopIsa::X86(features), 32) if features.contains(Feature::Avx2) => (
                VectorWidth::Bits256,
                keys.packed_load_256?,
                keys.packed_store_256?,
            ),
            (LoopIsa::X86(features), 64)
                if features.contains(Feature::Avx512f)
                    && (lane_bytes == 4 || features.contains(Feature::Avx512bw)) =>
            {
                (
                    VectorWidth::Bits512,
                    keys.packed_load_512?,
                    keys.packed_store_512?,
                )
            }
            _ => return None,
        };
        Some(Self {
            memory: VectorMemory {
                profile,
                width,
                load,
                store,
                indexed: false,
                x86: matches!(isa, LoopIsa::X86(_)),
            },
            constraints,
            isa,
            lane_bytes,
        })
    }

    pub fn transfer(&self, byte_offset: u32, store: bool) -> Option<Form> {
        // Restrict direct addressing to encodable displacements.
        if byte_offset > i32::MAX as u32
            || (!self.memory.x86
                && byte_offset > 255
                && (!byte_offset.is_multiple_of(16) || byte_offset / 16 > 4095))
        {
            return None;
        }
        let kind = match (self.memory.width, store) {
            (VectorWidth::Bits128, false) => Kind::PackedLoad128 { byte_offset },
            (VectorWidth::Bits128, true) => Kind::PackedStore128 { byte_offset },
            (VectorWidth::Bits256, false) => Kind::PackedLoad256 { byte_offset },
            (VectorWidth::Bits256, true) => Kind::PackedStore256 { byte_offset },
            (VectorWidth::Bits512, false) => Kind::PackedLoad512 { byte_offset },
            (VectorWidth::Bits512, true) => Kind::PackedStore512 { byte_offset },
        };
        Some((
            kind,
            if store {
                self.memory.store
            } else {
                self.memory.load
            },
        ))
    }

    pub fn broadcast(&self) -> Option<Form> {
        let lane_bytes = self.lane_bytes;
        Some(match self.memory.width {
            VectorWidth::Bits128 => (
                Kind::PackedBroadcastGpr {
                    lane_bytes,
                    half_width: false,
                },
                self.constraints.keys.packed_broadcast_gpr?,
            ),
            VectorWidth::Bits256 => (Kind::PackedBroadcastGpr256 { lane_bytes }, self.memory.load),
            VectorWidth::Bits512 => (Kind::PackedBroadcastGpr512 { lane_bytes }, self.memory.load),
        })
    }

    pub fn binary(&self, scalar: Kind) -> Option<Form> {
        let operation = match scalar {
            Kind::WrappingAddI64
            | Kind::WrappingSubtractI64
            | Kind::WrappingMultiplyI64
            | Kind::BitwiseAndI64
            | Kind::BitwiseOrI64
            | Kind::BitwiseXorI64 => VectorBinaryOp::integer(scalar, self.lane_bytes)?,
            Kind::NearestIeeeFloatArithmetic { form } | Kind::ScalarFloatBinaryReg { form }
                if self.lane_bytes == 4 && form.format == IeeeFloatFormat::Binary32 =>
            {
                match form.operation {
                    IeeeFloatArithmeticOperation::Add => VectorBinaryOp::AddF32x4,
                    IeeeFloatArithmeticOperation::Subtract => VectorBinaryOp::SubF32x4,
                    IeeeFloatArithmeticOperation::Multiply => VectorBinaryOp::MulF32x4,
                    _ => return None,
                }
            }
            _ => return None,
        };
        if operation == VectorBinaryOp::MulI32x4
            && let LoopIsa::X86(features) = self.isa
            && !features.contains(Feature::Sse4_1)
        {
            return None;
        }
        self.memory.binary(operation, self.constraints)
    }
}
