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
        let operation = if matches!(
            scalar,
            Kind::WrappingAddI64
                | Kind::WrappingSubtractI64
                | Kind::WrappingMultiplyI64
                | Kind::BitwiseAndI64
                | Kind::BitwiseOrI64
                | Kind::BitwiseXorI64
        ) {
            VectorBinaryOp::integer(scalar, self.lane_bytes)?
        } else if let Kind::NearestIeeeFloatArithmetic { form }
        | Kind::ScalarFloatBinaryReg { form } = scalar
            && self.lane_bytes == 4
            && form.format == IeeeFloatFormat::Binary32
        {
            use IeeeFloatArithmeticOperation as Float;
            [
                (Float::Add, VectorBinaryOp::AddF32x4),
                (Float::Subtract, VectorBinaryOp::SubF32x4),
                (Float::Multiply, VectorBinaryOp::MulF32x4),
            ]
            .into_iter()
            .find(|(scalar, _)| *scalar == form.operation)?
            .1
        } else {
            return None;
        };
        if operation == VectorBinaryOp::MulI32x4
            && let LoopIsa::X86(features) = self.isa
            && !features.contains(Feature::Sse4_1)
        {
            return None;
        }
        if self.memory.width == VectorWidth::Bits512 {
            if operation == VectorBinaryOp::AddF32x4 {
                return Some((
                    Kind::PackedAddF32x16,
                    self.constraints.keys.packed_add_f32x16?,
                ));
            }
            if operation == VectorBinaryOp::MulF32x4 {
                return Some((
                    Kind::PackedMulF32x16,
                    self.constraints.keys.packed_mul_f32x16?,
                ));
            }
        }
        self.memory.binary(operation, self.constraints)
    }
}
