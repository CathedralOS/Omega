// Declares exact and bounded byte lengths for x86-64 scalar IEEE floating-point
// and float-result-policy codegen sequences (verified by encoder bank tests).

use selected_instructions::{
    FloatResultPolicyForm, FloatResultPolicyKind, IeeeFloatArithmeticForm,
    IeeeFloatArithmeticOperation, IeeeFloatFormat, IeeeFloatIntegerCarrier,
    IeeeFloatToIntegerDomain, MachineSizeKnowledge,
};

pub fn float_result_policy_size(form: FloatResultPolicyForm) -> MachineSizeKnowledge {
    MachineSizeKnowledge::ExactBytes(match form.policy {
        FloatResultPolicyKind::Trapping => 38,
        FloatResultPolicyKind::Saturating => 103,
    })
}

pub fn ieee_float_arithmetic_size(form: IeeeFloatArithmeticForm) -> MachineSizeKnowledge {
    use IeeeFloatArithmeticOperation::*;
    use IeeeFloatIntegerCarrier::*;

    // REX prefixes vary with the allocated register bank: high-bank registers
    // (`r8`..`r15`, `xmm8`..`xmm15`) require an extra REX byte where low-bank
    // binary32 forms omit it, while binary64 forms often emit REX.W unconditionally.
    // Each pair gives `(low_bank_bytes, high_bank_bytes)` for one format.
    let (binary32, binary64) = match form.operation {
        Add | Subtract | Multiply | Divide | Minimum | Maximum => ((16, 19), (19, 19)),
        Negate => ((21, 23), (23, 23)),
        SquareRoot => ((12, 14), (14, 14)),
        ConvertFormat => ((13, 14), (13, 14)),
        FromInteger(I32) => ((8, 10), (9, 10)),
        FromInteger(I64) => ((9, 10), (10, 10)),
        FromInteger(U32) => ((11, 13), (12, 13)),
        FromInteger(U64) => ((65, 66), (66, 66)),
        FromInteger(I8 | I16 | U8 | U16) => ((26, 28), (23, 24)),
        TruncateToInteger { target, domain } => {
            let ((min32, max32), (min64, max64)) = match target {
                I32 => ((60, 64), (57, 60)),
                I64 => ((60, 61), (57, 57)),
                U32 => ((53, 54), (50, 50)),
                U64 => ((169, 170), (166, 166)),
                I8 | I16 => ((66, 68), (63, 64)),
                U8 | U16 => ((52, 54), (49, 50)),
            };
            // Trapping float-to-int adds 72 bytes of NaN and range-bound guards.
            let check = match domain {
                IeeeFloatToIntegerDomain::Trapping => 72,
                IeeeFloatToIntegerDomain::Exact | IeeeFloatToIntegerDomain::Saturating => 0,
            };
            (
                (min32 + check, max32 + check),
                (min64 + check, max64 + check),
            )
        }
        MultiplyThenAdd => ((24, 28), (28, 28)),
        FusedMultiplyAdd => ((21, 25), (25, 25)),
        IsNan => ((18, 20), (20, 20)),
        IsInfinite => ((19, 22), (26, 26)),
        IsFinite => ((19, 22), (25, 26)),
        IsNormal => ((25, 30), (28, 30)),
        IsSubnormal => ((18, 21), (21, 21)),
        Classify => ((186, 187), (187, 187)),
        Compare(_) => ((22, 25), (25, 25)),
        DirectedBinary { .. } => ((47, 50), (50, 50)),
        DirectedSquareRoot { .. } => ((43, 45), (45, 45)),
        DirectedFusedMultiplyAdd { .. } => ((52, 56), (56, 56)),
    };
    let (minimum_bytes, maximum_bytes) = match form.format {
        IeeeFloatFormat::Binary32 => binary32,
        IeeeFloatFormat::Binary64 => binary64,
    };
    MachineSizeKnowledge::EncoderResolved {
        minimum_bytes,
        maximum_bytes: Some(maximum_bytes),
    }
}
