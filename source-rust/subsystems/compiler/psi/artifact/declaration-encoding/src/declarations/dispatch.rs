// Encodes and decodes dynamic dispatch metadata: `InvocationPathSegment`,
// `TerminalDynamicClaimPath`, and `FiniteScalarValue`.
use crate::fields::{Flag, I128, Path, U32, wire_enum, wire_record};
use application_identity::const_value::FiniteScalarValue;
use semantic_vocabulary::InvocationPathSegment as NamedStep;
use terminal_psi::TerminalDynamicClaimPath;

wire_enum! {
    InvocationPathSegment: NamedStep, "InvocationPathSegment" {
        1 => Field(name: crate::fields::Text),
        2 => FixedIndex(index: crate::fields::U64),
        3 => Case(name: crate::fields::Text),
        4 => Referent,
        5 => Element,
    }
}

wire_record! {
    ClaimPath: TerminalDynamicClaimPath { root: U32, path: Path }
}

wire_enum! {
    FamilyScalar: FiniteScalarValue, "finite family scalar value" {
        1 => Integer(value: I128),
        2 => Boolean(value: Flag),
    }
}
