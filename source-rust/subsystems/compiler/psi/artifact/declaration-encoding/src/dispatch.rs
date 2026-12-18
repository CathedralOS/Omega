// Encodes and decodes dynamic dispatch metadata: `InvocationPathSegment`,
// `TerminalDynamicClaimPath`, `TerminalDynamicReferenceRegion`, and
// `FiniteScalarValue`.
use crate::fields::{Access, Flag, I128, Id, List, Path, U32, wire_enum, wire_record};
use application_identity::const_value::FiniteScalarValue;
use semantic_vocabulary::InvocationPathSegment as NamedStep;
use terminal_psi::{
    TerminalDynamicClaimPath, TerminalDynamicReferenceOrigin, TerminalDynamicReferenceRegion,
};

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
    Region: TerminalDynamicReferenceRegion {
        path: Path,
        origin: Origin,
        source_path: Path,
        access: Access,
    }
}

wire_enum! {
    FamilyScalar: FiniteScalarValue, "finite family scalar value" {
        1 => Integer(value: I128),
        2 => Boolean(value: Flag),
    }
    Origin: TerminalDynamicReferenceOrigin, "TerminalDynamicReferenceOrigin" {
        1 => Parameter { argument_index: U32 },
        2 => Invocation { carrier_type: Id },
    }
}

pub fn encode_reference_regions(
    writer: &mut crate::wire::Writer,
    value: &Vec<TerminalDynamicReferenceRegion>,
) -> Result<(), crate::CodecError> {
    <List<Region> as crate::fields::Field<_>>::write(writer, value)
}

pub fn decode_reference_regions(
    reader: &mut crate::wire::Reader<'_>,
) -> Result<Vec<TerminalDynamicReferenceRegion>, crate::CodecError> {
    <List<Region> as crate::fields::Field<_>>::read(reader)
}
