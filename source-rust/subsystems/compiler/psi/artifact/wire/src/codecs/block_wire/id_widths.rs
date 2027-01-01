//! The three-byte directory belongs to one machine. Bodies are published
//! before the next wave exists, so later machines cannot widen earlier IDs.
use super::{CodecError, OperationHeader, Reader, ResultFields, Writer};
use crate::wire_fields::{Access, Field, Id, Ids, Path};
use semantic_vocabulary::ValueId;
use terminal_psi::{StructuralArgument, Terminator};

#[derive(Clone, Copy)]
#[repr(u32)]
pub(crate) enum Family {
    Block = 0,
    Edge = 2,
    Value = 4,
    Operation = 6,
    Contract = 8,
    Crossing = 10,
    Place = 12,
    StructuralType = 14,
    Qualification = 16,
    ProofType = 18,
}

#[derive(Default, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Widths(u32);

impl Widths {
    fn code(self, family: Family) -> u32 {
        (self.0 >> family as u32) & 3
    }

    pub(super) fn observe(&mut self, family: Family, value: u64) {
        let width = crate::wire::IdWidth::covering(value) as u32;
        let old = self.code(family);
        if width > old {
            self.0 += (width - old) << family as u32;
        }
    }

    pub(super) fn block(&mut self, block: u64, terminator: &Terminator) {
        self.observe(Family::Block, block);
        match terminator {
            Terminator::Jump {
                edge,
                target,
                arguments,
                structural_arguments,
                ..
            } => {
                self.arguments(arguments);
                self.places(structural_arguments);
                self.observe(Family::Edge, edge.get());
                self.observe(Family::Block, target.get());
            }
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                self.observe(Family::Value, condition.get());
                for successor in [when_true, when_false] {
                    self.arguments(&successor.arguments);
                    self.places(&successor.structural_arguments);
                    self.observe(Family::Edge, successor.edge.get());
                    self.observe(Family::Block, successor.target.get());
                }
            }
            Terminator::Return { edge, value, .. } => {
                self.observe(Family::Edge, edge.get());
                self.observe(Family::Value, value.get());
            }
            Terminator::ReturnUnit { edge, .. } => self.observe(Family::Edge, edge.get()),
            Terminator::ReturnStructural { edge, source, .. } => {
                self.observe(Family::Edge, edge.get());
                self.observe(Family::Place, source.get());
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => (),
        }
    }

    pub(super) fn arguments(&mut self, arguments: &[semantic_vocabulary::ValueId]) {
        for argument in arguments {
            self.observe(Family::Value, argument.get());
        }
    }

    pub(super) fn places(&mut self, arguments: &[StructuralArgument]) {
        for argument in arguments {
            self.observe(Family::Place, argument.place.get());
        }
    }
    pub(super) fn proof_formals(&mut self, formals: &[terminal_psi::ErasedProofFormal]) {
        for formal in formals {
            self.observe(Family::ProofType, u64::from(formal.type_identity.0));
        }
    }
    pub(super) fn proof_type(self) -> crate::wire::IdWidth {
        crate::wire::IdWidth::from_pair(self.code(Family::ProofType) as u8, 0)
    }

    pub(super) fn parameters(&mut self, values: &[terminal_psi::ValueDeclaration]) {
        for value in values {
            self.observe(Family::Value, value.id.get());
            self.observe(Family::Qualification, value.qualifications.get());
        }
    }

    pub(super) fn operation(&mut self, header: OperationHeader<'_>) {
        self.observe(Family::Operation, header.id.get());
        if let Some(contract) = header.required_contract {
            self.observe(Family::Contract, contract.get());
        }
        if let Some(crossing) = header.suspension_crossing {
            self.observe(Family::Crossing, crossing.get());
        }
        match header.result {
            ResultFields::Scalar(value) => {
                self.observe(Family::Value, value.id.get());
                self.observe(Family::Qualification, value.qualifications.get());
            }
            ResultFields::Structural(value) => {
                self.observe(Family::Place, value.place.get());
                self.observe(Family::StructuralType, value.structural_type.get());
            }
            ResultFields::Unit => {}
        }
    }

    pub(crate) fn start(self, writer: &mut Writer) -> BodyColumns {
        writer.bytes(&self.0.to_le_bytes()[..3]);
        BodyColumns {
            widths: self,
            ..Default::default()
        }
    }
    pub(crate) fn for_blocks(blocks: &[terminal_psi::Block]) -> Self {
        let mut widths = Self::default();
        for block in blocks {
            widths.block(block.id.get(), &block.terminator);
            widths.parameters(&block.parameters);
            widths.parameters(&block.erased_scalar_formals);
            widths.proof_formals(&block.erased_proof_formals);
            for operation in &block.operations {
                widths.operation(operation.into());
                super::observe_inputs(&mut widths, &operation.kind);
            }
        }
        widths
    }
    pub(crate) fn put(self, writer: &mut Writer, family: Family, value: u64) {
        let width = 1usize << self.code(family);
        debug_assert!(value.leading_zeros() as usize >= 64 - 8 * width);
        writer.bytes(&value.to_le_bytes()[..width]);
    }
}

#[derive(Default)]
pub(crate) struct BodyColumns {
    pub(crate) widths: Widths,
    pub(crate) observed: Widths,
    pub(crate) projections: crate::structural_result_wire::ProjectionWindow,
}

impl BodyColumns {
    pub(super) fn value(
        &mut self,
        reader: &mut Reader<'_>,
    ) -> Result<semantic_vocabulary::ValueId, CodecError> {
        semantic_vocabulary::ValueId::new(self.widths.read(
            reader,
            &mut self.observed,
            Family::Value,
        )?)
        .ok_or(CodecError::ZeroIdentity("ValueId"))
    }

    pub(crate) fn open(reader: &mut Reader<'_>) -> Result<Self, CodecError> {
        let [low, middle, high] = reader.array()?;
        if high >= 12 {
            return Err(CodecError::NonCanonicalEncoding);
        }
        Ok(Self {
            widths: Widths(u32::from_le_bytes([low, middle, high, 0])),
            ..Default::default()
        })
    }

    pub(crate) fn finish(&self) -> Result<(), CodecError> {
        if self.widths != self.observed {
            return Err(CodecError::NonCanonicalEncoding);
        }
        Ok(())
    }
}

impl Widths {
    pub(crate) fn read(
        self,
        reader: &mut Reader<'_>,
        observed: &mut Self,
        family: Family,
    ) -> Result<u64, CodecError> {
        let value = crate::wire::IdWidth::from_pair(self.code(family) as u8, 0).read(reader)?;
        observed.observe(family, value);
        Ok(value)
    }
}

pub(super) struct Inputs;
impl Inputs {
    pub(super) fn observe(widths: &mut Widths, values: &[ValueId]) {
        widths.arguments(values);
    }
    pub(super) fn write(
        writer: &mut Writer,
        values: &[ValueId],
        widths: Option<Widths>,
    ) -> Result<(), CodecError> {
        let Some(widths) = widths else {
            writer.len("arguments", values.len())?;
            for value in values {
                Id::write(writer, value)?;
            }
            return Ok(());
        };
        writer.len("arguments", values.len())?;
        for value in values {
            widths.put(writer, Family::Value, value.get());
        }
        Ok(())
    }
    pub(super) fn read<T: From<Vec<ValueId>>>(
        reader: &mut Reader<'_>,
        columns: Option<&mut BodyColumns>,
    ) -> Result<T, CodecError>
    where
        Ids: Field<T>,
    {
        let Some(columns) = columns else {
            return Ids::read(reader);
        };
        let count = crate::wire::bounded_count(reader, 1)?;
        (0..count)
            .map(|_| columns.value(reader))
            .collect::<Result<Vec<_>, _>>()
            .map(Into::into)
    }
}

macro_rules! input_field {
    ($codec:ident, $kind:ident, $family:ident) => {
        pub(super) struct $codec;
        impl $codec {
            pub(super) fn observe(widths: &mut Widths, value: &semantic_vocabulary::$kind) {
                widths.observe(Family::$family, value.get());
            }

            pub(super) fn write(
                writer: &mut Writer,
                value: &semantic_vocabulary::$kind,
                widths: Option<Widths>,
            ) -> Result<(), CodecError> {
                match widths {
                    Some(directory) => directory.put(writer, Family::$family, value.get()),
                    None => writer.id(*value),
                }
                Ok(())
            }

            pub(super) fn read(
                reader: &mut Reader<'_>,
                columns: Option<&mut BodyColumns>,
            ) -> Result<semantic_vocabulary::$kind, CodecError> {
                match columns {
                    Some(columns) => semantic_vocabulary::$kind::new(columns.widths.read(
                        reader,
                        &mut columns.observed,
                        Family::$family,
                    )?)
                    .ok_or(CodecError::ZeroIdentity(stringify!($kind))),
                    None => reader.id(stringify!($kind)),
                }
            }
        }
    };
}
input_field!(PlaceInput, PlaceId, Place);
input_field!(ValueInput, ValueId, Value);

pub(super) struct StructuralInput;
impl StructuralInput {
    pub(super) fn observe(widths: &mut Widths, value: &StructuralArgument) {
        PlaceInput::observe(widths, &value.place);
    }
    pub(super) fn write(
        writer: &mut Writer,
        value: &StructuralArgument,
        widths: Option<Widths>,
    ) -> Result<(), CodecError> {
        PlaceInput::write(writer, &value.place, widths)?;
        Access::write(writer, &value.access)?;
        <Path as Field<_>>::write(writer, &value.path)
    }
    pub(super) fn read(
        reader: &mut Reader<'_>,
        columns: Option<&mut BodyColumns>,
    ) -> Result<StructuralArgument, CodecError> {
        Ok(StructuralArgument {
            place: PlaceInput::read(reader, columns)?,
            access: Access::read(reader)?,
            path: <Path as Field<_>>::read(reader)?,
        })
    }
}

pub(super) struct Places;
impl Places {
    pub(super) fn observe(widths: &mut Widths, values: &[StructuralArgument]) {
        widths.places(values);
    }
    pub(super) fn write(
        writer: &mut Writer,
        values: &[StructuralArgument],
        widths: Option<Widths>,
    ) -> Result<(), CodecError> {
        writer.len("structural arguments", values.len())?;
        for value in values {
            StructuralInput::write(writer, value, widths)?;
        }
        Ok(())
    }
    pub(super) fn read<T: From<Vec<StructuralArgument>>>(
        reader: &mut Reader<'_>,
        mut columns: Option<&mut BodyColumns>,
    ) -> Result<T, CodecError> {
        let count = crate::wire::bounded_count(reader, if columns.is_some() { 6 } else { 13 })?;
        (0..count)
            .map(|_| StructuralInput::read(reader, columns.as_deref_mut()))
            .collect::<Result<Vec<_>, _>>()
            .map(Into::into)
    }
}

pub(super) struct ProofInputs;
impl ProofInputs {
    pub(super) fn write(
        writer: &mut Writer,
        values: &[semantic_vocabulary::ProofTerm],
        widths: Option<Widths>,
    ) -> Result<(), CodecError> {
        if widths.is_some() {
            writer.counted(
                "proof terms",
                values,
                crate::proof_term_wire::write_column_term,
            )
        } else {
            crate::proof_term_wire::encode_proof_terms(writer, values)
        }
    }
    pub(super) fn read<T: From<Vec<semantic_vocabulary::ProofTerm>>>(
        reader: &mut Reader<'_>,
        columns: Option<&mut BodyColumns>,
    ) -> Result<T, CodecError> {
        if columns.is_some() {
            crate::wire::decode_counted(reader, crate::proof_term_wire::read_column_term)
                .map(Into::into)
        } else {
            crate::proof_term_wire::decode_proof_terms(reader).map(Into::into)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn little_endian_codes_cross_all_native_boundaries() {
        use Family::{Block, Edge, Operation, Qualification, Value};
        let ids = [
            (Block, 255),
            (Edge, 256),
            (Value, 65536),
            (Operation, 1u64 << 32),
            (Qualification, 0),
        ];
        let mut widths = Widths::default();
        for (kind, value) in ids {
            widths.observe(kind, value);
        }
        let mut writer = Writer::default();
        widths.start(&mut writer);
        for (kind, value) in ids {
            widths.put(&mut writer, kind, value);
        }
        let bytes = writer.as_bytes();
        assert_eq!(
            bytes,
            &[0xe4, 0, 0, 255, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
        );
        let mut reader = Reader::new(bytes);
        let mut columns = BodyColumns::open(&mut reader).unwrap();
        for (kind, value) in ids {
            assert_eq!(
                columns
                    .widths
                    .read(&mut reader, &mut columns.observed, kind)
                    .unwrap(),
                value
            );
        }
        columns.finish().unwrap();
        assert_eq!(reader.remaining(), 0);
    }

    #[test]
    fn reject_reserved_truncated_and_nonminimal_directories() {
        for bytes in [&[0, 0, 12][..], &[0, 0, 16], &[0, 0]] {
            assert!(BodyColumns::open(&mut Reader::new(bytes)).is_err());
        }
        let mut reader = Reader::new(&[1, 0, 0, 1, 0]);
        let mut columns = BodyColumns::open(&mut reader).unwrap();
        assert_eq!(
            columns
                .widths
                .read(&mut reader, &mut columns.observed, Family::Block)
                .unwrap(),
            1
        );
        assert!(columns.finish().is_err());
        assert!(
            columns
                .widths
                .read(&mut reader, &mut columns.observed, Family::Block)
                .is_err()
        );
    }
}
