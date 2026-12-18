// Wire codecs for `TheoremParameter`, `TheoremApplication`, `TheoremCitation`, and two-level
// `TheoremContract` / `Hypothesis` clauses.

use crate::CodecError;
use crate::obligation_evidence::ProofEvidence;
use crate::wire::{Reader, Writer};
use crate::wire_fields::{
    Field, Id, InvocationSite, List, Proposition, ScalarTermField, U32, wire_enum, wire_record,
};
use psi_callable_encoding::signatures::Declaration;
use terminal_psi::{
    TheoremApplication, TheoremCitation, TheoremContract, TheoremDataSubject, TheoremInstantiation,
    TheoremParameter, TheoremSource,
};

wire_enum! {
    Source: TheoremSource, "TheoremSource" {
        1 => Named(machine: Id),
        2 => Formal(position: U32),
    }
}

/// A contract and then its own proof parameters. Each of those is a
/// contract with none of its own, so the row never nests further.
pub struct Contract;
impl Field<TheoremContract> for Contract {
    fn write(writer: &mut Writer, value: &TheoremContract) -> Result<(), CodecError> {
        write_clauses(writer, value)?;
        List::<Hypothesis>::write(writer, &value.proof_parameters)
    }
    fn read(reader: &mut Reader<'_>) -> Result<TheoremContract, CodecError> {
        let mut contract = Hypothesis::read(reader)?;
        contract.proof_parameters = List::<Hypothesis>::read(reader)?;
        Ok(contract)
    }
}

/// One of a contract's own proof parameters: its subjects and clauses.
/// Writing one that has proof parameters itself would drop them.
pub struct Hypothesis;
impl Field<TheoremContract> for Hypothesis {
    fn write(writer: &mut Writer, value: &TheoremContract) -> Result<(), CodecError> {
        if !value.proof_parameters.is_empty() {
            return Err(CodecError::MalformedMathematicalProofEvidence(
                "a logical contract's proof parameter takes proof parameters of its own",
            ));
        }
        write_clauses(writer, value)
    }
    fn read(reader: &mut Reader<'_>) -> Result<TheoremContract, CodecError> {
        Ok(TheoremContract {
            parameters: List::<Declaration>::read(reader)?,
            data_subjects: List::<DataSubject>::read(reader)?,
            requires: List::<Proposition>::read(reader)?,
            ensures: List::<Proposition>::read(reader)?,
            proof_parameters: Vec::new(),
        })
    }
}

fn write_clauses(writer: &mut Writer, value: &TheoremContract) -> Result<(), CodecError> {
    List::<Declaration>::write(writer, &value.parameters)?;
    List::<DataSubject>::write(writer, &value.data_subjects)?;
    List::<Proposition>::write(writer, &value.requires)?;
    List::<Proposition>::write(writer, &value.ensures)
}

wire_record! {
    DataSubject: TheoremDataSubject {
        place: Id,
        structural_type: Id,
    }
    Parameter: TheoremParameter {
        machine: Id,
        proof_position: U32,
        contract: Contract,
    }
    Application: TheoremApplication {
        machine: Id,
        edge: Id,
        successor: Id,
        source: Source,
        arguments: List<ScalarTermField>,
        data_arguments: List<Id>,
        requirements: List<Id>,
        instantiation: List<Instantiation>,
    }
    Citation: TheoremCitation {
        machine: Id,
        site: InvocationSite,
        proof_position: U32,
        source: Source,
        derivations: List<ProofEvidence>,
        instantiation: List<Instantiation>,
    }
    Instantiation: TheoremInstantiation {
        source: Source,
        derivations: List<ProofEvidence>,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{PlaceId, StructuralTypeId};

    fn contract(data_subjects: Vec<TheoremDataSubject>) -> TheoremContract {
        TheoremContract {
            parameters: Vec::new(),
            data_subjects,
            requires: Vec::new(),
            ensures: Vec::new(),
            proof_parameters: Vec::new(),
        }
    }

    fn encode(value: &TheoremContract) -> Vec<u8> {
        let mut writer = Writer::default();
        Contract::write(&mut writer, value).expect("encode contract");
        writer.finish()
    }

    #[test]
    fn a_contract_keeps_its_sum_subjects() {
        let subject = TheoremDataSubject {
            place: PlaceId::new(1).unwrap(),
            structural_type: StructuralTypeId::new(4).unwrap(),
        };
        let with = contract(vec![subject]);
        let bytes = encode(&with);
        let mut reader = Reader::new(&bytes);
        assert_eq!(Contract::read(&mut reader).expect("decode contract"), with);
        assert_eq!(reader.remaining(), 0);
        for end in 0..bytes.len() {
            assert!(Contract::read(&mut Reader::new(&bytes[..end])).is_err());
        }
    }

    #[test]
    fn a_sum_subject_changes_the_contract_bytes() {
        let without = contract(Vec::new());
        let with = contract(vec![TheoremDataSubject {
            place: PlaceId::new(1).unwrap(),
            structural_type: StructuralTypeId::new(4).unwrap(),
        }]);
        assert_ne!(encode(&without), encode(&with));
        let bytes = encode(&without);
        let mut reader = Reader::new(&bytes);
        assert_eq!(Contract::read(&mut reader).unwrap(), without);
    }

    #[test]
    fn nested_hypothesis_is_rejected_and_source_tags_round_trip() {
        let mut nested = contract(Vec::new());
        nested.proof_parameters.push(contract(Vec::new()));
        let mut writer = Writer::default();
        assert!(matches!(
            Hypothesis::write(&mut writer, &nested),
            Err(CodecError::MalformedMathematicalProofEvidence(_))
        ));

        let named = TheoremSource::Named(semantic_vocabulary::MachineId::new(7).unwrap());
        let formal = TheoremSource::Formal(3);
        for source in [named, formal] {
            let mut writer = Writer::default();
            Source::write(&mut writer, &source).expect("encode source");
            let bytes = writer.finish();
            let mut reader = Reader::new(&bytes);
            assert_eq!(Source::read(&mut reader).expect("decode source"), source);
            assert_eq!(reader.remaining(), 0);
        }
        assert!(Source::read(&mut Reader::new(&[0])).is_err());
        assert!(Source::read(&mut Reader::new(&[3, 1, 0, 0, 0])).is_err());
    }
}
