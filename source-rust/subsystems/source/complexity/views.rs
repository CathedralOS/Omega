//! Exact byte counts survive only whole shared borrows and whole leaf copies.
//! A block parameter gets fresh facts on each incoming edge. A backedge
//! must preserve every length used while analyzing the first pass.
use super::{Failure, Fuel};
use semantic_vocabulary::PlaceId;
use terminal_psi::{
    Operation, OperationKind, StructuralAccess, StructuralArgument, StructuralParameterDeclaration,
};

#[derive(Clone, Default)]
pub(super) struct Lengths(Vec<Option<u64>>);

impl Lengths {
    fn get(&self, place: PlaceId) -> Option<u64> {
        self.0.get(place.get() as usize).copied().flatten()
    }

    pub fn argument(&self, source: &StructuralArgument) -> Option<u64> {
        if source.path.is_empty() && source.access == StructuralAccess::SharedBorrow {
            self.get(source.place)
        } else {
            None
        }
    }

    pub fn slots(&self) -> usize {
        self.0.len()
    }

    fn set(&mut self, id: PlaceId, length: Option<u64>, fuel: &mut Fuel) -> Result<(), Failure> {
        let slot = id.get() as usize;
        if slot >= self.0.len() {
            if length.is_none() {
                return Ok(());
            }
            let size = slot.checked_add(1).ok_or(Failure::Limit)?;
            fuel.pay(size - self.0.len())?;
            self.0.resize(size, None);
        }
        self.0[slot] = length;
        Ok(())
    }

    pub fn observe(&mut self, operation: &Operation, fuel: &mut Fuel) -> Result<(), Failure> {
        match &operation.kind {
            OperationKind::EstablishByteSequenceLiteral {
                destination, bytes, ..
            } => self.set(*destination, Some(bytes.len() as u64), fuel),
            OperationKind::StructuralLeafCopy { source, path } if path.is_empty() => {
                if let Some(result) = operation.result.as_structural() {
                    self.set(result.place, self.get(*source), fuel)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    pub fn bind(
        &mut self,
        parameters: &[StructuralParameterDeclaration],
        lengths: &[Option<u64>],
        fuel: &mut Fuel,
    ) -> Result<(), Failure> {
        fuel.pay(parameters.len())?;
        for (index, parameter) in parameters.iter().enumerate() {
            let length = if parameter.access == StructuralAccess::SharedBorrow {
                lengths.get(index).copied().flatten()
            } else {
                None
            };
            self.set(parameter.place, length, fuel)?;
        }
        Ok(())
    }

    pub fn header(&self, parameters: &[StructuralParameterDeclaration]) -> Vec<(PlaceId, u64)> {
        parameters
            .iter()
            .filter_map(|parameter| Some((parameter.place, self.get(parameter.place)?)))
            .collect()
    }

    pub fn check(&self, header: &[(PlaceId, u64)]) -> Result<(), Failure> {
        if header
            .iter()
            .any(|&(id, length)| self.get(id) != Some(length))
        {
            return Err(Failure::Unsupported(
                "changing byte length on loop backedge",
            ));
        }
        Ok(())
    }
}
