// Validates actual normal-return carriers, uninhabited-return exceptions, and whole-root affine discard custody against a machine's executable source declarations.

use semantic_vocabulary::{PlaceId, ScalarType, StructuralPlaceKind, StructuralTypeId, ValueId};
use terminal_psi::{
    StructuralAccess, StructuralMultiplicity, StructuralResultDeclaration,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalAffineCleanupAction, TerminalMachine,
    TerminalMachineResult, Terminator, ValueDeclaration,
};

use crate::inhabitation::{Inhabitation, Status};
use crate::plain_affine::{
    declared_multiplicity, required_parameter_multiplicity, required_result_multiplicity,
    validate_carried_permissions,
};

/// A loan-producing operation owns an affine occurrence even for a copyable
/// shared-reference type. A checked return transfers that occurrence and its
/// loan into the result. The caller's copy permission comes from the result
/// type. The ordinary return custody checks still prove liveness and backing.
pub fn structural_return_carrier_matches(
    result: &StructuralResultDeclaration,
    source: &StructuralTypeDeclaration,
    multiplicity: StructuralMultiplicity,
) -> bool {
    source.id == result.structural_type
        && (multiplicity == result.multiplicity
            || (multiplicity == StructuralMultiplicity::Affine
                && result.multiplicity == StructuralMultiplicity::Unrestricted
                && source.is_copyable()
                && !source.owns_linear_claim
                && matches!(
                    source.shape,
                    StructuralTypeShape::Reference {
                        access: StructuralAccess::SharedBorrow,
                        ..
                    }
                )))
}

/// Once-per-machine borrowed declaration scratch. Prepare it from the machine
/// whose terminators will be queried; IDs from another machine confer no source
/// identity here. Lookups do not scan the machine again at every return edge.
#[derive(Debug)]
pub struct ReturnSources<'machine> {
    machine: &'machine TerminalMachine,
    scalars: Vec<&'machine ValueDeclaration>, // Sorted by `ValueId`; contains only executable producers/inputs (excludes result and erased placeholders).
    dense_scalars: bool, // `true` when `scalars[i].id == i + 1`, enabling O(1) direct indexing without binary search.
    places: Vec<StructuralSource>, // Sorted by `PlaceId`; excludes `Result` and `ProviderAttachment` placeholders.
    dense_places: bool, // `true` when `places[i].place == i + 1`, enabling O(1) direct indexing without binary search.
}

#[derive(Debug, Clone, Copy)]
struct StructuralSource {
    place: PlaceId,
    structural_type: StructuralTypeId,
    access: StructuralAccess,
    /// A trivial local derives multiplicity from its structural type.
    explicit_multiplicity: Option<StructuralMultiplicity>,
    /// A fresh reference can own an affine permission while its type is copyable.
    required_result_multiplicity: Option<StructuralMultiplicity>,
}

impl<'machine> ReturnSources<'machine> {
    pub fn new(machine: &'machine TerminalMachine) -> Result<Self, &'static str> {
        let mut scalars: Vec<_> = machine
            .parameters
            .iter()
            .chain(machine.block_parameters())
            .chain(
                machine
                    .operations()
                    .filter_map(|operation| operation.result.scalar_ref()),
            )
            .collect();
        if !scalars.windows(2).all(|pair| pair[0].id <= pair[1].id) {
            scalars.sort_unstable_by_key(|value| value.id);
        }
        let mut dense_scalars = true;
        for (entry_index, value) in scalars.iter().enumerate() {
            if entry_index > 0 && scalars[entry_index - 1].id == value.id {
                return Err("normal return sources repeat a scalar identity");
            }
            if value.id.get() != (entry_index as u64) + 1 {
                dense_scalars = false;
            }
        }
        let mut contracts: Vec<_> = machine
            .structural_parameters
            .iter()
            .chain(machine.block_structural_parameters())
            .map(|parameter| StructuralSource {
                place: parameter.place,
                structural_type: parameter.structural_type,
                access: parameter.access,
                explicit_multiplicity: Some(parameter.multiplicity),
                required_result_multiplicity: None,
            })
            .chain(machine.operations().filter_map(|operation| {
                let result = operation.result.structural()?;
                Some(StructuralSource {
                    place: result.place,
                    structural_type: result.structural_type,
                    access: StructuralAccess::Owned,
                    explicit_multiplicity: Some(result.multiplicity),
                    required_result_multiplicity: required_result_multiplicity(operation),
                })
            }))
            .collect();
        if !contracts
            .windows(2)
            .all(|pair| pair[0].place <= pair[1].place)
        {
            contracts.sort_unstable_by_key(|row| row.place);
        }
        let mut dense_contracts = true;
        for (entry_index, row) in contracts.iter().enumerate() {
            if entry_index > 0 && contracts[entry_index - 1].place == row.place {
                return Err("normal return sources repeat a structural identity");
            }
            if row.place.get() != (entry_index as u64) + 1 {
                dense_contracts = false;
            }
        }
        let find_contract = |place: PlaceId| -> Option<StructuralSource> {
            if dense_contracts {
                let slot = usize::try_from(place.get()).ok()?.checked_sub(1)?;
                return contracts.get(slot).copied();
            }
            contracts
                .binary_search_by_key(&place, |row| row.place)
                .ok()
                .map(|index| contracts[index])
        };
        let mut places = Vec::with_capacity(machine.structural_places.len());
        for declaration in &machine.structural_places {
            let contract = match declaration.kind {
                StructuralPlaceKind::Parameter { .. }
                | StructuralPlaceKind::BlockParameter { .. }
                | StructuralPlaceKind::OperationResult { .. } => find_contract(declaration.id),
                StructuralPlaceKind::TrivialAffineLocal {
                    structural_type, ..
                } => Some(StructuralSource {
                    place: declaration.id,
                    structural_type,
                    access: StructuralAccess::Owned,
                    explicit_multiplicity: None,
                    required_result_multiplicity: None,
                }),
                StructuralPlaceKind::ByteSequenceLiteral {
                    structural_type, ..
                } => Some(StructuralSource {
                    place: declaration.id,
                    structural_type,
                    access: StructuralAccess::Owned,
                    explicit_multiplicity: Some(StructuralMultiplicity::Unrestricted),
                    required_result_multiplicity: None,
                }),
                StructuralPlaceKind::Result | StructuralPlaceKind::ProviderAttachment { .. } => {
                    None
                }
            };
            places.extend(contract);
        }
        if !places.windows(2).all(|pair| pair[0].place <= pair[1].place) {
            places.sort_unstable_by_key(|row| row.place);
        }
        let mut dense_places = true;
        for (entry_index, row) in places.iter().enumerate() {
            if entry_index > 0 && places[entry_index - 1].place == row.place {
                return Err("normal return sources repeat a structural place");
            }
            if row.place.get() != (entry_index as u64) + 1 {
                dense_places = false;
            }
        }
        Ok(Self {
            machine,
            scalars,
            dense_scalars,
            places,
            dense_places,
        })
    }

    /// Executable input/producer types only. A signature result placeholder,
    /// erased input or foreign ID supplies no runtime scalar in this machine.
    pub fn scalar_type(&self, value: ValueId) -> Option<ScalarType> {
        if self.dense_scalars {
            let slot = usize::try_from(value.get()).ok()?.checked_sub(1)?;
            return self.scalars.get(slot).map(|row| row.scalar_type);
        }
        self.scalars
            .binary_search_by_key(&value, |value| value.id)
            .ok()
            .map(|index| self.scalars[index].scalar_type)
    }

    /// Check only the actual return's declared carrier. Existing storage and
    /// proof judgments still establish availability, custody and qualifications.
    pub fn validate_return(
        &self,
        expected: &TerminalMachineResult,
        terminator: &Terminator,
        inhabitation: &Inhabitation,
    ) -> Result<(), &'static str> {
        match terminator {
            Terminator::ReturnUnit { .. } => {
                if !matches!(expected, TerminalMachineResult::Unit) {
                    return Err("unit return differs from the declared result");
                }
            }
            Terminator::Return { value, .. } => {
                let actual = self.scalar_type(*value);
                if !expected
                    .scalar_ref()
                    .is_some_and(|expected| actual == Some(expected.scalar_type))
                {
                    return Err("scalar return differs from the declared result");
                }
            }
            Terminator::ReturnStructural { source, .. } => {
                let actual = self.structural(*source)?.structural_type;
                if expected
                    .structural()
                    .is_some_and(|expected| expected.structural_type == actual)
                {
                    return Ok(());
                }
                if !self.is_uninhabited_return(terminator, inhabitation)? {
                    return Err("structural return differs from the declared result");
                }
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::Jump { .. }
            | Terminator::Conditional { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => {}
        }
        Ok(())
    }

    /// Only this returned owned root can establish the empty-value exception.
    /// An unrelated empty type, borrowed referent, or result placeholder cannot.
    /// This does not change physical normal-completion reachability: an identity
    /// machine `Empty -> Empty` still physically contains a normal return edge.
    pub fn is_uninhabited_return(
        &self,
        terminator: &Terminator,
        inhabitation: &Inhabitation,
    ) -> Result<bool, &'static str> {
        let Terminator::ReturnStructural { source, .. } = terminator else {
            return Ok(false);
        };
        let actual = self.structural(*source)?;
        Ok(actual.access == StructuralAccess::Owned
            && inhabitation.status(actual.structural_type) == Status::ProvedEmpty)
    }

    /// Authenticate carried permission bindings once for this machine, then
    /// check every whole discard against its actual source custody. A shared
    /// reference type permits copying; only the producer and incoming transfers
    /// establish the affine occurrence that a whole discard consumes.
    pub fn validate_whole_discards<'types>(
        &self,
        lookup_type: impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
    ) -> Result<(), &'static str> {
        const WRONG_CUSTODY: &str = "whole-root discard has no owned affine source";
        let find_place_decl = |place: PlaceId| {
            let all = &self.machine.structural_places;
            if let Some(slot) = usize::try_from(place.get())
                .ok()
                .and_then(|raw| raw.checked_sub(1))
                && let Some(row) = all.get(slot)
                && row.id == place
            {
                return Some(row);
            }
            all.binary_search_by_key(&place, |row| row.id)
                .ok()
                .map(|index| &all[index])
        };
        let mut carried = Vec::new();
        for block in &self.machine.blocks {
            for parameter in &block.structural_parameters {
                let kind = find_place_decl(parameter.place)
                    .filter(|place| {
                        place.kind
                            == StructuralPlaceKind::BlockParameter {
                                block: block.id,
                                position: parameter.position,
                            }
                    })
                    .map(|place| place.kind)
                    .ok_or(WRONG_CUSTODY)?;
                let declaration = lookup_type(parameter.structural_type)
                    .filter(|declaration| declaration.id == parameter.structural_type)
                    .ok_or(WRONG_CUSTODY)?;
                if required_parameter_multiplicity(
                    kind,
                    parameter.access,
                    parameter.multiplicity,
                    declaration,
                )
                .is_some()
                {
                    carried.push(parameter.place);
                }
            }
        }
        if carried.len() > 1 && !carried.is_sorted() {
            carried.sort_unstable();
        }
        validate_carried_permissions(self.machine, &carried, |place| {
            let source = self.structural(place).ok()?;
            let (multiplicity, _) = self
                .source_multiplicity_and_declaration(source, &carried, &lookup_type)
                .ok()?;
            Some((source.structural_type, multiplicity, source.access))
        })?;
        for block in &self.machine.blocks {
            for (_, actions) in block.terminator.cleanup_rosters() {
                for action in actions {
                    let TerminalAffineCleanupAction::DiscardRoot(place) = action else {
                        continue;
                    };
                    let source = self.structural(*place).map_err(|_| WRONG_CUSTODY)?;
                    let (multiplicity, declaration) =
                        self.source_multiplicity_and_declaration(source, &carried, &lookup_type)?;
                    if source.access != StructuralAccess::Owned
                        || multiplicity != StructuralMultiplicity::Affine
                        || declaration.owns_linear_claim
                    {
                        return Err(WRONG_CUSTODY);
                    }
                }
            }
        }
        Ok(())
    }

    fn source_multiplicity_and_declaration<'types>(
        &self,
        source: &StructuralSource,
        carried: &[PlaceId],
        lookup_type: &impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
    ) -> Result<(StructuralMultiplicity, &'types StructuralTypeDeclaration), &'static str> {
        const WRONG_CUSTODY: &str = "whole-root discard has no owned affine source";
        let declaration = lookup_type(source.structural_type)
            .filter(|declaration| declaration.id == source.structural_type)
            .ok_or(WRONG_CUSTODY)?;
        let declared = declared_multiplicity(declaration, source.access);
        let actual = source.explicit_multiplicity.unwrap_or(declared);
        let required = source
            .required_result_multiplicity
            .or_else(|| {
                carried
                    .binary_search(&source.place)
                    .is_ok()
                    .then_some(StructuralMultiplicity::Affine)
            })
            .unwrap_or(declared);
        if actual != required {
            return Err(WRONG_CUSTODY);
        }
        Ok((actual, declaration))
    }

    fn structural(&self, source: PlaceId) -> Result<&StructuralSource, &'static str> {
        if self.dense_places {
            if let Some(slot) = usize::try_from(source.get())
                .ok()
                .and_then(|raw| raw.checked_sub(1))
                && let Some(row) = self.places.get(slot)
            {
                return Ok(row);
            }
            return Err("structural return has no actual source declaration");
        }
        let index = self
            .places
            .binary_search_by_key(&source, |row| row.place)
            .map_err(|_| "structural return has no actual source declaration")?;
        Ok(&self.places[index])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inhabitation::TerminalContracts;
    use semantic_vocabulary::{
        BlockId, BoundaryMachineId, ContractId, EdgeId, MachineId, Proposition, ScalarType,
        StructuralFieldId, ValueId,
    };
    use terminal_psi::{
        Block, BoundaryParameterKind, MachineContract, RegisterTargetApplicability,
        StructuralMultiplicity, StructuralParameterDeclaration, StructuralPlaceDeclaration,
        StructuralRecordStorage, StructuralResultDeclaration, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityIndex, TerminalModule,
    };

    fn id(raw: u64) -> StructuralTypeId {
        StructuralTypeId::new(raw).unwrap()
    }

    fn scalar(raw: u64) -> ValueDeclaration {
        ValueDeclaration {
            id: ValueId::new(raw).unwrap(),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            qualifications: Default::default(),
            secrecy: Default::default(),
        }
    }

    fn types() -> [StructuralTypeDeclaration; 2] {
        [true, false].map(|empty| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: id(if empty { 1 } else { 2 }),
            identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: if empty {
                vec![Proposition::Falsehood]
            } else {
                Vec::new()
            },
        })
    }

    fn machine() -> TerminalMachine {
        let place = PlaceId::new(1).unwrap();
        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place,
                position: 0,
                structural_type: id(1),
                access: StructuralAccess::Owned,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            });
        contract
            .parameter_order
            .push(BoundaryParameterKind::Structural);
        contract.result = TerminalMachineResult::Structural(StructuralResultDeclaration {
            place: PlaceId::new(2).unwrap(),
            structural_type: id(1),
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            reference_sources: Vec::new().into(),
        });
        let entry = BlockId::new(1).unwrap();
        TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: MachineId::new(1).unwrap(),
            attachment: None,
            ranked_scc: None,
            structural_places: vec![
                StructuralPlaceDeclaration {
                    id: place,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                },
                StructuralPlaceDeclaration {
                    id: PlaceId::new(2).unwrap(),
                    kind: StructuralPlaceKind::Result,
                },
            ]
            .into(),
            call_formations: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry,
            blocks: vec![Block::plain(
                entry,
                Vec::new(),
                Terminator::ReturnStructural {
                    edge: EdgeId::new(1).unwrap(),
                    source: place,
                    returned_claims: Vec::new(),
                    cleanup_actions: Vec::new().into(),
                },
            )]
            .into(),
            contract,
        }
    }

    #[test]
    fn whole_discard_requires_an_owned_affine_source() {
        let mut machine = machine();
        let mut types = types();
        types[0].multiplicity = terminal_psi::StructuralMultiplicity::Affine;
        machine.structural_parameters[0].multiplicity = StructuralMultiplicity::Affine;
        let place = machine.structural_parameters[0].place;
        let terminator = Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: vec![TerminalAffineCleanupAction::DiscardRoot(place)].into(),
        };
        let check = |machine: &TerminalMachine, types: &[StructuralTypeDeclaration]| {
            let mut actual = machine.clone();
            actual.blocks[0].terminator = terminator.clone();
            ReturnSources::new(&actual)
                .unwrap()
                .validate_whole_discards(|id| terminal_psi::find_structural_type(types, id))
        };
        assert_eq!(check(&machine, &types), Ok(()));
        let refused = Err("whole-root discard has no owned affine source");

        machine.structural_parameters[0].access = StructuralAccess::SharedBorrow;
        assert_eq!(check(&machine, &types), refused);

        machine.structural_parameters[0].access = StructuralAccess::Owned;
        types[0].multiplicity = terminal_psi::StructuralMultiplicity::Unrestricted;
        assert_eq!(check(&machine, &types), refused);
        machine.structural_parameters[0].multiplicity = StructuralMultiplicity::Unrestricted;
        assert_eq!(check(&machine, &types), refused);
    }

    #[test]
    fn a_fresh_permission_keeps_its_custody_across_sparse_block_and_place_ids() {
        let mut types = types().to_vec();
        let mut reference = types[1].clone();
        reference.id = id(3);
        reference.shape = StructuralTypeShape::Reference {
            referent: id(2),
            access: StructuralAccess::SharedBorrow,
        };
        reference.descriptor_cleanup = true;
        types.push(reference);
        let mut machine = machine();
        machine.result = TerminalMachineResult::Unit;
        machine
            .structural_places
            .retain(|place| place.kind != StructuralPlaceKind::Result);
        let input = machine.structural_parameters[0].place;
        machine.structural_parameters[0].structural_type = id(2);
        let fresh = PlaceId::new(3).unwrap();
        let operation = semantic_vocabulary::OperationId::new(1).unwrap();
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: fresh,
            kind: StructuralPlaceKind::OperationResult {
                producer: operation,
                structural_type: id(3),
            },
        });
        machine.blocks[0]
            .operations
            .push(terminal_psi::Operation::unsuspended(
                operation,
                terminal_psi::OperationResult::Structural(terminal_psi::SlabItem::new(
                    terminal_psi::StructuralOperationResult {
                        place: fresh,
                        structural_type: id(3),
                        multiplicity: StructuralMultiplicity::Affine,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    },
                )),
                terminal_psi::OperationKind::EstablishReference {
                    source: terminal_psi::StructuralArgument::whole(
                        input,
                        StructuralAccess::SharedBorrow,
                    ),
                    storage: None,
                },
            ));
        let place = PlaceId::new(30).unwrap();
        let target = BlockId::new(20).unwrap();
        let mut parameter = machine.structural_parameters[0].clone();
        parameter.place = place;
        parameter.structural_type = id(3);
        parameter.multiplicity = StructuralMultiplicity::Affine;
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: place,
            kind: StructuralPlaceKind::BlockParameter {
                block: target,
                position: 0,
            },
        });
        machine.blocks[0].terminator = Terminator::Jump {
            edge: EdgeId::new(1).unwrap(),
            target,
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: vec![terminal_psi::StructuralArgument::whole(
                fresh,
                StructuralAccess::Owned,
            )]
            .into(),
            cleanup_actions: Vec::new().into(),
        };
        let mut block = Block::plain(
            target,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(2).unwrap(),
                cleanup_actions: vec![TerminalAffineCleanupAction::DiscardRoot(place)].into(),
            },
        );
        block.structural_parameters.push(parameter);
        machine.blocks.push(block);
        assert_eq!(
            ReturnSources::new(&machine)
                .unwrap()
                .validate_whole_discards(|id| terminal_psi::find_structural_type(&types, id)),
            Ok(())
        );
    }

    #[test]
    fn a_carried_permission_cannot_come_from_an_ordinary_copyable_input() {
        let mut types = types().to_vec();
        let mut reference = types[1].clone();
        reference.id = id(3);
        reference.shape = StructuralTypeShape::Reference {
            referent: id(2),
            access: StructuralAccess::SharedBorrow,
        };
        reference.descriptor_cleanup = true;
        types.push(reference);
        for multiplicity in [
            StructuralMultiplicity::Unrestricted,
            StructuralMultiplicity::Affine,
        ] {
            let mut machine = machine();
            machine.result = TerminalMachineResult::Unit;
            machine
                .structural_places
                .retain(|place| place.kind != StructuralPlaceKind::Result);
            let input = machine.structural_parameters[0].place;
            machine.structural_parameters[0].structural_type = id(3);
            machine.structural_parameters[0].multiplicity = multiplicity;
            let place = PlaceId::new(30).unwrap();
            let target = BlockId::new(20).unwrap();
            let mut parameter = machine.structural_parameters[0].clone();
            parameter.place = place;
            parameter.multiplicity = StructuralMultiplicity::Affine;
            machine.structural_places.push(StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::BlockParameter {
                    block: target,
                    position: 0,
                },
            });
            machine.blocks[0].terminator = Terminator::Jump {
                edge: EdgeId::new(1).unwrap(),
                target,
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: vec![terminal_psi::StructuralArgument::whole(
                    input,
                    StructuralAccess::Owned,
                )]
                .into(),
                cleanup_actions: Vec::new().into(),
            };
            let mut block = Block::plain(
                target,
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: EdgeId::new(2).unwrap(),
                    cleanup_actions: vec![TerminalAffineCleanupAction::DiscardRoot(place)].into(),
                },
            );
            block.structural_parameters.push(parameter);
            machine.blocks.push(block);
            assert_eq!(
                ReturnSources::new(&machine)
                    .unwrap()
                    .validate_whole_discards(|id| terminal_psi::find_structural_type(&types, id)),
                Err("an affine permission parameter receives other than its carrier"),
                "{multiplicity:?}"
            );
        }
    }

    #[test]
    fn an_owned_empty_return_is_typed_but_still_physically_returns() {
        let types = types();
        let query = Inhabitation::prepare(&TerminalContracts::new(&types)).unwrap();
        let machine = machine();
        let sources = ReturnSources::new(&machine).unwrap();
        let terminator = &machine.blocks[0].terminator;
        assert_eq!(sources.is_uninhabited_return(terminator, &query), Ok(true));
        sources
            .validate_return(&machine.result, terminator, &query)
            .unwrap();
        for expected in [
            TerminalMachineResult::Unit,
            TerminalMachineResult::Scalar(scalar(1)),
        ] {
            sources
                .validate_return(&expected, terminator, &query)
                .unwrap();
        }
        let mut module = TerminalModule::declarations();
        module.types.structural_types = types.to_vec();
        module.machines.push(machine);
        assert_eq!(
            crate::control_graph::normal_completion_possible(&module, module.machines[0].id),
            Ok(true)
        );
    }

    #[test]
    fn borrowed_unrelated_and_placeholder_roots_cannot_supply_an_empty_return() {
        let types = types();
        let query = Inhabitation::prepare(&TerminalContracts::new(&types)).unwrap();
        let mut machine = machine();
        for access in [
            StructuralAccess::SharedBorrow,
            StructuralAccess::MutableBorrow,
            StructuralAccess::WriteOnlyBorrow,
        ] {
            machine.structural_parameters[0].access = access;
            let sources = ReturnSources::new(&machine).unwrap();
            assert_eq!(
                sources.is_uninhabited_return(&machine.blocks[0].terminator, &query),
                Ok(false)
            );
            assert!(
                sources
                    .validate_return(
                        &TerminalMachineResult::Scalar(scalar(1)),
                        &machine.blocks[0].terminator,
                        &query
                    )
                    .is_err()
            );
        }
        machine.structural_parameters[0].access = StructuralAccess::Owned;
        machine.structural_parameters[0].structural_type = id(2);
        let sources = ReturnSources::new(&machine).unwrap();
        assert_eq!(
            sources.is_uninhabited_return(&machine.blocks[0].terminator, &query),
            Ok(false)
        );
        assert!(
            sources
                .validate_return(&machine.result, &machine.blocks[0].terminator, &query)
                .is_err()
        );
        for kind in [
            StructuralPlaceKind::Result,
            StructuralPlaceKind::ProviderAttachment {
                attachment: id(1),
                field: StructuralFieldId::new(1).unwrap(),
                boundary: BoundaryMachineId::new(1).unwrap(),
            },
        ] {
            machine.structural_places[0].kind = kind;
            let sources = ReturnSources::new(&machine).unwrap();
            assert!(
                sources
                    .is_uninhabited_return(&machine.blocks[0].terminator, &query)
                    .is_err()
            );
        }
    }

    #[test]
    fn scalar_return_sources_exclude_result_and_erased_placeholders() {
        let query = Inhabitation::prepare(&TerminalContracts::new([])).unwrap();
        let mut machine = machine();
        machine.parameters.push(scalar(1));
        machine.result = TerminalMachineResult::Scalar(scalar(2));
        machine.blocks[0].terminator = Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: ValueId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        };
        let sources = ReturnSources::new(&machine).unwrap();
        assert_eq!(
            sources.scalar_type(ValueId::new(1).unwrap()),
            Some(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE
            ))
        );
        assert_eq!(sources.scalar_type(ValueId::new(2).unwrap()), None);
        assert_eq!(sources.scalar_type(ValueId::new(99).unwrap()), None);
        sources
            .validate_return(&machine.result, &machine.blocks[0].terminator, &query)
            .unwrap();
        assert_eq!(
            sources.is_uninhabited_return(&machine.blocks[0].terminator, &query),
            Ok(false)
        );
        assert!(
            sources
                .validate_return(
                    &TerminalMachineResult::Unit,
                    &machine.blocks[0].terminator,
                    &query
                )
                .is_err()
        );
        machine.blocks[0].terminator = Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: ValueId::new(2).unwrap(),
            cleanup_actions: Vec::new().into(),
        };
        machine.erased_scalar_formals.push(scalar(2));
        let sources = ReturnSources::new(&machine).unwrap();
        assert_eq!(sources.scalar_type(ValueId::new(2).unwrap()), None);
        assert!(
            sources
                .validate_return(&machine.result, &machine.blocks[0].terminator, &query)
                .is_err()
        );
        machine.blocks[0].terminator = Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        };
        assert!(
            ReturnSources::new(&machine)
                .unwrap()
                .validate_return(&machine.result, &machine.blocks[0].terminator, &query)
                .is_err()
        );
    }

    #[test]
    fn repeated_sources_and_missing_large_ids_refuse_before_return_queries() {
        let types = types();
        let query = Inhabitation::prepare(&TerminalContracts::new(&types)).unwrap();
        let mut machine = machine();
        machine.parameters.extend([scalar(1), scalar(1)]);
        assert!(ReturnSources::new(&machine).is_err());
        machine.parameters.clear();
        let repeated = machine.structural_parameters[0].clone();
        machine.structural_parameters.push(repeated);
        assert!(ReturnSources::new(&machine).is_err());
        machine.structural_parameters.pop();
        machine.structural_places.push(machine.structural_places[0]);
        assert!(ReturnSources::new(&machine).is_err());
        machine.structural_places.pop();
        machine.blocks[0].terminator = Terminator::ReturnStructural {
            edge: EdgeId::new(1).unwrap(),
            source: PlaceId::new(u64::MAX).unwrap(),
            returned_claims: Vec::new(),
            cleanup_actions: Vec::new().into(),
        };
        assert!(
            ReturnSources::new(&machine)
                .unwrap()
                .is_uninhabited_return(&machine.blocks[0].terminator, &query)
                .is_err()
        );
    }
}
