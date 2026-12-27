// We capture and rehome structural paths, sum cases, and owned contents between
// a caller and a component provider that have independent type/identity tables.

use semantic_vocabulary::{CanonicalStructuralPathSegment as Path, StructuralTypeId};
use terminal_psi::{StructuralArgument, StructuralTypeDeclaration, TerminalIdentityTable};

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::embedding::program::{ProgramDeclarations, TerminalProgram};
use crate::engine::execution::TerminalExecution;
use crate::storage::structural_storage::contents::{self, StorageLeafKind};
use crate::{
    TerminalBoundaryStorageValue, TerminalStorageContents, TerminalStructuralContents,
    TerminalStructuralValue,
};

impl TerminalExecution<'_> {
    pub(super) fn component_result_path(
        &self,
        child: &TerminalExecution<'_>,
        source: StructuralTypeId,
        destination: StructuralTypeId,
        path: &[terminal_psi::StructuralPathSegment],
    ) -> Result<(Vec<terminal_psi::StructuralPathSegment>, StructuralTypeId), TerminalInterpretError>
    {
        let mapping = ComponentContentsMapping {
            source_types: child.structural_types(),
            source_identities: &child.program.catalogs.identities,
            destination_types: self.structural_types(),
            destination_identities: &self.program.catalogs.identities,
        };
        let (path, _) =
            terminal_semantics::canonical_static_projection(child.structural_types(), source, path)
                .ok_or(malformed())?;
        let (path, _, leaf) = mapping.rehome_path(source, destination, &path)?;
        let storage = terminal_semantics::canonical_structural_storage_path(
            self.structural_types(),
            destination,
            &path,
        )
        .ok_or(malformed())?;
        Ok((storage, leaf))
    }

    pub(super) fn component_contents_mapping<'source, 'destination>(
        &'source self,
        provider: &'destination TerminalProgram<'_>,
    ) -> ComponentContentsMapping<'source, 'destination> {
        ComponentContentsMapping {
            source_types: self.structural_types(),
            source_identities: &self.program.catalogs.identities,
            destination_types: provider.program.structural_types(),
            destination_identities: &provider.program.catalogs.identities,
        }
    }

    pub(crate) fn receive_component_case(
        &self,
        provider: &TerminalProgram<'_>,
        result: &crate::TerminalAggregateValue,
        destination: StructuralTypeId,
    ) -> Result<crate::TerminalAggregateValue, TerminalInterpretError> {
        let mapping = ComponentContentsMapping {
            source_types: provider.program.structural_types(),
            source_identities: &provider.program.catalogs.identities,
            destination_types: self.structural_types(),
            destination_identities: &self.program.catalogs.identities,
        };
        let source = result.structural_type;
        let case = result.result_case.ok_or(malformed())?;
        let root = mapping.rehome(
            source,
            destination,
            TerminalBoundaryStorageValue {
                path: Vec::new(),
                contents: TerminalStorageContents::Case(case),
            },
        )?;
        let TerminalStorageContents::Case(received_case) = root.contents else {
            return Err(malformed());
        };
        let mut fields = Vec::with_capacity(result.fields.len());
        for field in &result.fields {
            let mut rooted_path = Vec::with_capacity(field.path.len() + 1);
            rooted_path.push(Path::Case(case));
            rooted_path.extend_from_slice(&field.path);
            let rooted = TerminalBoundaryStorageValue {
                path: rooted_path,
                contents: field.contents.clone(),
            };
            let mut received = mapping.rehome(source, destination, rooted)?;
            if received.path.first() != Some(&Path::Case(received_case)) {
                return Err(malformed());
            }
            received.path.remove(0);
            fields.push(received);
        }
        Ok(crate::TerminalAggregateValue {
            structural_type: destination,
            result_case: Some(received_case),
            fields,
        })
    }

    pub(crate) fn capture_component_contents(
        &self,
        argument: &StructuralArgument,
        value: &TerminalStructuralValue,
        argument_index: usize,
        provider: &TerminalProgram<'_>,
        destination_type: StructuralTypeId,
    ) -> Result<TerminalStructuralContents, TerminalInterpretError> {
        let description = contents::describe(self, value, argument.access, None)?;
        if description.requires_erased_establishment
            || description.leaves.iter().any(|leaf| {
                matches!(
                    leaf.kind,
                    StorageLeafKind::Opaque { .. } | StorageLeafKind::ByteField { .. }
                )
            })
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "component contents cannot manufacture opaque backing or erased custody",
            ));
        }
        let values = contents::capture_values(
            self,
            argument.place,
            value,
            None,
            None,
            argument.access,
            &description.leaves,
            &[],
            None,
        )?;
        let mapping = self.component_contents_mapping(provider);
        let mut values = values
            .into_iter()
            .map(|contents| mapping.rehome(value.structural_type, destination_type, contents))
            .collect::<Result<Vec<_>, _>>()?;
        if values.len() > 1 && !values.is_sorted_by(|left, right| left.path <= right.path) {
            values.sort_unstable_by(|left, right| left.path.cmp(&right.path));
        }
        Ok(TerminalStructuralContents {
            argument_index: u32::try_from(argument_index).map_err(|_| malformed())?,
            values,
        })
    }
}

pub(super) struct ComponentContentsMapping<'source, 'destination> {
    source_types: ProgramDeclarations<'source, StructuralTypeDeclaration>,
    source_identities: &'source TerminalIdentityTable, // Nominal names resolved here and re-looked up in `destination_identities`.
    destination_types: ProgramDeclarations<'destination, StructuralTypeDeclaration>,
    destination_identities: &'destination TerminalIdentityTable,
}

impl ComponentContentsMapping<'_, '_> {
    fn rehome(
        &self,
        source_type: StructuralTypeId,
        destination_type: StructuralTypeId,
        contents: TerminalBoundaryStorageValue,
    ) -> Result<TerminalBoundaryStorageValue, TerminalInterpretError> {
        let (path, source_type, destination_type) =
            self.rehome_path(source_type, destination_type, &contents.path)?;
        let contents = match contents.contents {
            value
            @ (TerminalStorageContents::Scalar { .. } | TerminalStorageContents::Bytes(_)) => value,
            TerminalStorageContents::Elements { .. } => {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "component contents cannot manufacture immutable sequence backing",
                ));
            }
            TerminalStorageContents::Case(case) => {
                let source = self.source_types.declaration(&source_type)?;
                let source = terminal_psi::find_structural_case(
                    source.shape.sum_cases().ok_or(malformed())?,
                    case,
                )
                .ok_or(malformed())?;
                let destination = self.destination_types.declaration(&destination_type)?;
                let destination = terminal_psi::structural_case_by_identity(
                    destination.shape.sum_cases().ok_or(malformed())?,
                    self.map_identity(source.identity)?,
                )
                .ok_or(malformed())?;
                self.check_owner(
                    source.declaration_identity,
                    destination.declaration_identity,
                )?;
                TerminalStorageContents::Case(destination.id)
            }
        };
        Ok(TerminalBoundaryStorageValue { path, contents })
    }

    // Walk both artifacts' structural type trees in lockstep by nominal
    // identity and owner declaration, refusing `Path::Referent` because
    // value-content transfer cannot cross a reference boundary.
    pub(super) fn rehome_path(
        &self,
        mut source_type: StructuralTypeId,
        mut destination_type: StructuralTypeId,
        source_path: &[Path],
    ) -> Result<(Vec<Path>, StructuralTypeId, StructuralTypeId), TerminalInterpretError> {
        let mut path = Vec::with_capacity(source_path.len());
        let mut source_case_fields = None;
        let mut destination_case_fields = None;
        let mut source = self.source_types.declaration(&source_type)?;
        let mut destination = self.destination_types.declaration(&destination_type)?;
        self.check_owner(
            source.declaration_identity,
            destination.declaration_identity,
        )?;
        if self.map_identity(source.identity)? != destination.identity {
            return Err(malformed());
        }
        for (position, segment) in source_path.iter().enumerate() {
            match segment {
                Path::Case(case) => {
                    if source_case_fields.is_some() {
                        return Err(malformed());
                    }
                    let source_case = terminal_psi::find_structural_case(
                        source.shape.sum_cases().ok_or(malformed())?,
                        *case,
                    )
                    .ok_or(malformed())?;
                    let identity = self.map_identity(source_case.identity)?;
                    let destination_case = terminal_psi::structural_case_by_identity(
                        destination.shape.sum_cases().ok_or(malformed())?,
                        identity,
                    )
                    .ok_or(malformed())?;
                    self.check_owner(
                        source_case.declaration_identity,
                        destination_case.declaration_identity,
                    )?;
                    path.push(Path::Case(destination_case.id));
                    source_case_fields = Some(source_case.fields.as_slice());
                    destination_case_fields = Some(destination_case.fields.as_slice());
                }
                Path::Field(field) => {
                    let source_fields = source_case_fields
                        .take()
                        .or_else(|| source.shape.direct_fields())
                        .ok_or(malformed())?;
                    let source_field = source_fields
                        .iter()
                        .find(|candidate| candidate.id == *field)
                        .ok_or(malformed())?;
                    let destination_fields = destination_case_fields
                        .take()
                        .or_else(|| destination.shape.direct_fields())
                        .ok_or(malformed())?;
                    let destination_field = terminal_psi::live_field_by_identity(
                        destination_fields,
                        self.map_identity(source_field.identity)?,
                    )
                    .ok_or(malformed())?;
                    self.check_owner(
                        source_field.declaration_identity,
                        destination_field.declaration_identity,
                    )?;
                    if source_field.relevance.is_erased() {
                        return Err(malformed());
                    }
                    path.push(Path::Field(destination_field.id));
                    match (
                        source_field.field_type.as_structural(),
                        destination_field.field_type.as_structural(),
                    ) {
                        (Some(next_source), Some(next_destination)) => {
                            source_type = next_source;
                            destination_type = next_destination;
                            source = self.source_types.declaration(&source_type)?;
                            destination = self.destination_types.declaration(&destination_type)?;
                            self.check_owner(
                                source.declaration_identity,
                                destination.declaration_identity,
                            )?;
                            if self.map_identity(source.identity)? != destination.identity {
                                return Err(malformed());
                            }
                        }
                        (None, None) if position + 1 == source_path.len() => {}
                        _ => return Err(malformed()),
                    }
                }
                Path::FixedIndex(element_index) => {
                    if source_case_fields.is_some() {
                        return Err(malformed());
                    }
                    let (
                        terminal_psi::StructuralTypeShape::FixedArray {
                            element: next_source,
                            length: source_length,
                        },
                        terminal_psi::StructuralTypeShape::FixedArray {
                            element: next_destination,
                            length: destination_length,
                        },
                    ) = (&source.shape, &destination.shape)
                    else {
                        return Err(malformed());
                    };
                    if source_length.literal() != destination_length.literal()
                        || !source_length
                            .literal()
                            .is_some_and(|length| *element_index < length)
                    {
                        return Err(malformed());
                    }
                    source_type = *next_source;
                    destination_type = *next_destination;
                    source = self.source_types.declaration(&source_type)?;
                    destination = self.destination_types.declaration(&destination_type)?;
                    self.check_owner(
                        source.declaration_identity,
                        destination.declaration_identity,
                    )?;
                    if self.map_identity(source.identity)? != destination.identity {
                        return Err(malformed());
                    }
                    path.push(*segment);
                }
                Path::Referent => {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "component contents cannot cross a reference",
                    ));
                }
            }
        }
        if source_case_fields.is_some() {
            return Err(malformed());
        }
        Ok((path, source_type, destination_type))
    }

    fn check_owner(
        &self,
        source: terminal_psi::TerminalIdentityIndex,
        destination: terminal_psi::TerminalIdentityIndex,
    ) -> Result<(), TerminalInterpretError> {
        if source.is_absent() && destination.is_absent() {
            return Ok(());
        }
        terminal_psi::NominalDeclarationIdentity::new(source)
            .same_identity_as(
                self.source_identities,
                &terminal_psi::NominalDeclarationIdentity::new(destination),
                self.destination_identities,
            )
            .then_some(())
            .ok_or(malformed())
    }

    fn map_identity(
        &self,
        identity: terminal_psi::TerminalIdentityIndex,
    ) -> Result<terminal_psi::TerminalIdentityIndex, TerminalInterpretError> {
        if identity.is_absent() {
            return Err(malformed());
        }
        let name = self.source_identities.text(identity).ok_or(malformed())?;
        let destination = self
            .destination_identities
            .index_of(name)
            .ok_or(malformed())?;
        self.check_owner(identity, destination)?;
        Ok(destination)
    }
}

#[cfg(test)]
pub(crate) mod tests;
