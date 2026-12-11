use crate::boundary::errors::{TerminalInterpretError, malformed};
use terminal_psi::{BoundaryMachineDeclaration, StructuralTypeDeclaration, TerminalMachine};

pub(crate) trait ProgramDeclaration {
    type Identity: Ord;
    fn identity(&self) -> &Self::Identity;
}

pub(crate) struct ProgramDeclarations<'storage, Declaration> {
    declarations: &'storage [Declaration],
    replacements: &'storage [Declaration],
}

impl<Declaration> Clone for ProgramDeclarations<'_, Declaration> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<Declaration> Copy for ProgramDeclarations<'_, Declaration> {}

// Each answer is the one a scan of `values()` gives: a canonical
// module declares each identity once, in order, and a replacement
// stands for the row with its identity.
impl<'storage> terminal_semantics::StructuralDeclarations<'storage>
    for ProgramDeclarations<'storage, StructuralTypeDeclaration>
{
    fn unique(
        &self,
        id: semantic_vocabulary::StructuralTypeId,
    ) -> Option<&'storage StructuralTypeDeclaration> {
        self.get(&id)
    }

    fn representation_view(
        &self,
        view: semantic_vocabulary::StructuralTypeId,
        stored: Option<semantic_vocabulary::ScalarType>,
    ) -> Option<&'storage StructuralTypeDeclaration> {
        terminal_semantics::representation_view_declaration(
            std::iter::once(self.get(&view)?),
            view,
            stored,
        )
    }

    fn inline_carrier(
        &self,
        field: &terminal_psi::StructuralFieldDeclaration,
    ) -> Option<&'storage StructuralTypeDeclaration> {
        if field.relevance.is_erased() {
            return None;
        }
        terminal_semantics::inline_carrier_declaration(
            std::iter::once(self.get(&field.inline_carrier?)?),
            field,
        )
    }

    fn leaf_declaration(
        &self,
        field_type: &terminal_psi::StructuralFieldType,
    ) -> Option<&'storage StructuralTypeDeclaration> {
        if let terminal_psi::StructuralFieldType::Structural(id) = field_type {
            return self.get(id);
        }
        field_type.leaf_declaration(self.values())
    }
}

impl<'storage, Declaration: ProgramDeclaration> ProgramDeclarations<'storage, Declaration> {
    pub(crate) const fn new(declarations: &'storage [Declaration]) -> Self {
        Self {
            declarations,
            replacements: &[],
        }
    }

    pub(crate) const fn with_replacements(
        declarations: &'storage [Declaration],
        replacements: &'storage [Declaration],
    ) -> Self {
        Self {
            declarations,
            replacements,
        }
    }

    pub(crate) fn get(&self, identity: &Declaration::Identity) -> Option<&'storage Declaration> {
        if !self.replacements.is_empty()
            && let Ok(position) = self
                .replacements
                .binary_search_by(|row| row.identity().cmp(identity))
        {
            return self.replacements.get(position);
        }
        let position = self
            .declarations
            .binary_search_by(|row| row.identity().cmp(identity))
            .ok()?;
        self.declarations.get(position)
    }

    pub(crate) fn declaration(
        &self,
        identity: &Declaration::Identity,
    ) -> Result<&'storage Declaration, TerminalInterpretError> {
        self.get(identity).ok_or(malformed())
    }

    pub(crate) fn values(
        &self,
    ) -> impl DoubleEndedIterator<Item = &'storage Declaration>
    + ExactSizeIterator
    + Clone
    + use<'storage, Declaration> {
        let replacements = self.replacements;
        self.declarations.iter().map(move |row| {
            if replacements.is_empty() {
                return row;
            }
            replacements
                .binary_search_by(|replacement| replacement.identity().cmp(row.identity()))
                .ok()
                .map_or(row, |position| &replacements[position])
        })
    }

    pub(crate) fn contains_key(&self, identity: &Declaration::Identity) -> bool {
        self.get(identity).is_some()
    }
}

impl<'storage> terminal_semantics::StructuralDeclarations<'storage>
    for &ProgramDeclarations<'storage, StructuralTypeDeclaration>
{
    fn unique(
        &self,
        id: semantic_vocabulary::StructuralTypeId,
    ) -> Option<&'storage StructuralTypeDeclaration> {
        (**self).unique(id)
    }

    fn representation_view(
        &self,
        view: semantic_vocabulary::StructuralTypeId,
        stored: Option<semantic_vocabulary::ScalarType>,
    ) -> Option<&'storage StructuralTypeDeclaration> {
        (**self).representation_view(view, stored)
    }

    fn inline_carrier(
        &self,
        field: &terminal_psi::StructuralFieldDeclaration,
    ) -> Option<&'storage StructuralTypeDeclaration> {
        (**self).inline_carrier(field)
    }

    fn leaf_declaration(
        &self,
        field_type: &terminal_psi::StructuralFieldType,
    ) -> Option<&'storage StructuralTypeDeclaration> {
        (**self).leaf_declaration(field_type)
    }
}

impl ProgramDeclaration for TerminalMachine {
    type Identity = semantic_vocabulary::MachineId;
    fn identity(&self) -> &Self::Identity {
        &self.id
    }
}

impl ProgramDeclaration for StructuralTypeDeclaration {
    type Identity = semantic_vocabulary::StructuralTypeId;
    fn identity(&self) -> &Self::Identity {
        &self.id
    }
}

impl ProgramDeclaration for BoundaryMachineDeclaration {
    type Identity = semantic_vocabulary::BoundaryMachineId;
    fn identity(&self) -> &Self::Identity {
        &self.id
    }
}
