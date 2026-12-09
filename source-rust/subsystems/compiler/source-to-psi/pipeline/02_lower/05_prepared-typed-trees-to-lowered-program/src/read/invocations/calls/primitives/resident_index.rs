//! The placement index of resident custody is the qualified type of its value.
#![deny(clippy::wildcard_enum_match_arm)]

use crate::read::refuse_at;

use super::{
    Checked, MachineId, Program, Qualification, SourceOrigin, TypeReferenceHandle, Unserved,
    identity,
};

impl Program<'_> {
    fn closed_resident_type(
        &mut self,
        id: MachineId,
        reference: TypeReferenceHandle,
    ) -> Checked<crate::body::ValueType> {
        let value = self.local_type(id, reference)?;
        if matches!(value, crate::body::ValueType::Rigid(_)) {
            return Err(refuse_at(
                id,
                Unserved::Call("resident placement needs a closed type index and value"),
            ));
        }
        Ok(value)
    }

    /// Read the canonical qualified type P and the resident value type T under
    /// the source frames that supplied them to initialization, extraction or a view.
    pub(in crate::read) fn resident_index(
        &mut self,
        id: MachineId,
        source: SourceOrigin,
        placement: TypeReferenceHandle,
        schema: TypeReferenceHandle,
    ) -> Checked<Qualification> {
        let typed = self.typed;
        let foreign = |reason| identity(id, reason);
        let placed = self.qualified_storage_placement(id, source, placement)?;
        let value = self.closed_resident_type(id, schema)?;
        let domains = placed.qualification().domains;
        // Record coordinates can differ between an imported type and the
        // same type inside a domain alias. Compare their source indices under
        // the frames that supplied them. Peel only outer qualifications:
        // a domain inside a generic argument still belongs to the carrier.
        let carrier = |mut ty: crate::source_state::SourceTypeApplication| loop {
            let base = typed
                .type_reference_table
                .unconstrained_type_reference(ty.reference);
            if base == ty.reference {
                return ty.scope.index_identity(typed, base);
            }
            ty = ty.scope.supplied_type_reference(typed, base).ok()?;
        };
        let supplied = self
            .source_scope
            .supplied_type_reference(typed, schema)
            .map_err(foreign)?;
        let index = self
            .source_scope
            .supplied_type_reference(typed, placement)
            .map_err(foreign)?;
        let supplied_reference = supplied.reference;
        let (Some(placed_carrier), Some(value_carrier)) = (carrier(index), carrier(supplied))
        else {
            return Err(foreign(
                "resident placement needs the closed source carriers of its index and value",
            ));
        };
        let semantic = value.qualification();
        if placed_carrier != value_carrier
            || placed.policy() != semantic.policy
            || !semantic.domains.is_subset_of(&domains)
        {
            return Err(crate::reject(
                id,
                source,
                format!(
                    "storage placement index `{}` does not qualify the supplied value type `{}`",
                    typed.display_type_reference_with_constraints(placement),
                    typed.display_type_reference_with_constraints(supplied_reference)
                ),
            ));
        }
        Ok(placed.qualification())
    }

    /// Even before the element type is known, an actual placement must
    /// carry a domain. This check establishes no membership on a value.
    pub(in crate::read) fn qualified_storage_placement(
        &mut self,
        id: MachineId,
        source: SourceOrigin,
        placement: TypeReferenceHandle,
    ) -> Checked<crate::body::ValueType> {
        let placed = self.closed_resident_type(id, placement)?;
        if placed.qualification().domains.is_empty() {
            return Err(crate::reject(
                id,
                source,
                format!(
                    "storage placement index `{}` must name a domain-qualified type",
                    self.typed
                        .display_type_reference_with_constraints(placement),
                ),
            ));
        }
        Ok(placed)
    }
}
