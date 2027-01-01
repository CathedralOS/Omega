// Links checked package-opening evidence on source projections, stores, and
// callback invocations to the emitted machine operations in `TerminalPackageCatalog`.
use crate::lower::Lowering;
use crate::read::field_openings::FieldOpening;
use arena::IdTable;
use semantic_vocabulary::{OperationId, StructuralFieldId, StructuralTypeId, ValueId};
use terminal_check_tables::Checked;
use terminal_psi::{
    StructuralArgument, TerminalPackageEvent, TerminalPackageOpening, TerminalPackageSite,
};
use typed_trees::package_openings::PackageOpeningHandle;

#[derive(Default)]
pub(in crate::lower) struct PackageUses {
    openings: Vec<Option<(PackageOpeningHandle, u32)>>, // Indexed by `PackageOpeningHandle::arena_index()`; maps to opening index in `packages.openings`.
    descriptors: IdTable<ValueId, Option<u32>>, // Maps a projected callback descriptor's SSA `ValueId` back to its opening index.
}

impl Lowering<'_> {
    fn package_opening(
        &mut self,
        source: FieldOpening,
        subject: StructuralArgument,
        record: StructuralTypeId,
    ) -> Checked<u32> {
        let slot = source.opening.arena_index() as usize;
        let opening = if let Some((handle, opening)) =
            self.package_uses.openings.get(slot).copied().flatten()
        {
            let existing = &self.packages.openings[opening as usize];
            // Another immutable reference can perform a later read of this
            // same source opening. The terminal checker resolves the actual
            // operand of each operation against the original storage.
            if handle != source.opening
                || existing.machine != self.id
                || existing.record != record
                || existing.witnesses != source.witnesses
            {
                return Err(self
                    .internal("one checked package opening denotes different machines or types"));
            }
            opening
        } else {
            let opening = self
                .packages
                .openings
                .len()
                .try_into()
                .map_err(|_| self.internal("too many package openings in one machine"))?;
            self.packages.openings.push(TerminalPackageOpening {
                machine: self.id,
                record,
                subject,
                witnesses: source.witnesses,
            });
            let handles = &mut self.package_uses.openings;
            if handles.len() <= slot {
                handles.resize(slot + 1, None);
            }
            handles[slot] = Some((source.opening, opening));
            opening
        };
        Ok(opening)
    }

    pub(in crate::lower) fn package_store_site(
        &mut self,
        source: FieldOpening,
        subject: StructuralArgument,
        record: StructuralTypeId,
        field: StructuralFieldId,
        operation: OperationId,
    ) -> Checked<()> {
        let opening = self.package_opening(source, subject, record)?;
        self.packages.sites.push(TerminalPackageSite {
            machine: self.id,
            operation,
            event: TerminalPackageEvent::Store { opening, field },
        });
        Ok(())
    }

    pub(in crate::lower) fn package_projection_site(
        &mut self,
        source: FieldOpening,
        subject: StructuralArgument,
        record: StructuralTypeId,
        field: StructuralFieldId,
        operation: OperationId,
        descriptor: Option<ValueId>,
    ) -> Checked<()> {
        let opening = self.package_opening(source, subject, record)?;
        self.packages.sites.push(TerminalPackageSite {
            machine: self.id,
            operation,
            event: TerminalPackageEvent::Project { opening, field },
        });
        if let Some(value) = descriptor {
            if self.tables.values.get(value).is_none() {
                return Err(self.internal("package descriptor has no value in this machine"));
            }
            let needed = value.get() as usize;
            let descriptors = &mut self.package_uses.descriptors;
            while descriptors.len() < needed {
                descriptors.push(None);
            }
            let Some(slot) = descriptors.get_mut(value) else {
                return Err(self.internal("package descriptor has no value in this machine"));
            };
            *slot = Some(opening);
        }
        Ok(())
    }

    pub(in crate::lower) fn package_invocation_site(
        &mut self,
        descriptor: ValueId,
        operation: OperationId,
    ) {
        if let Some(&opening) = self
            .package_uses
            .descriptors
            .get(descriptor)
            .and_then(Option::as_ref)
        {
            self.packages.sites.push(TerminalPackageSite {
                machine: self.id,
                operation,
                event: TerminalPackageEvent::Invoke { opening },
            });
        }
    }
}
