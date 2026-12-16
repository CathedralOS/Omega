//! A reference is the existing canonical permission descriptor, with its
//! exact referent and outer region. Its type establishes no backing or loan;
//! formation, use and completion must retain those separate obligations.
use crate::read::refuse_at;

use crate::body::{Qualification, RecordType, StorageShape, ValueType};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use semantic_vocabulary::MachineId;
use terminal_check_tables::{Checked, Refusal};
use terminal_psi::StructuralAccess;

use crate::read::{Program, places::RecordSource};
use crate::{SourceOrigin, Unserved};

/// Refuses a broken Stage 03/04 typed-tree handoff or internal stage-05 table
/// invariant rather than reporting it as an unimplemented language feature.
fn foreign(machine: MachineId, detail: impl Into<String>) -> Refusal {
    Refusal {
        reason: terminal_check_tables::RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Machine(
            machine,
            terminal_check_tables::Construct::Machine,
        ),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

impl Program<'_> {
    /// A placed access view (`LayoutStorage<T, L> in AccessDomain`) has its own
    /// `AccessView` referent carrier distinct from bare `LayoutStorage`. Include
    /// that carrier's identity so `@LayoutStorage<T, L>` and
    /// `@LayoutStorage<T, L> in AccessDomain` never collide on one reference
    /// identity in the same compilation unit.
    pub(in crate::read) fn reference_identity_for_referent(
        &self,
        identity: String,
        referent: semantic_vocabulary::StructuralTypeId,
    ) -> String {
        if self
            .access_views
            .iter()
            .any(|view| view.carrier == referent)
            && let Some(view_row) = self.records.get(referent)
        {
            format!("{identity} (access view {})", view_row.identity)
        } else {
            identity
        }
    }

    pub(in crate::read) fn reference_type(
        &mut self,
        machine: MachineId,
        reference: TypeReferenceHandle,
    ) -> Checked<Option<ValueType>> {
        let table = &self.typed.type_reference_table;
        if !table.contains_type_reference(reference) {
            return Err(foreign(
                machine,
                "reference without its retained type occurrence",
            ));
        }
        let TypeReferenceNode::Reference {
            referee, access, ..
        } = table.type_reference(reference)
        else {
            return Ok(None);
        };
        let (referee, access) = (*referee, *access);
        if !table.contains_type_reference(referee) {
            return Err(foreign(machine, "reference without its retained referent"));
        }
        // Slice descriptors keep their own length and backing operations.
        // They do not become an address to a pretend slice-sized object.
        if self
            .source_scope
            .slice_application(self.typed, reference)
            .map_err(|reason| foreign(machine, reason))?
            .is_some()
        {
            return Ok(None);
        }
        let access = match access {
            language_core::ReferenceAccess::Shared => StructuralAccess::SharedBorrow,
            language_core::ReferenceAccess::Mutable => StructuralAccess::MutableBorrow,
            language_core::ReferenceAccess::WriteOnly => StructuralAccess::WriteOnlyBorrow,
        };
        let retained_owner = table.operand_lifetime_owner(reference);
        let owner = if retained_owner.is_valid() {
            retained_owner
        } else {
            self.lifetime_owner
        };
        crate::read::places::reference_lifetime_declared(self.typed, machine, reference, owner)?;
        let occurrence = self
            .source_scope
            .carrier_identity_in_region_scope(self.typed, reference, owner)
            .and_then(|identity| self.typed.type_identity_text(identity))
            .filter(|identity| !identity.is_empty())
            .ok_or_else(|| {
                foreign(
                    machine,
                    "reference without its complete source type identity",
                )
            })?;
        let outer = self.borrowed_view_region(machine, reference, owner, &occurrence)?;
        let referent = self.value_type(machine, referee)?;
        let qualification = referent.qualification();
        // Both scalar and record referents share one bare carrier storage row
        // and carry their domains on the referent path. Lifetimes remain on
        // this use of the reference.
        let identity = crate::read::source_records::reference_storage_identity(
            self.typed,
            &self.source_scope,
            reference,
        )
        .filter(|identity| !identity.is_empty())
        .ok_or_else(|| foreign(machine, "reference without its declared storage identity"))?;
        let mut tuple = vec![outer];
        tuple.extend_from_slice(self.region_tuple(referent.regions()));
        let regions = self.intern_regions(tuple);
        let bare = referent.qualified(Qualification::NONE).ok_or_else(|| {
            refuse_at(
                machine,
                Unserved::Type("reference to a rigid value without storage"),
            )
        })?;
        let referent =
            self.storage_type(machine, table.unconstrained_type_reference(referee), bare)?;
        let shape = StorageShape::Reference { referent, access };
        let constant_input_owner = self.storage_constant_input_owner(machine, &shape)?;
        let identity = self.reference_identity_for_referent(identity, referent);
        let identity =
            crate::read::places::storage_identity_for_inputs(identity, constant_input_owner);
        if let Some((id, row)) = self
            .records_by_identity
            .get(&identity)
            .and_then(|candidates| {
                candidates.iter().find_map(|&id| {
                    self.record_sources
                        .get(id)
                        .is_some_and(|source| {
                            source
                                .constant_input_owner
                                .is_none_or(|owner| owner == machine)
                        })
                        .then(|| self.records.get(id).map(|row| (id, row)))
                        .flatten()
                })
            })
        {
            if row.shape != shape {
                return Err(foreign(
                    machine,
                    "one reference identity has different referent storage",
                ));
            }
            return Ok(Some(ValueType::Record(id, qualification, regions)));
        }
        let record_type = RecordType {
            multiplicity: if access == StructuralAccess::SharedBorrow {
                terminal_psi::StructuralMultiplicity::Unrestricted
            } else {
                terminal_psi::StructuralMultiplicity::Affine
            },
            cleanup: None,
            identity,
            shape,
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        };
        let source = RecordSource {
            constant_input_owner,
            declaration: symbols::SymbolHandle::invalid(),
            cleanup: None,
            application: Some(crate::source_state::SourceTypeApplication {
                reference,
                substitutions: Vec::new(),
                scope: self.source_scope.clone(),
            }),
            region_owner: owner,
            fields: Vec::new(),
            cases: Vec::new(),
            erased: Vec::new(),
        };
        let id = self.push_record_row(record_type, source);
        Ok(Some(ValueType::Record(id, qualification, regions)))
    }

    /// A written borrow retains every reference layer already present in its
    /// operand. Reading the place may then decide access and the base type.
    pub(in crate::read) fn require_borrow_layers(
        &mut self,
        machine: MachineId,
        argument: crate::source_state::expression::ExpressionHandle,
        mut wanted: ValueType,
        source: SourceOrigin,
    ) -> Checked<()> {
        let table = &self.typed.type_reference_table;
        let formed = self
            .typed
            .expression_table
            .constructed_value_type_reference(argument);
        if !table.contains_type_reference(formed) {
            return Ok(());
        }
        let TypeReferenceNode::Reference { referee, .. } =
            table.type_reference(table.unconstrained_type_reference(formed))
        else {
            return Ok(());
        };
        let mut supplied = *referee;
        while let TypeReferenceNode::Reference { referee, .. } =
            table.type_reference(table.unconstrained_type_reference(supplied))
        {
            // A borrowed slice keeps its length and backing in one descriptor.
            if self.is_borrowed_view(wanted)
                && self
                    .source_scope
                    .slice_application(self.typed, supplied)
                    .map_err(|reason| foreign(machine, reason))?
                    .is_some()
            {
                break;
            }
            let Some((referent, _)) = self.reference_referent(machine, wanted)? else {
                return Err(crate::reject(
                    machine,
                    source,
                    "this explicit borrow adds a reference layer beyond the destination type",
                ));
            };
            supplied = *referee;
            wanted = referent;
        }
        Ok(())
    }

    pub(in crate::read) fn reference_referent(
        &mut self,
        machine: MachineId,
        value: ValueType,
    ) -> Checked<Option<(ValueType, StructuralAccess)>> {
        let ValueType::Record(row, qualification, regions) = value else {
            return Ok(None);
        };
        let StorageShape::Reference { referent, access } = self.data_type(machine, row)?.shape
        else {
            return Ok(None);
        };
        let (_, nested) = self
            .region_tuple(regions)
            .split_first()
            .ok_or_else(|| foreign(machine, "reference without its outer lifetime"))?;
        let regions = self.intern_regions(nested.to_vec());
        let referent = match self.data_type(machine, referent)?.shape {
            StorageShape::PrimitiveScalar {
                scalar_type,
                qualification: stored,
            } => ValueType::Scalar(
                scalar_type,
                Qualification {
                    policy: qualification.policy.or(stored.policy),
                    domains: qualification.domains,
                },
            ),
            _ => ValueType::Record(referent, qualification, regions),
        };
        Ok(Some((referent, access)))
    }
    /// Form the same loan a call argument forms, retaining it in a first-class
    /// descriptor. The descriptor's actual lifetime comes from the captured
    /// source, never from the lifetime its destination hopes to receive.
    pub(in crate::read) fn borrow_value(
        &mut self,
        machine: MachineId,
        slots: &[crate::read::Slot],
        argument: crate::source_state::expression::ExpressionHandle,
        expected: ValueType,
        source: crate::SourceOrigin,
    ) -> Checked<crate::Expression> {
        if let Some(view) =
            self.borrowed_array_range(machine, slots, argument, Some(expected), source, None)?
        {
            return Ok(view);
        }
        let Some((referent, access)) = self.reference_referent(machine, expected)? else {
            if let Some(borrow) = self.typed.expression_table.borrow_expression(argument)
                && let Ok(place) = self.place(
                    machine,
                    slots,
                    borrow.target,
                    None,
                    crate::read::authority::Access::Borrow,
                )
                && let Some(actual) = place.result
                && let Some(rejection) = self.fixed_array_slice_rejection(
                    machine,
                    source,
                    expected,
                    actual,
                    Some(borrow.access),
                )
            {
                return Err(rejection);
            }
            return Err(crate::reject(
                machine,
                source,
                "borrow without a reference destination",
            ));
        };
        let ValueType::Record(row, _, _) = expected else {
            unreachable!()
        };
        let StorageShape::Reference {
            referent: storage, ..
        } = self.data_type(machine, row)?.shape
        else {
            unreachable!()
        };
        // The exact referent row owns its storage identity. A different
        // occurrence of the reference must never borrow the first one's
        // lexical owner, domain spelling or source type argument.
        let home = referent
            .scalar()
            .map(|_| {
                self.data_type(machine, storage)
                    .map(|row| row.identity.clone())
            })
            .transpose()?;
        let access = match access {
            StructuralAccess::SharedBorrow => language_core::ReferenceAccess::Shared,
            StructuralAccess::MutableBorrow => language_core::ReferenceAccess::Mutable,
            StructuralAccess::WriteOnlyBorrow => language_core::ReferenceAccess::WriteOnly,
            StructuralAccess::Owned => {
                return Err(foreign(
                    machine,
                    "reference descriptor with owned referent access",
                ));
            }
        };
        let formal = crate::Borrowed {
            proof_fields: Vec::new(),
            position: 0,
            access,
            referent: crate::body::BorrowedReferent::Value,
            regions: expected.regions(),
            home,
        };
        let (value, _) =
            self.lent_from(machine, slots, argument, None, &formal, referent, false)?;
        if !matches!(value.kind, crate::ExpressionKind::Borrow { .. }) {
            unreachable!()
        };
        // A view's loan result carries its chosen presentation; its backing
        // place retains the original type. Empty-value compatibility grants
        // no permission to reinterpret either storage type.
        let presented = self.borrowed_argument_type(machine, slots, &value, referent, &formal)?;
        if !self.same_type(presented, referent) {
            return Err(self.mistyped(
                machine,
                source,
                crate::read::rejections::Destination::Referent,
                Some(referent),
                presented,
                "reference formation changes its referent type",
            ));
        }
        self.finish_reference_value(machine, slots, value, expected, source)
    }

    /// The destination describes the view; its lifetime still comes from the
    /// actual place the ordinary loan reader captured. A recast changes only
    /// the presentation, so the next stage must judge its representation.
    pub(in crate::read) fn finish_reference_value(
        &mut self,
        machine: MachineId,
        slots: &[crate::read::Slot],
        mut value: crate::Expression,
        expected: ValueType,
        source: crate::SourceOrigin,
    ) -> Checked<crate::Expression> {
        let Some((referent, _)) = self.reference_referent(machine, expected)? else {
            return Err(foreign(
                machine,
                "reference formation without its destination descriptor",
            ));
        };
        let ValueType::Record(row, _, _) = expected else {
            unreachable!()
        };
        let crate::ExpressionKind::Borrow { place, .. } = &value.kind else {
            return Err(foreign(
                machine,
                "reference formation without its captured source",
            ));
        };
        let outer = self.formed_loan_regions(machine, slots, place)?;
        let mut tuple = self.region_tuple(outer).to_vec();
        tuple.extend_from_slice(self.region_tuple(referent.regions()));
        value.result = Some(ValueType::Record(
            row,
            referent.qualification(),
            self.intern_regions(tuple),
        ));
        value.source = source;
        Ok(value)
    }

    pub(in crate::read) fn loan_regions(
        &mut self,
        machine: MachineId,
        slots: &[crate::read::Slot],
        place: &crate::Expression,
    ) -> Checked<crate::body::Regions> {
        if let Some(value) = place.result
            && (self.is_borrowed_view(value) || self.direct_element_view_formal(slots, place))
        {
            let outer = *self
                .region_tuple(value.regions())
                .first()
                .ok_or_else(|| foreign(machine, "borrowed view without its backing lifetime"))?;
            return Ok(self.intern_regions(vec![outer]));
        }
        self.formed_loan_regions(machine, slots, place)
    }

    /// The region of a loan formed here of the storage `place` names: some
    /// region within that storage's, which the places the loan is given to
    /// decide (`regions::RegionVariable`). A view passed on is no new loan
    /// and keeps its own region (`loan_regions`).
    pub(in crate::read) fn formed_loan_regions(
        &mut self,
        machine: MachineId,
        slots: &[crate::read::Slot],
        place: &crate::Expression,
    ) -> Checked<crate::body::Regions> {
        let storage = self.storage_loan_regions(machine, slots, place)?;
        let within = *self
            .region_tuple(storage)
            .first()
            .ok_or_else(|| foreign(machine, "loan of storage without its lifetime"))?;
        let loan = self.loan_region(within);
        Ok(self.intern_regions(vec![loan]))
    }

    /// A dereference or a slice index crosses from the descriptor's home into
    /// its backing storage. An index into an owned array stays inside the home.
    fn projected_loan(
        &self,
        machine: MachineId,
        slots: &[crate::read::Slot],
        projection: &crate::Expression,
        descriptor: &crate::Expression,
    ) -> Checked<Option<(StructuralAccess, crate::body::Regions)>> {
        use crate::ExpressionKind;
        use terminal_psi::ByteSequenceCarrier::{BorrowedView, BoundedView};

        let is_referent = match projection.kind {
            ExpressionKind::Referent(_) => true,
            ExpressionKind::Index { .. } | ExpressionKind::ByteElement { .. } => false,
            _ => return Ok(None),
        };
        let Some(ValueType::Record(row, _, regions)) = descriptor.result else {
            return Err(foreign(
                machine,
                "loan projection without its declared descriptor",
            ));
        };
        let shape = &self.data_type(machine, row)?.shape;
        match (is_referent, shape) {
            (true, StorageShape::Reference { access, .. }) => Ok(Some((*access, regions))),
            (true, _) => Err(foreign(
                machine,
                "reference crossing through a different structural type",
            )),
            (
                false,
                StorageShape::ElementView { access, .. }
                | StorageShape::ByteSequence(BorrowedView { access } | BoundedView { access, .. }),
            ) => {
                if let Some(access) = access {
                    return Ok(Some((*access, regions)));
                }
                // An unqualified descriptor formal carries the caller's loan
                // separately from the underlying element type's region tuple.
                let invalid = || foreign(machine, "indexed view has no retained source access");
                let ExpressionKind::Slot(slot) = descriptor.kind else {
                    return Err(invalid());
                };
                let slot = slots.get(slot).ok_or_else(invalid)?;
                let access = match slot.borrowed.ok_or_else(invalid)? {
                    language_core::ReferenceAccess::Shared => StructuralAccess::SharedBorrow,
                    language_core::ReferenceAccess::Mutable => StructuralAccess::MutableBorrow,
                    language_core::ReferenceAccess::WriteOnly => StructuralAccess::WriteOnlyBorrow,
                };
                Ok(Some((access, slot.borrowed_regions)))
            }
            (false, _) => Ok(None),
        }
    }

    /// Borrowing a descriptor's home is distinct from borrowing the storage
    /// the descriptor views. Its backing lifetime cannot keep that home live.
    fn storage_loan_regions(
        &mut self,
        machine: MachineId,
        slots: &[crate::read::Slot],
        place: &crate::Expression,
    ) -> Checked<crate::body::Regions> {
        let mut captures = crate::read::storage_path::Captures::new(machine, &self.captures);
        let mut saved_capture = None;
        let mut crossing = None;
        let root = crate::read::storage_path::walk(
            place,
            |capture| {
                let subject = captures.resolve(capture)?;
                saved_capture = Some(capture);
                Ok(subject)
            },
            |projection, descriptor| {
                if crossing.is_none() {
                    crossing = self
                        .projected_loan(machine, slots, projection, descriptor)?
                        .map(|(_, regions)| regions);
                }
                Ok(())
            },
        )?;
        if let Some(regions) = crossing {
            let outer = *self.region_tuple(regions).first().ok_or_else(|| {
                foreign(machine, "reference crossing without its source lifetime")
            })?;
            return Ok(self.intern_regions(vec![outer]));
        }
        use crate::ExpressionKind;
        use crate::read::regions::{OwnedStorageRoot, Region};
        let root = match root.kind {
            ExpressionKind::Slot(root) => {
                let slot = &slots[root];
                if slot.borrowed.is_some() {
                    return Ok(slot.borrowed_regions);
                }
                OwnedStorageRoot::Binding(slot.symbol)
            }
            ExpressionKind::OwnedTemporary { occurrence, .. } => {
                OwnedStorageRoot::Temporary(occurrence)
            }
            // A computed match subject owns storage until its arm exits. For nested
            // captures the last one visited names the original producing occurrence.
            _ => {
                let capture = saved_capture.ok_or_else(|| {
                    foreign(machine, "reference formation without an exact storage root")
                })?;
                OwnedStorageRoot::Temporary(
                    self.typed
                        .expression_table
                        .value_capture(capture)
                        .subject
                        .into(),
                )
            }
        };
        let region = Region::Storage { machine, root };
        Ok(self.intern_regions(vec![region]))
    }

    /// Every reference crossing must retain the descriptor's own ceiling.
    /// Possessing its carrier never grants ownership of the backing.
    ///
    /// A carrier reached through storage this machine was lent shared is
    /// itself only observed: the shared loan of its holder is the parent of
    /// what is asked through it, and a `Read` parent rejects a mutable and a
    /// write-only child (loans.md, "Reborrow lineage and access"). So an
    /// exclusive reference inside a record held `@Carrier` grants no write.
    pub(in crate::read) fn reference_place_access(
        &self,
        machine: MachineId,
        slots: &[crate::read::Slot],
        place: &crate::Expression,
        requested: language_core::ReferenceAccess,
    ) -> Checked<bool> {
        let requested = match requested {
            language_core::ReferenceAccess::Shared => StructuralAccess::SharedBorrow,
            language_core::ReferenceAccess::Mutable => StructuralAccess::MutableBorrow,
            language_core::ReferenceAccess::WriteOnly => StructuralAccess::WriteOnlyBorrow,
        };
        let mut crossed = false;
        let mut captures = crate::read::storage_path::Captures::new(machine, &self.captures);
        let root = crate::read::storage_path::walk(
            place,
            |capture| captures.resolve(capture),
            |projection, descriptor| {
                if let Some((access, _)) =
                    self.projected_loan(machine, slots, projection, descriptor)?
                {
                    // loans.md, "Reborrow lineage and access": a `Read`
                    // parent rejects a mutable and a write-only child, and a
                    // `Write-only` parent a shared and a mutable one. So a
                    // place asked for more than the reference it is reached
                    // through grants is wrong in every program.
                    if !requested.admits_referent(access) {
                        return Err(reference_access_violation(
                            machine,
                            projection.source,
                            requested,
                            access,
                        ));
                    }
                    crossed = true;
                }
                Ok(())
            },
        )?;
        if let crate::ExpressionKind::Slot(holder) = root.kind
            && slots.get(holder).and_then(|slot| slot.borrowed)
                == Some(language_core::ReferenceAccess::WriteOnly)
            && (requested != StructuralAccess::WriteOnlyBorrow || crossed)
        {
            return Err(reference_access_violation(
                machine,
                place.source,
                requested,
                StructuralAccess::WriteOnlyBorrow,
            ));
        }
        if crossed
            && requested != StructuralAccess::SharedBorrow
            && let crate::ExpressionKind::Slot(holder) = root.kind
            && slots.get(holder).and_then(|slot| slot.borrowed)
                == Some(language_core::ReferenceAccess::Shared)
        {
            return Err(crate::reject(
                machine,
                place.source,
                format!(
                    "this place requires {} source access, and the reference it is reached \
                     through is held in storage lent shared: a shared loan admits no {} \
                     child, whatever a reference stored inside it grants",
                    access_named(requested),
                    access_named(requested),
                ),
            ));
        }
        Ok(crossed)
    }
}

/// The positioned rule for a place whose reference grants insufficient access.
pub(in crate::read) fn reference_access_violation(
    machine: MachineId,
    source: SourceOrigin,
    requested: StructuralAccess,
    granted: StructuralAccess,
) -> Refusal {
    crate::reject(
        machine,
        source,
        format!(
            "this place requires {} source access, and the reference it is reached through grants \
             {} access only: a reference admits no child with access it does not itself hold",
            access_named(requested),
            access_named(granted),
        ),
    )
}

/// An access as source spells it in a rejection.
const fn access_named(access: StructuralAccess) -> &'static str {
    match access {
        StructuralAccess::SharedBorrow => "shared",
        StructuralAccess::MutableBorrow => "mutable",
        StructuralAccess::WriteOnlyBorrow => "write-only",
        StructuralAccess::Owned => "owned",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_inputs::SourceMap;
    use crate::source_state::{
        TypedTrees,
        name::Identifier,
        types::{DomainConstraint, TypeConstraintNode},
    };
    use crate::source_symbols::SymbolTableBuilder;
    use source_admission::SourceOrigin;
    use source_text::{SourceSpan, Span};
    use std::{path::PathBuf, sync::Arc};
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn reference_and_sequence_storage_use_the_substituted_element_type() {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = symbols.insert_children(
            root,
            crate::source_symbols::builtin_type_symbols()
                .into_iter()
                .chain([(SymbolKind::Machine, SymbolNameRef::Static("borrow"))]),
        );
        let scalar_symbol = declarations
            .handles()
            .nth(
                symbols::BuiltinTypeAtom::Integer(
                    numerics::integer_carrier::FixedInteger::unsigned(32),
                )
                .ordinal(),
            )
            .unwrap();
        let owner = declarations.handles().next_back().unwrap();
        let parameter = symbols
            .insert_children(
                owner,
                [(SymbolKind::TypeParameter, SymbolNameRef::Static("T"))],
            )
            .handles()
            .next()
            .unwrap();
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        typed.push_machine(crate::source_state::machine::Machine {
            symbol: owner,
            lifetime_parameters: vec![Identifier::from("a")],
            ..Default::default()
        });
        let scalar = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: scalar_symbol,
            name: "u32".into(),
        });
        let referee = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: parameter,
            name: "T".into(),
        });
        let reference = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee,
                access: language_core::ReferenceAccess::Shared,
                lifetime: Some("a".into()),
            });
        let mut sequence_type = |element_type| {
            let slice = typed
                .type_reference_table
                .insert(TypeReferenceNode::Slice { element_type });
            typed
                .type_reference_table
                .insert(TypeReferenceNode::Reference {
                    referee: slice,
                    access: language_core::ReferenceAccess::Shared,
                    lifetime: Some("a".into()),
                })
        };
        let sequence = sequence_type(referee);
        let concrete_sequence = sequence_type(scalar);

        let id = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        program.lifetime_owner = owner;
        let scalar_value = ValueType::plain(program.scalar_type(id, scalar).unwrap());
        program.scope.push((parameter, scalar_value));
        program.source_scope = Arc::new(crate::source_state::SourceTypeScope {
            substitutions: vec![(parameter, scalar)],
            ..Default::default()
        });

        let Some(ValueType::Record(row, _, _)) = program.reference_type(id, reference).unwrap()
        else {
            unreachable!()
        };
        let StorageShape::Reference { referent, .. } = program.records.get(row).unwrap().shape
        else {
            unreachable!()
        };
        assert_eq!(
            program.records.get(referent).unwrap().identity,
            typed.normalized_type_identity_text(scalar)
        );
        let Some(ValueType::Record(sequence_row, _, _)) = program.view_type(id, sequence).unwrap()
        else {
            unreachable!()
        };
        let direct = crate::source_state::type_identity::applied_type_identity_in_region_scope(
            &typed,
            concrete_sequence,
            owner,
            owner,
            &[],
            &[],
        )
        .and_then(|identity| typed.type_identity_text(identity))
        .unwrap();
        assert_eq!(program.records.get(sequence_row).unwrap().identity, direct);
        assert!(matches!(
            program.records.get(sequence_row).unwrap().shape,
            StorageShape::ElementView { element, .. } if element == referent
        ));
        assert!(program.source_record_correspondence(id).unwrap().is_empty());

        // Removing a source scope must refuse even with the same stored bits.
        for row in [referent, sequence_row] {
            let source = program.record_sources.get_mut(row).unwrap();
            let scope = &mut source.application.as_mut().unwrap().scope;
            let original_scope = std::mem::take(scope);
            assert!(program.source_record_correspondence(id).is_err());
            program
                .record_sources
                .get_mut(row)
                .unwrap()
                .application
                .as_mut()
                .unwrap()
                .scope = original_scope;
        }
    }

    #[test]
    fn reference_occurrences_keep_their_own_domains_and_lifetime_owners() {
        // A receiving metadata model, not executable or domain authority.
        // Both declarations intentionally spell their parameter `a`.
        let text = "first second D E";
        let mut sources = SourceMap::default();
        let source = sources
            .add_with_metadata(
                PathBuf::from("package/references.omg"),
                text.into(),
                PathBuf::from("package"),
                semantic_vocabulary::PackageKeyIdentity::from_digest([42; 32]),
                SourceOrigin::User,
            )
            .source_id;
        let token = |name: &str| {
            let start = text.find(name).unwrap();
            SymbolNameRef::Source(SourceSpan::new(
                source,
                Span::new(start, start + name.len()),
            ))
        };
        let mut symbols = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let builtins = crate::source_symbols::builtin_type_symbols();
        let count = builtins.len();
        let declarations: Vec<_> = SymbolTableBuilder::child_handles(symbols.insert_children(
            root,
            builtins.into_iter().chain([
                (SymbolKind::Machine, token("first")),
                (SymbolKind::Machine, token("second")),
                (SymbolKind::Domain, token("D")),
                (SymbolKind::Domain, token("E")),
            ]),
        ))
        .collect();
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let first = declarations[count];
        let second = declarations[count + 1];
        for owner in [first, second] {
            typed.push_machine(crate::source_state::machine::Machine {
                symbol: owner,
                lifetime_parameters: vec![Identifier::from("a"), Identifier::from("b")],
                ..Default::default()
            });
        }
        let scalar = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: declarations[symbols::BuiltinTypeAtom::Integer(
                numerics::integer_carrier::FixedInteger::unsigned(32),
            )
            .ordinal()],
            name: Identifier::from("u32"),
        });
        let domains = [declarations[count + 2], declarations[count + 3]];
        let mut references = Vec::new();
        for (domain, name) in domains.into_iter().zip(["D", "E"]) {
            typed.push_domain_definition(crate::source_state::domain::DomainDefinition {
                symbol: domain,
                name: name.into(),
                subject_name: "self".into(),
                subject_symbol: symbols::SymbolHandle::invalid(),
                type_parameters: arena::HandleSpan::empty(),
                target_type: scalar,
                index_arguments: Vec::new(),
                is_public: false,
                cleanup_selection: None,
                alias: None,
                classification: None,
                predicate_presence: language_core::DomainPredicatePresence::Absent,
                facts: arena::HandleSpan::empty(),
                operators: arena::HandleSpan::empty(),
                content_projections: Vec::new(),
                semantic_id: Default::default(),
                semantic_roles: Default::default(),
                access_policy: None,
            });
            let constraints =
                typed
                    .type_reference_table
                    .insert_constraints([TypeConstraintNode::Domain(DomainConstraint {
                        symbol: domain,
                        name: name.into(),
                        ..Default::default()
                    })]);
            let qualified = typed
                .type_reference_table
                .insert(TypeReferenceNode::Constrained {
                    base_type: scalar,
                    constraints,
                });
            references.push(
                typed
                    .type_reference_table
                    .insert(TypeReferenceNode::Reference {
                        referee: qualified,
                        access: language_core::ReferenceAccess::Shared,
                        lifetime: Some("a".into()),
                    }),
            );
        }
        let TypeReferenceNode::Reference { referee, .. } =
            typed.type_reference_table.type_reference(references[0])
        else {
            unreachable!()
        };
        let referee = *referee;
        let mutable_reference = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee,
                access: language_core::ReferenceAccess::Mutable,
                lifetime: Some("a".into()),
            });
        let id = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        program.lifetime_owner = first;
        let d_first = program.reference_type(id, references[0]).unwrap().unwrap();
        let e_first = program.reference_type(id, references[1]).unwrap().unwrap();
        program.lifetime_owner = second;
        let d_second = program.reference_type(id, references[0]).unwrap().unwrap();
        let e_second = program.reference_type(id, references[1]).unwrap().unwrap();
        let ValueType::Record(row, _, _) = d_first else {
            unreachable!()
        };
        assert!(matches!(e_first, ValueType::Record(other, _, _) if other == row));
        assert!(matches!(d_second, ValueType::Record(other, _, _) if other == row));
        assert_ne!(d_first.qualification(), e_first.qualification());
        assert_ne!(d_first.regions(), d_second.regions());
        assert!(
            !program.agrees(Some(d_first), Some(e_first)),
            "a domain is not erased with the row"
        );
        assert!(
            !program.agrees(Some(d_first), Some(d_second)),
            "same spelling is not the same owner"
        );
        for (value, domain) in [
            (d_first, domains[0]),
            (d_second, domains[0]),
            (e_first, domains[1]),
            (e_second, domains[1]),
        ] {
            let (referent, _) = program.reference_referent(id, value).unwrap().unwrap();
            assert_eq!(
                referent
                    .qualification()
                    .domains
                    .members()
                    .collect::<Vec<_>>(),
                [crate::body::DomainInstance {
                    declaration: domain,
                    identity: program.typed.domain_definition(domain).unwrap().semantic_id,
                }]
            );
        }
        let mutable = program
            .reference_type(id, mutable_reference)
            .unwrap()
            .unwrap();
        assert!(
            !program.agrees(Some(d_second), Some(mutable)),
            "shared access cannot become mutable with the same referent"
        );
        assert!(program.source_record_correspondence(id).unwrap().is_empty());
        let StorageShape::Reference { referent, .. } = program.records.get(row).unwrap().shape
        else {
            unreachable!()
        };
        assert_eq!(
            program.records.get(referent).unwrap().identity,
            typed.normalized_type_identity_text(scalar)
        );
        let required_regions = program
            .own_regions(first)
            .into_iter()
            .map(|region| program.intern_regions(vec![region]))
            .collect::<Vec<_>>();
        let supplied_regions = program
            .own_regions(second)
            .into_iter()
            .map(|region| program.intern_regions(vec![region]))
            .collect::<Vec<_>>();
        let plain = ValueType::plain(program.scalar_type(id, scalar).unwrap());
        let signature = |regions: &[crate::body::Regions]| crate::Signature {
            operational: Default::default(),
            parameters: vec![plain, plain],
            erased: Vec::new(),
            borrowed: regions
                .iter()
                .enumerate()
                .map(|(position, regions)| crate::Borrowed {
                    proof_fields: Vec::new(),
                    position,
                    access: language_core::ReferenceAccess::Shared,
                    referent: crate::body::BorrowedReferent::Value,
                    regions: *regions,
                    home: Some("u32".into()),
                })
                .collect(),
            result: None,
            requires: Vec::new(),
            ensures: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            termination_premises: Vec::new(),
            content_ensures: Vec::new(),
            reaches: crate::Ceiling::Inferred,
            invokes: crate::Ceiling::Inferred,
            crashes: crate::CrashCeiling::DeclaredNone,
            termination: crate::Termination::Silent,
            ranking: None,
        };
        let required = signature(&required_regions);
        let supplied = signature(&supplied_regions);
        assert!(
            program
                .same_signature(id, &required, &supplied, second)
                .unwrap(),
            "alpha-renamed lifetime owners must correspond"
        );
        let mut wrong_access = supplied.clone();
        wrong_access.borrowed[0].access = language_core::ReferenceAccess::Mutable;
        assert!(
            !program
                .same_signature(id, &required, &wrong_access, second)
                .unwrap(),
            "signature matching must retain actual borrow access"
        );
        let mut wrong_relation = supplied;
        wrong_relation.borrowed[1].regions = wrong_relation.borrowed[0].regions;
        let refusal = program
            .same_signature(id, &required, &wrong_relation, second)
            .unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Violation
        );
        assert_eq!(refusal.detail, "call that gives one lifetime two regions");
    }

    #[test]
    fn reference_handoff_and_descriptor_invariants_reject_as_foreign_identity() {
        use terminal_check_tables::RefusalReason::ForeignIdentity;

        let mut typed = TypedTrees::default();
        let bad_referee = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: TypeReferenceHandle::invalid(),
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            });
        let machine = MachineId::new(1).unwrap();
        let origin = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let mut program = Program::new(&typed, false);

        // Missing or broken Stage 03/04 type references report ForeignIdentity.
        for handle in [TypeReferenceHandle::invalid(), bad_referee] {
            let refusal = program.reference_type(machine, handle).unwrap_err();
            assert_eq!(refusal.reason, ForeignIdentity);
        }

        // A Reference record row with no outer region rejects as ForeignIdentity.
        let scalar_row = program.push_record_row(
            RecordType {
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "u32".into(),
                shape: StorageShape::PrimitiveScalar {
                    scalar_type: semantic_vocabulary::ScalarType::Boolean,
                    qualification: Qualification::NONE,
                },
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            RecordSource {
                constant_input_owner: None,
                declaration: symbols::SymbolHandle::invalid(),
                cleanup: None,
                application: None,
                region_owner: symbols::SymbolHandle::invalid(),
                fields: Vec::new(),
                cases: Vec::new(),
                erased: Vec::new(),
            },
        );
        let ref_row = program.push_record_row(
            RecordType {
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "@bool".into(),
                shape: StorageShape::Reference {
                    referent: scalar_row,
                    access: StructuralAccess::SharedBorrow,
                },
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            RecordSource {
                constant_input_owner: None,
                declaration: symbols::SymbolHandle::invalid(),
                cleanup: None,
                application: None,
                region_owner: symbols::SymbolHandle::invalid(),
                fields: Vec::new(),
                cases: Vec::new(),
                erased: Vec::new(),
            },
        );
        let no_region_ref =
            ValueType::Record(ref_row, Qualification::NONE, crate::body::Regions::NONE);
        assert_eq!(
            program
                .reference_referent(machine, no_region_ref)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        let region = program.fresh_region();
        let valid_regions = program.intern_regions(vec![region]);
        let valid_ref = ValueType::Record(ref_row, Qualification::NONE, valid_regions);
        let non_borrow = crate::Expression {
            call_context: None,
            kind: crate::ExpressionKind::Boolean(true),
            result: Some(ValueType::plain(semantic_vocabulary::ScalarType::Boolean)),
            source: origin,
        };
        assert_eq!(
            program
                .finish_reference_value(
                    machine,
                    &[],
                    non_borrow.clone(),
                    ValueType::plain(semantic_vocabulary::ScalarType::Boolean),
                    origin,
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            program
                .finish_reference_value(machine, &[], non_borrow.clone(), valid_ref, origin)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            program
                .formed_loan_regions(machine, &[], &non_borrow)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
    }

    #[test]
    fn rigid_reference_type_refuses_as_unsupported() {
        use crate::source_state::{TypedTrees, name::Identifier, types::TypeReferenceNode};
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};
        use terminal_check_tables::RefusalReason::Unsupported;

        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            [(SymbolKind::Machine, SymbolNameRef::Static("owner"))],
        );
        let owner = children.handle_at(0);
        let param = symbols
            .insert_children(
                owner,
                [(SymbolKind::TypeParameter, SymbolNameRef::Static("T"))],
            )
            .handle_at(0);
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let machine_params =
            typed
                .data_type_parameters
                .insert_many([crate::source_state::data::TypeParameter {
                    symbol: param,
                    name: Identifier::generated("T"),
                    kind: crate::source_state::data::TypeParameterKind::Type,
                    ..Default::default()
                }]);
        typed.push_machine(crate::source_state::machine::Machine {
            symbol: owner,
            type_parameters: machine_params,
            lifetime_parameters: vec![Identifier::generated("a")],
            ..Default::default()
        });
        let rigid_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: param,
            name: Identifier::generated("T"),
        });
        let borrowed = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: rigid_ref,
                access: language_core::ReferenceAccess::Shared,
                lifetime: Some(Identifier::generated("a")),
            });
        let mut program = Program::new(&typed, false);
        let machine = program.reserve_row(owner).unwrap();
        program.lifetime_owner = owner;
        program.reading_schema = true;
        program.source_scope = std::sync::Arc::new(crate::source_state::SourceTypeScope {
            rigid_parameters: vec![param],
            ..Default::default()
        });
        program.scope.push((
            param,
            ValueType::Rigid(terminal_check_tables::values::RigidType(0)),
        ));

        let refusal = program.reference_type(machine, borrowed).unwrap_err();
        assert_eq!(refusal.reason, Unsupported);
        assert_eq!(
            refusal.detail,
            "type reference to a rigid value without storage"
        );
    }
}
