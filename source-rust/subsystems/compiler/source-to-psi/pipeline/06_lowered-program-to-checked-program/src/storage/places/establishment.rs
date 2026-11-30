//! Storage initialization, zero-establishment, minted obligation verification,
//! and entry-read resolution.

use super::*;

impl<'a> Storage<'a> {
    /// Whether `operation` writes into storage that already holds a value: a
    /// scalar field store or a replacement of a field. A construction and a
    /// zero establishment make a value; they do not write into one.
    /// A call that borrows a place exclusively writes into the value above
    /// that place the same way.
    pub(crate) fn store(&self, operation: OperationId) -> Checked<bool> {
        let kind = &self
            .operation(operation, Construct::Operation(operation))?
            .kind;
        Ok(terminal_semantics::structural_qualifications::operation_writes_default_storage(kind))
    }

    pub(crate) fn zero_establishment(&self, operation: OperationId) -> Checked<bool> {
        Ok(matches!(
            self.operation(operation, Construct::Operation(operation))?
                .kind,
            OperationKind::EstablishZeroedStructural {}
        ))
    }

    /// The `requires` clauses a structural type's declaration states, in
    /// authored order. These are the goals of every `DataDomain` obligation,
    /// read from the module itself rather than from a table beside it.
    pub(super) fn clauses_of(
        &self,
        structural_type: StructuralTypeId,
        concerns: Construct,
    ) -> Checked<&'a [Proposition]> {
        Ok(self
            .declaration(structural_type, concerns)?
            .requires
            .as_slice())
    }

    /// The `requires` clauses of a declared structural type, or `None` when
    /// the module declares no such type.
    pub(super) fn declared_requires(
        &self,
        structural_type: StructuralTypeId,
    ) -> Option<&'a [Proposition]> {
        self.types
            .get(index(structural_type.get()))
            .filter(|declaration| declaration.id == structural_type)
            .map(|declaration| declaration.requires.as_slice())
    }

    /// The first declared case of the sum a zero value holds at `beneath`
    /// its root, when `beneath` is a path of the zero value: every case it
    /// passes through is the first declared case of its sum.
    /// data_and_literals.md: "The ordinary zero representation of a sum
    /// selects the first declared case and a recursively zeroed payload."
    pub(super) fn zero_case(
        &self,
        root: PlaceId,
        beneath: &[Segment],
        concerns: Construct,
    ) -> Checked<Option<StructuralCaseId>> {
        let first = |storage: &Self, length: usize| -> Checked<Option<StructuralCaseId>> {
            let prefix = Lineage {
                root,
                segments: beneath[..length].to_vec(),
            };
            let Shape::Typed(sum) = storage.shape(&prefix, concerns)? else {
                return Ok(None);
            };
            Ok(match &storage.declaration(sum, concerns)?.shape {
                StructuralTypeShape::Sum { cases } => cases.first().map(|case| case.id),
                _ => None,
            })
        };
        for (length, segment) in beneath.iter().enumerate() {
            if let Segment::Case(case) = segment
                && first(self, length)? != Some(*case)
            {
                return Ok(None);
            }
        }
        first(self, beneath.len())
    }

    /// Only runtime scalar storage is zero. Extents, reference crossings and
    /// representation views have their own meanings, even when shape() gives
    /// them a scalar type. Every sum prefix must select its zero case.
    pub(super) fn zero_scalar(
        &self,
        root: PlaceId,
        beneath: &[Segment],
        concerns: Construct,
    ) -> Checked<Option<ScalarType>> {
        let shape = self.shape_with(root, beneath, concerns, |at, segment| {
            Ok(match (at, segment) {
                (_, Segment::Field(_)) => true,
                (Shape::Typed(owner), Segment::Case(case)) => {
                    matches!(&self.declaration(*owner, concerns)?.shape,
                        StructuralTypeShape::Sum { cases } if cases.first().is_some_and(|first| first.id == *case))
                }
                (Shape::Typed(owner), Segment::FixedIndex(_) | Segment::RuntimeIndex { .. }) => {
                    matches!(self.declaration(*owner, concerns)?.shape, StructuralTypeShape::FixedArray { .. })
                }
                _ => false,
            })
        })?;
        Ok(match shape {
            Some(Shape::Scalar(scalar_type)) if !matches!(scalar_type, ScalarType::Callable(_)) => {
                Some(scalar_type)
            }
            _ => None,
        })
    }

    /// Translate only an already established scalar result. This supplies
    /// literal facts, never a made-up ValueId for custody or backing queries.
    pub(super) fn reached_scalar_term(
        &self,
        tables: &MachineTables,
        reached: Reached,
        concerns: Construct,
    ) -> Checked<Option<(ScalarTerm, ScalarType)>> {
        Ok(match reached {
            Reached::Value(value) => {
                let scalar_type = tables
                    .values
                    .checked(value, self.machine, concerns)?
                    .scalar_type;
                Some((ScalarTerm::value(value, scalar_type), scalar_type))
            }
            Reached::ErasedTerm(index) => {
                let term = tables
                    .erased_field_terms
                    .get(index)
                    .ok_or_else(|| self.foreign(concerns, "erased field term out of range"))?
                    .term
                    .clone();
                let scalar_type = term.scalar_type();
                Some((term, scalar_type))
            }
            Reached::Zero(scalar_type) => {
                let term = match scalar_type {
                    ScalarType::Boolean => ScalarTerm::Boolean(false),
                    ScalarType::Integer(integer) => ScalarTerm::Integer {
                        scalar_type: integer,
                        value: semantic_vocabulary::IntegerValue::for_sign(integer.sign(), 0)
                            .map_err(|_| self.foreign(concerns, "zero has no integer carrier"))?,
                    },
                    ScalarType::IeeeFloat(format) => ScalarTerm::IeeeFloatLiteral(match format {
                        semantic_vocabulary::IeeeFloatFormat::Binary32 => {
                            semantic_vocabulary::IeeeFloatValue::Binary32(0)
                        }
                        semantic_vocabulary::IeeeFloatFormat::Binary64 => {
                            semantic_vocabulary::IeeeFloatValue::Binary64(0)
                        }
                    }),
                    ScalarType::Callable(_) => return Ok(None),
                };
                Some((term, scalar_type))
            }
            _ => None,
        })
    }

    /// Checks that every operation's owed clauses each have exactly one
    /// `DataDomain` row: a clause no row names would be dropped in silence.
    pub(crate) fn owed_are_minted(&self, tables: &MachineTables) -> Checked<()> {
        let mut data_domain: Vec<(OperationId, ObligationId, u32)> = tables
            .obligations
            .iter()
            .filter_map(|(id, row)| match row.kind {
                ObligationKind::DataDomain { operation, clause } => Some((operation, id, clause)),
                _ => None,
            })
            .collect();
        data_domain.sort_unstable_by_key(|&(operation, id, _)| (operation, id));
        let mut named = Vec::new();
        for block in &self.lowered.blocks {
            for operation in &block.operations {
                let concerns = Construct::Operation(operation.id);
                let owed = self
                    .default_operations
                    .get(operation.id)
                    .ok_or_else(|| {
                        self.foreign(concerns, "default restoration has no operation row")
                    })?
                    .len();
                named.clear();
                named.resize(owed, false);
                let start = data_domain.partition_point(|&(owner, _, _)| owner < operation.id);
                let end = start
                    + data_domain[start..].partition_point(|&(owner, _, _)| owner == operation.id);
                for &(_, _, clause) in &data_domain[start..end] {
                    let slot = usize::try_from(clause)
                        .ok()
                        .and_then(|clause| named.get_mut(clause))
                        .ok_or_else(|| {
                            self.foreign(
                                concerns,
                                "a data requires obligation names no owed clause",
                            )
                        })?;
                    if std::mem::replace(slot, true) {
                        return Err(
                            self.foreign(concerns, "two obligations name one data requires clause")
                        );
                    }
                }
                if named.contains(&false) {
                    return Err(self.foreign(
                        concerns,
                        "an operation owes a data requires clause no obligation names",
                    ));
                }
            }
        }
        Ok(())
    }

    /// The read of an input's cell stated over that input as it arrived:
    /// `items[i]` for the cell `i` of a formal `items: @[u64; 2]`.
    /// The machine cannot write through a shared loan, so the cell holds its
    /// entry contents throughout the body, and a clause may name it even if
    /// no operation captures its index. A cell of a `@mutable` input holds
    /// its entry contents too wherever no write has reached the input
    /// (`EntryContents::Unwritten`): a forwarder that only passes the loan
    /// on reads at the call what its own entry clause named. `actual` is
    /// the input itself or a static or selected path below it; `path`
    /// continues from there.
    pub(crate) fn entry_read(
        &self,
        tables: &MachineTables,
        actual: &Lineage,
        path: &[semantic_vocabulary::ScalarReadProjection],
        ty: ScalarType,
        contents: EntryContents,
    ) -> Option<ScalarTerm> {
        use semantic_vocabulary::ScalarReadProjection as Projection;
        let input = terminal_psi::StructuralParameterDeclaration::find_by_place(
            &self.lowered.structural_parameters,
            actual.root,
        )?;
        let shared_view = self
            .declaration(input.structural_type, Construct::Machine)
            .ok()
            .is_some_and(|declared| {
                matches!(
                    declared.shape,
                    StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView {
                            access: Some(StructuralAccess::SharedBorrow),
                        }
                    ) | StructuralTypeShape::ElementView {
                        access: Some(StructuralAccess::SharedBorrow),
                        ..
                    }
                )
            });
        let held = match input.access {
            StructuralAccess::SharedBorrow => true,
            StructuralAccess::Owned if shared_view && !self.storage_ever_written(actual.root) => {
                true
            }
            StructuralAccess::MutableBorrow => contents == EntryContents::Unwritten,
            StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => false,
        };
        if !held || path.contains(&Projection::Extent) {
            return None;
        }
        let mut rebased = Vec::with_capacity(actual.segments.len() + path.len());
        for segment in &actual.segments {
            rebased.push(match *segment {
                Segment::Field(field) => {
                    Projection::from(CanonicalStructuralPathSegment::Field(field))
                }
                Segment::Case(case) => Projection::from(CanonicalStructuralPathSegment::Case(case)),
                Segment::FixedIndex(index) => {
                    Projection::from(CanonicalStructuralPathSegment::FixedIndex(index))
                }
                Segment::RuntimeIndex { selector } => Projection::Index(Box::new(
                    ScalarTerm::value(selector, tables.values.get(selector)?.scalar_type),
                )),
                _ => return None,
            });
        }
        rebased.extend_from_slice(path);
        let mut runtime_extents = Vec::new();
        let mut exclusive_crossing = false;
        let mut frozen_from = usize::MAX;
        let actual_type = terminal_semantics::structural_read_type_with_crossings(
            self.types.iter(),
            input.structural_type,
            &rebased,
            |position, extent| {
                if extent.is_none() {
                    runtime_extents.push(position);
                }
            },
            |position, access| {
                if access == StructuralAccess::SharedBorrow {
                    frozen_from = frozen_from.min(position);
                } else {
                    exclusive_crossing = true;
                }
            },
        )?;
        let shared_input = input.access == StructuralAccess::SharedBorrow
            || (shared_view && !self.storage_ever_written(actual.root));
        // A referent behind an exclusive stored reference may be written
        // through that reference without writing the input's own storage,
        // so it holds its entry contents only behind a shared input loan.
        if exclusive_crossing && !shared_input {
            return None;
        }
        // Storage of a runtime extent, such as a slice's elements, is named
        // here behind a shared loan. Behind a `@mutable` one, a callee lent
        // the view may write its elements without writing the descriptor
        // this input holds, so `held` cannot vouch for them: they are named
        // only when no write anywhere in the machine may reach the input's
        // storage, directly or through any captured backing.
        // Past a shared stored reference, the referent is held by that
        // reference's own loan: neither the body nor a callee can write it
        // while the carrier stands, so only the carrier's storage, before
        // that crossing, needs the input's stability. Whether the element
        // exists is the clause's own formation obligation, not something
        // this name asserts.
        let stable = shared_input
            || runtime_extents
                .iter()
                .all(|position| *position > frozen_from)
            || !self.storage_ever_written(actual.root);
        if actual_type != ty || !stable {
            return None;
        }
        ScalarTerm::structural_read(actual.root, rebased, ty).ok()
    }

    /// Whether any logged write in this machine, a call's write through a
    /// lent view included, may reach storage of `root`: its destination or
    /// any address its backing may select.
    pub(super) fn storage_ever_written(&self, root: PlaceId) -> bool {
        self.writes_reaching_root(root).next().is_some()
    }

    pub(super) fn writes_reaching_root(&self, root: PlaceId) -> impl Iterator<Item = &Logged> {
        self.log.iter().filter(move |row| {
            row.destination.root == root
                || row.backing.place.root == root
                || row
                    .backing
                    .possible_regions()
                    .any(|region| region.root == root)
        })
    }
}
