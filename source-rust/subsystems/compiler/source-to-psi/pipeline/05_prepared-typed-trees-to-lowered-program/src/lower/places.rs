/*
The place family of lowering: structural roots, projections interned on first
use, the forward write log, record construction, field reads, stores, whole
copies, affine transfers and local storage homes. This is where
`MachineTables::places` and `roots` and lowering's own write log
(`Lowering::writes`) are filled, in lockstep with the Terminal Psi operations
that create or change the storage.

Roots. One Terminal `PlaceId` and one `PlaceRow { origin: Root }` per record
formal, per operation that produces storage (a literal, a whole copy, a call
with a record result, the home of a local declared without an initializer)
and for a record machine's result place; `roots` maps the `PlaceId` to its
row. An affine named local reserves a distinct home and receives its
initializer through a checked whole store. A continuing transfer retains
an explicit continuation even when whole transport consumed its source home.
Projected moves leave a home whose residuals and retirement belong to its
normal continuation. A copy local can
retain its initializer's unrestricted root. ownership.md: "Parameter,
named-local, and call-result roots retain distinct establishment identities."

Projections. `r.a` is the row `(r, Segment::Field(a))`, found by binary
search of the parent's sorted `children` and pushed only when absent, so a
path names one `ExactPlaceId` however often it is used. ownership.md:
"Resolve every segment against the type reached by the previous segment".

The write log. Each row says what one operation stored and where, and
nothing else: lowering never asks what a place holds. The log is lowering
scratch: join reads and the naming of call-overwritten contents read it while
this machine is lowered, and it ends with the machine. It is not part of
`MachineTables`; the checker derives its own log from the operations.

- A literal writes `Content::Value(operand)` on each scalar field of its
  fresh root, and a scalar store writes it on the exact leaf it names.
- A whole copy writes one `Content::Overwritten` on its fresh root, and a
  record moved into a field (a record operand of a literal, a record stored
  into a field) writes one on that field's place. `Content` has no way to
  say "what that other place held", so the row states only that the place
  has new contents; the operation at the row's point names the source, and
  the checker resolves each leaf through it with the same walk it uses for
  a read (`terminal-psi-to-terminal-psi`, `places`).
- A case literal writes one `Content::Overwritten` on its fresh root, then
  `Content::Value(operand)` on each scalar payload leaf and one
  `Content::Overwritten` on each data payload field. No row can say which
  case the root was established as: `Content` has no such form, so the
  checker reads it from the establishing operation at the root's row, as it
  reads a copy's source.
- A call's record result is one `Content::Overwritten` on its root. Scalar
  leaves receive initial logical identities, not computed values: only the
  checked callee contract can state what those exact returned leaves hold.
- A data local declared without an initializer writes one
  `Content::Overwritten` on its fresh root and a constant zero on each
  scalar leaf of the zero value. A scalar local declared that way writes
  the zero constant its home is established with on that home
  (`local-without-initializer`: a builtin scalar admits zero, so the zero is
  an established value).
- What a formal holds at entry is not a write. It is one value per scalar
  leaf with `ValueOrigin::StorageContent { place, after: None }`. Clauses
  and operations request the leaves; final lowering names them in place order.
  A block formal binds a new snapshot on each arrival. A call that returns a
  result or an exclusive argument supplies a distinct `after: Some(call)`
  version. Later writes do not change a captured snapshot.
*/

#[path = "places_contents.rs"]
pub(crate) mod contents;

use crate::body::Qualification;
use arena::IdTable;
use semantic_vocabulary::{
    BlockId, DomainSemanticId, IntegerValue, MachineId, OperationId, PlaceId, ScalarType,
    StructuralCaseId, StructuralDomainId, StructuralPlaceKind, StructuralTypeId, ValueId,
};
use terminal_check_tables::bindings::{Content, PlaceOrigin, PlaceRow, Segment};
use terminal_check_tables::edges::Destination;
use terminal_check_tables::obligations::{ExecutionSite, Lender, ObligationKind};
use terminal_check_tables::values::ValueOrigin;
use terminal_check_tables::{
    Checked, Construct, ExactPlaceId, NumericId, ProgramPoint, Refusal, RefusalReason,
};
use terminal_psi::{
    NativeLayoutCatalog, NativeLayoutFieldIdentity, Operation, OperationKind, OperationResult,
    RecordFieldInitializer, RecordFieldValue, StructuralAccess, StructuralArgument,
    StructuralCaseDeclaration, StructuralCaseSuccessorEdge, StructuralDomainDeclaration,
    StructuralDomainPredicate, StructuralFieldDeclaration, StructuralFieldType,
    StructuralMultiplicity, StructuralOperationResult, StructuralPathSegment,
    StructuralRecordStorage, StructuralStoreDisposition, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalAffineCleanupAction, TerminalIdentityIndex, TerminalIdentityTable,
    TerminalIdentityTableBuilder, Terminator,
};
use terminal_semantics::CollectionExtent;

use super::{Evaluation, Lowering, Reached, Value};
use crate::body::{
    Body, Expression, ExpressionKind, RecordField, RecordType, Signature, Statement, StorageShape,
    Target, ValueType,
};
use crate::{SourceOrigin, Unpositioned, Unserved, refuse};

/// One row of lowering's write log, in program order: within a block, rows
/// are pushed in operation order.
///
/// `wiki/spec/language/dependent_values.md`: "Invalidate flow refinements atom
/// by atom on overlapping written places". Knowledge about the old value stays
/// true; the write changes which value `place` and every overlapping place
/// holds from `at` on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct WriteRow {
    pub place: ExactPlaceId,
    pub at: ProgramPoint,
    pub content: Content,
}

/// The module's record types as lowering needs them: the reader's table and,
/// beside it, the interned identity Terminal Psi's declarations and
/// structural paths name each field by.
pub(crate) struct Records<'a> {
    pub(crate) field_openings: crate::read::field_openings::FieldOpenings,
    types: &'a IdTable<StructuralTypeId, RecordType>,
    zero_eligibility: IdTable<StructuralTypeId, Result<(), ZeroEligibilityError>>,
    pub(crate) inhabitation: terminal_semantics::inhabitation::Inhabitation,
    /// Scalar homes retain their exact type identity and qualification. An
    /// array element of the same scalar width need not be the same home type.
    primitives: Vec<(ValueType, String, StructuralTypeId)>,
    /// The primitive storage for each scalar slot captured by a loan or
    /// assigned across control flow, in the body's slot order.
    slot_homes: IdTable<MachineId, Vec<Option<StructuralTypeId>>>,
    /// `field_identities[record][position]`: the field's index in the
    /// module's identity table. It is written into `StructuralLeafCopy`
    /// paths, which is the form Terminal Psi gives them; nothing compares it.
    pub(super) field_identities: IdTable<StructuralTypeId, Vec<TerminalIdentityIndex>>,
    /// `payload_identities[sum][case][position]`: the same for a payload
    /// field.
    payload_identities: IdTable<StructuralTypeId, Vec<Vec<TerminalIdentityIndex>>>,
}

#[derive(Clone, Copy)]
enum ZeroEligibilityError {
    Invalid(&'static str),
    Callable,
}

/// A declaration-only property shared by every zero construction in this
/// immutable owner. Unsupported types are recorded, not eagerly refused:
/// only an actual zero operation asks for its carrier's decision.
fn zero_eligibility(
    types: &IdTable<StructuralTypeId, RecordType>,
) -> IdTable<StructuralTypeId, Result<(), ZeroEligibilityError>> {
    use ZeroEligibilityError::{Callable, Invalid};
    fn dependencies(
        types: &IdTable<StructuralTypeId, RecordType>,
        id: StructuralTypeId,
    ) -> Result<Vec<StructuralTypeId>, ZeroEligibilityError> {
        let data = types
            .get(id)
            .ok_or(Invalid("zero carrier has no declaration"))?;
        match data.shape {
            StorageShape::TypeParameter(_) => {
                return Err(Invalid(
                    "zero initialization requires a specialized storage type",
                ));
            }
            StorageShape::Opaque | StorageShape::BorrowingOpaque { .. } => {
                return Err(Invalid(
                    "opaque initialization requires boundary-supplied contents",
                ));
            }
            StorageShape::AtomicCell(_) => return Ok(Vec::new()),
            StorageShape::PrimitiveScalar {
                scalar_type: ScalarType::Callable(_),
                ..
            } => return Err(Callable),
            StorageShape::PrimitiveScalar { .. } => return Ok(Vec::new()),
            StorageShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
                ..
            } => {
                return Ok(if length == 0 {
                    Vec::new()
                } else {
                    vec![element]
                });
            }
            StorageShape::FixedArray {
                element,
                length:
                    terminal_psi::ArrayExtent::Parameter { .. }
                    | terminal_psi::ArrayExtent::Application(_),
                qualification: Qualification::NONE,
            } => {
                let element = types
                    .get(element)
                    .ok_or(Invalid("zero carrier has no declaration"))?;
                return if element.requires.is_empty()
                    && matches!(
                        element.shape,
                        StorageShape::PrimitiveScalar {
                            qualification: Qualification::NONE,
                            ..
                        }
                    ) {
                    Ok(Vec::new())
                } else {
                    Err(Invalid(
                        "symbolic array zero requires an ungated scalar element",
                    ))
                };
            }
            StorageShape::FixedArray { .. } => {
                return Err(Invalid("zero array without a closed extent"));
            }
            StorageShape::ByteSequence(_) => {
                return Err(Invalid(
                    "byte view initialization requires actual readable backing",
                ));
            }
            StorageShape::ElementView {
                access: None | Some(StructuralAccess::SharedBorrow),
                ..
            } => return Ok(Vec::new()),
            StorageShape::ElementView { .. } => {
                return Err(Invalid("zero mutable sequence requires actual backing"));
            }
            StorageShape::Reference { .. } => {
                return Err(Invalid("a reference requires an established backing loan"));
            }
            StorageShape::Record(_) | StorageShape::Sum(_) => {}
        }
        let fields = data
            .cases()
            .first()
            .map_or_else(|| data.fields(), |case| case.fields.as_slice());
        let mut children = Vec::new();
        for field in fields {
            match field.value_type {
                ValueType::Rigid(_) => return Err(Invalid("a field of a rigid type")),
                ValueType::Scalar(ScalarType::Callable(_), _) => return Err(Callable),
                ValueType::Scalar(..) => {}
                ValueType::Record(nested, _, _) => {
                    let child = types
                        .get(nested)
                        .ok_or(Invalid("zero carrier has no declaration"))?;
                    if !matches!(child.shape, StorageShape::ByteSequence(carrier) if is_stored_view(carrier))
                    {
                        children.push(nested);
                    }
                }
            }
        }
        Ok(children)
    }
    enum Step {
        Visit(StructuralTypeId),
        Finish(StructuralTypeId, Vec<StructuralTypeId>),
    }
    let mut state = types.map(|_, _| 0u8);
    let mut results = types.map(|_, _| None);
    for root in types.keys() {
        let mut pending = vec![Step::Visit(root)];
        while let Some(step) = pending.pop() {
            match step {
                Step::Visit(id) => {
                    match state.get(id).copied() {
                        Some(2) => continue,
                        Some(1) => {
                            *results.get_mut(id).expect("active declaration exists") =
                                Some(Err(Invalid("zero construction has a recursive carrier")));
                            *state.get_mut(id).expect("active declaration exists") = 2;
                            continue;
                        }
                        Some(_) => {}
                        None => continue,
                    }
                    match dependencies(types, id) {
                        Err(error) => {
                            *results.get_mut(id).unwrap() = Some(Err(error));
                            *state.get_mut(id).unwrap() = 2;
                        }
                        Ok(children) => {
                            *state.get_mut(id).unwrap() = 1;
                            pending.push(Step::Finish(id, children.clone()));
                            pending.extend(children.into_iter().rev().map(Step::Visit));
                        }
                    }
                }
                Step::Finish(id, children) => {
                    if state.get(id) == Some(&2) {
                        continue;
                    }
                    let result = children.into_iter().try_for_each(|child| {
                        results
                            .get(child)
                            .copied()
                            .flatten()
                            .unwrap_or(Err(Invalid("zero carrier has no declaration")))
                    });
                    *results.get_mut(id).unwrap() = Some(result);
                    *state.get_mut(id).unwrap() = 2;
                }
            }
        }
    }
    results.map(|_, result| result.expect("every declared carrier was visited"))
}

/// What a module with these record types must declare: Terminal Psi's
/// structural type table, the identity table its rows index, and the native
/// layout catalog, which the decoder requires to list every record.
pub(crate) struct Declared<'a> {
    pub records: Records<'a>,
    pub identities: TerminalIdentityTable,
    pub structural_types: Vec<StructuralTypeDeclaration>,
    pub structural_domains: crate::qualifications::StructuralDomains,
    pub native_layouts: NativeLayoutCatalog,
}

/// The Terminal Psi declarations of the record types, in identity order.
///
/// Copy permission follows the declaration; affine plain data is never
/// promoted to copyable because its fields happen to be scalars.
/// `no_code_affine_cleanup`
/// because its "represented owned contents require no executable disposal"
/// and `descriptor_cleanup` because it is "a closed value containing only
/// owned storage and reference descriptors, with no nominal cleanup hook or
/// conserved claim" (`wiki/spec/terminal-psi/structural_access.md`); it owns
/// no linear claim and authors no layout.
///
/// A scalar local declared without an initializer is homed in a place of
/// primitive structural type, so each scalar type such a local has is
/// declared too, after the records, as the current pipeline declares it:
/// copyable, with no cleanup and no claim.
pub(crate) fn declare<'a, 'b>(
    entry: MachineId,
    types: &'a IdTable<StructuralTypeId, RecordType>,
    bodies: &'b IdTable<MachineId, Body>,
    signatures: impl Iterator<Item = &'b Signature>,
    byte_domains: &[crate::body::SourceByteDomain],
    typed_source: Option<&crate::source_state::TypedTrees>,
    mut identities: TerminalIdentityTableBuilder,
) -> Checked<Declared<'a>> {
    let mut field_identities = IdTable::default();
    let mut structural_types: Vec<StructuralTypeDeclaration> = Vec::with_capacity(types.len());
    // Scratch for this dependency-ordered construction only. The published
    // flag describes an intrinsic root, while this summary follows children.
    let mut potential_claims: Vec<bool> = Vec::with_capacity(types.len());
    let mut native_layouts = NativeLayoutCatalog::default();
    let mut payload_identities = IdTable::default();
    for (id, record) in types.iter() {
        let mut declare_fields = |declared: &[RecordField], case: Option<usize>| {
            let mut indexes = Vec::with_capacity(declared.len());
            let mut fields = Vec::with_capacity(declared.len());
            for field in declared {
                let identity = identities.intern(&field.identity);
                indexes.push(identity);
                let mut inline_carrier = None;
                let field_type = match field.value_type {
                    // The reader refuses a data type with such a field.
                    ValueType::Rigid(_) => {
                        return Err(refuse(
                            entry,
                            Construct::Machine,
                            Unserved::Type("generic data"),
                        ));
                    }
                    ValueType::Scalar(scalar_type, _) => StructuralFieldType::Scalar(scalar_type),
                    ValueType::Record(nested, _, _) => {
                        // A data type holds only types declared before it,
                        // so the table is acyclic and in dependency order.
                        if nested.get() >= id.get() {
                            return Err(refuse(
                                entry,
                                Construct::Machine,
                                Unserved::Type("record field of a later record type"),
                            ));
                        }
                        // Shared byte views use the inline byte-field vocabulary.
                        // An exclusive view instead transports its affine permission
                        // as an ordinary structural descriptor, like a typed view.
                        match types.get(nested).map(|row| &row.shape) {
                            Some(crate::StorageShape::AtomicCell(cell)) => {
                                inline_carrier = Some(nested);
                                StructuralFieldType::from(*cell)
                            }
                            Some(crate::StorageShape::ByteSequence(carrier))
                                if is_stored_view(*carrier) =>
                            {
                                // The view type the field was read as stays
                                // the carrier a copy of the descriptor has:
                                // it names the region the view is valid for.
                                inline_carrier = Some(nested);
                                // A view in a domain keeps its primitive
                                // predicates on the field's type, where every
                                // store into it is judged against them.
                                if field.byte_predicates.is_empty() {
                                    StructuralFieldType::ByteSequence(*carrier)
                                } else {
                                    StructuralFieldType::PredicateByteSequence {
                                        carrier: *carrier,
                                        predicates: field.byte_predicates,
                                    }
                                }
                            }
                            Some(crate::StorageShape::ByteSequence(
                                terminal_psi::ByteSequenceCarrier::BorrowedView {
                                    access: Some(StructuralAccess::MutableBorrow),
                                },
                            )) if field.byte_predicates.is_empty()
                                && field.value_type.qualification() == Qualification::NONE =>
                            {
                                StructuralFieldType::Structural(nested)
                            }
                            Some(crate::StorageShape::ByteSequence(_)) => {
                                return Err(refuse(
                                    entry,
                                    Construct::Machine,
                                    Unserved::Type("stored view that is not a shared byte view"),
                                ));
                            }
                            _ => StructuralFieldType::Structural(nested),
                        }
                    }
                };
                fields.push(StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier,
                    id: field.id,
                    identity,
                    relevance: language_core::BindingRelevance::Relevant,
                    field_type,
                    storage: None,
                });
            }
            // Each erased field keeps its row, in authored order among the
            // relevant ones, with its exact type identity and nothing else:
            // "Structural field rows retain authored relevance and exact
            // normalized type identity" (contracts.md). It has no storage,
            // and `indexes` names only the relevant fields the places use.
            for erased in record.erased.iter().filter(|erased| erased.case == case) {
                let row = StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: erased.id,
                    identity: identities.intern(&erased.identity),
                    relevance: language_core::BindingRelevance::Erased,
                    field_type: StructuralFieldType::Erased {
                        type_identity: identities.intern(&erased.type_identity),
                        scalar: (!erased.evidence)
                            .then(|| erased.value_type.scalar())
                            .flatten(),
                    },
                    storage: None,
                };
                fields.insert(erased.position.min(fields.len()), row);
            }
            Ok((indexes, fields))
        };
        let (indexes, fields) = declare_fields(record.fields(), None)?;
        let mut case_indexes = Vec::with_capacity(record.cases().len());
        let mut cases = Vec::with_capacity(record.cases().len());
        for (position, case) in record.cases().iter().enumerate() {
            let (indexes, fields) = declare_fields(&case.fields, Some(position))?;
            case_indexes.push(indexes);
            cases.push((case, fields));
        }
        field_identities.push(indexes);
        payload_identities.push(case_indexes);
        let shape = match &record.shape {
            crate::StorageShape::AtomicCell(cell) => StructuralTypeShape::AtomicCell(*cell),
            crate::StorageShape::Opaque => StructuralTypeShape::Opaque,
            crate::StorageShape::BorrowingOpaque { lifetime_count } => {
                StructuralTypeShape::BorrowingOpaque {
                    lifetime_count: *lifetime_count,
                }
            }
            crate::StorageShape::TypeParameter(_) => StructuralTypeShape::TypeParameter,
            crate::StorageShape::Record(_) => {
                // The natural layout row of a record with no authored layout:
                // no policy and no realization. Its nominal native identities
                // are left absent, as the current pipeline leaves any it cannot
                // supply; they serve the native layout review, which this route
                // does not reach. The decoder asks for a row per record and for
                // none per sum.
                native_layouts.insert(
                    id,
                    TerminalIdentityIndex::ABSENT,
                    TerminalIdentityIndex::ABSENT,
                    TerminalIdentityIndex::ABSENT,
                    fields.iter().map(|field| NativeLayoutFieldIdentity {
                        field: field.id,
                        declaration_identity: TerminalIdentityIndex::ABSENT,
                    }),
                    [],
                );
                StructuralTypeShape::Record {
                    fields,
                    storage: StructuralRecordStorage::Packed,
                }
            }
            crate::StorageShape::Sum(_) => StructuralTypeShape::Sum {
                cases: cases
                    .into_iter()
                    .map(|(case, fields)| StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: case.id,
                        identity: identities.intern(&case.identity),
                        fields,
                    })
                    .collect(),
            },
            crate::StorageShape::FixedArray {
                element, length, ..
            } => {
                if element.get() >= id.get() {
                    return Err(refuse(
                        entry,
                        Construct::Machine,
                        Unserved::Type("array element has no earlier storage type"),
                    ));
                }
                StructuralTypeShape::FixedArray {
                    element: *element,
                    length: *length,
                }
            }
            crate::StorageShape::PrimitiveScalar { scalar_type, .. } => {
                StructuralTypeShape::PrimitiveScalar(*scalar_type)
            }
            crate::StorageShape::ByteSequence(carrier) => {
                StructuralTypeShape::ByteSequence(*carrier)
            }
            crate::StorageShape::Reference { referent, access } => {
                if types.get(*referent).is_none() {
                    return Err(refuse(
                        entry,
                        Construct::Machine,
                        Unserved::Type("reference without its exact referent declaration"),
                    ));
                }
                StructuralTypeShape::Reference {
                    referent: *referent,
                    access: *access,
                }
            }
            crate::StorageShape::ElementView {
                element, access, ..
            } => {
                if element.get() >= id.get() {
                    return Err(refuse(
                        entry,
                        Construct::Machine,
                        Unserved::Type("sequence with an unresolved element"),
                    ));
                }
                StructuralTypeShape::ElementView {
                    element: *element,
                    access: *access,
                }
            }
        };
        let mut children = shape
            .direct_fields()
            .unwrap_or(&[])
            .iter()
            .chain(
                shape
                    .sum_cases()
                    .unwrap_or(&[])
                    .iter()
                    .flat_map(|case| &case.fields),
            )
            .filter_map(|field| match field.field_type {
                StructuralFieldType::Structural(child) => Some(child),
                _ => None,
            })
            .collect::<Vec<_>>();
        if let StructuralTypeShape::FixedArray { element, length } = &shape
            && length.literal() != Some(0)
        {
            children.push(*element);
        }
        // A bound describes the carrier's permitted uses, not whether its
        // unknown contents own claims or need executable cleanup.
        let parameter = matches!(shape, StructuralTypeShape::TypeParameter);
        let mut contains_claim = parameter && !record.is_copyable();
        let mut no_code = !parameter
            && record.multiplicity != StructuralMultiplicity::Linear
            && record.cleanup.is_none();
        let mut descriptor_cleanup = no_code;
        for child in children {
            let raw = usize::try_from(child.get() - 1).map_err(|_| {
                refuse(
                    entry,
                    Construct::Machine,
                    Unserved::Type("cleanup child identity"),
                )
            })?;
            let child = structural_types.get(raw).ok_or_else(|| {
                refuse(
                    entry,
                    Construct::Machine,
                    Unserved::Type("cleanup child declaration is not established"),
                )
            })?;
            contains_claim |= potential_claims[raw];
            no_code &= child.no_code_affine_cleanup;
            descriptor_cleanup &= child.descriptor_cleanup;
        }
        // Transparent compositions keep each member claim. A declared linear
        // leaf may establish its own logical obligation; generated arrays and
        // borrowed descriptors never manufacture one from their shape.
        let owns_linear_claim = terminal_semantics::owned_structure::intrinsic_claim_required(
            record.multiplicity,
            &shape,
            contains_claim,
        );
        potential_claims.push(owns_linear_claim || contains_claim);
        let nominal_cleanup =
            record
                .cleanup
                .as_ref()
                .map(|cleanup| terminal_psi::NominalCleanupSelection {
                    declaration: terminal_psi::NominalDeclarationIdentity::new(
                        identities.intern(&cleanup.declaration_identity),
                    ),
                    cleanup_machine: cleanup.machine,
                });
        structural_types.push(StructuralTypeDeclaration {
            declaration_identity: if parameter {
                identities.intern(&record.identity)
            } else {
                Default::default()
            },
            requires: record.requires.clone(),
            quotient_carrier: None,
            id,
            identity: identities.intern(&record.identity),
            owns_linear_claim,
            multiplicity: record.multiplicity,
            no_code_affine_cleanup: no_code,
            descriptor_cleanup,
            nominal_cleanup,
            shape,
            scalar_restriction: None,
        });
    }
    // Declare each scalar storage type once. Locals can need storage for
    // zero initialization, a loan, or an assignment on one incoming edge.
    // A borrowed formal already refers to its caller's storage.
    let mut homes: Vec<ScalarHomeDemand<'_>> = Vec::new();
    for signature in signatures {
        for borrowed in &signature.borrowed {
            if let Some(value_type @ ValueType::Scalar(..)) =
                signature.parameters.get(borrowed.position).copied()
            {
                homes.push(ScalarHomeDemand {
                    value_type,
                    identity: borrowed.home.as_ref(),
                    slot: None,
                });
            }
        }
    }
    for (machine, body) in bodies.iter() {
        for statement in &body.statements {
            statement_homes(statement, &body.slots, &mut |value_type, identity, slot| {
                homes.push(ScalarHomeDemand {
                    value_type,
                    identity,
                    slot: slot.map(|slot| (machine, slot)),
                });
            });
        }
    }
    let mut primitives: Vec<(ValueType, String, StructuralTypeId)> = types
        .iter()
        .filter_map(|(id, row)| match row.shape {
            crate::StorageShape::PrimitiveScalar {
                scalar_type,
                qualification,
            } => Some((
                ValueType::Scalar(scalar_type, qualification),
                row.identity.clone(),
                id,
            )),
            _ => None,
        })
        .collect();
    let mut slot_homes = bodies.map(|_, _| Vec::new());
    for ScalarHomeDemand {
        value_type,
        identity,
        slot,
    } in homes
    {
        let Some(home) = identity else {
            return Err(refuse(
                entry,
                Construct::Machine,
                Unserved::Spelling("scalar home without a type identity"),
            ));
        };
        let scalar_type = value_type.scalar().ok_or_else(|| {
            refuse(
                entry,
                Construct::Machine,
                Unserved::Type("a primitive home without a scalar type"),
            )
        })?;
        let mut matching = primitives
            .iter()
            .filter(|(_, identity, _)| identity == home);
        let home_type = if let Some((known, _, declared)) = matching.next() {
            if matching.next().is_some() || *known != value_type {
                return Err(refuse(
                    entry,
                    Construct::Machine,
                    Unserved::Type("a scalar home identity has conflicting declarations"),
                ));
            }
            *declared
        } else {
            let declared =
                declare_scalar_type(&mut structural_types, identities.intern(home), scalar_type)
                    .map_err(|reason| refuse(entry, Construct::Machine, Unserved::Type(reason)))?;
            primitives.push((value_type, home.clone(), declared));
            declared
        };
        if let Some((machine, slot)) = slot {
            let body = terminal_check_tables::row(bodies, machine, entry, Construct::Machine)?;
            let invalid = || {
                refuse(
                    machine,
                    Construct::Machine,
                    Unserved::Type("a scalar slot has conflicting home types"),
                )
            };
            if body.slots.get(slot) != Some(&value_type) {
                return Err(invalid());
            }
            let slots = slot_homes.get_mut(machine).ok_or_else(invalid)?;
            if slots.len() <= slot {
                slots.resize(slot + 1, None);
            }
            if slots[slot]
                .replace(home_type)
                .is_some_and(|earlier| earlier != home_type)
            {
                return Err(invalid());
            }
        }
    }
    let mut structural_domains = Vec::<StructuralDomainDeclaration>::new();
    let mut domain_bindings = Vec::new();
    let mut semantic_domains = Vec::<(TerminalIdentityIndex, DomainSemanticId)>::new();
    for source in byte_domains {
        let unavailable = |reason| refuse(entry, Construct::Machine, Unserved::Type(reason));
        let typed =
            typed_source.ok_or_else(|| unavailable("byte domain has no retained source owner"))?;
        let definition = typed
            .domain_definition_for_instance(source.source.declaration, source.source.identity)
            .ok_or_else(|| unavailable("byte domain lost its exact theory"))?;
        if crate::source_state::byte_predicates::byte_slice_domain_predicate(typed, definition)
            .map(|(_, predicate)| predicate)
            != Some(source.predicate)
            || !terminal_semantics::byte_predicate_carrier(structural_types.iter(), source.carrier)
        {
            return Err(unavailable(
                "byte domain does not match its source predicate and carrier",
            ));
        }
        if domain_bindings
            .iter()
            .any(|(owner, carrier, _)| *owner == source.source && *carrier == source.carrier)
        {
            return Err(unavailable(
                "byte domain repeats its source and carrier declaration",
            ));
        }
        let sources = source_admission::source_identity::toolchain_source_identities(
            typed.symbols.source_files(),
        )
        .or_else(|error| {
            if identities.is_invocation_scoped() {
                Ok(Vec::new())
            } else {
                Err(error)
            }
        })
        .map_err(|detail| terminal_check_tables::Refusal {
            reason: RefusalReason::Unsupported,
            site: terminal_check_tables::RefusalSite::Machine(entry, Construct::Machine),
            source_span: None,
            detail: format!("byte domain source identity: {detail}"),
            obligation: None,
        })?;
        let declaration =
            crate::qualifications::domain_identity(typed, &sources, source.source, &mut identities)
                .map_err(unavailable)?;
        let semantic_domain = match semantic_domains
            .iter()
            .find(|(known, _)| *known == declaration)
        {
            Some((_, id)) => *id,
            None => {
                let id = u64::try_from(semantic_domains.len())
                    .ok()
                    .and_then(|count| count.checked_add(1))
                    .and_then(DomainSemanticId::new)
                    .ok_or_else(|| unavailable("semantic byte domain identity overflow"))?;
                semantic_domains.push((declaration, id));
                id
            }
        };
        let carrier = structural_types
            .iter()
            .find(|row| row.id == source.carrier)
            .ok_or_else(|| unavailable("byte domain lost its carrier declaration"))?;
        let identity = byte_domain_identity(&mut identities, declaration, carrier.identity)
            .map_err(unavailable)?;
        if structural_domains
            .iter()
            .any(|row| row.identity == identity)
        {
            return Err(unavailable(
                "byte domains have competing qualified identities",
            ));
        }
        let id = u64::try_from(structural_domains.len())
            .ok()
            .and_then(|count| count.checked_add(1))
            .and_then(StructuralDomainId::new)
            .ok_or_else(|| unavailable("structural byte domain identity overflow"))?;
        let subject = PlaceId::new(1).expect("1 is nonzero");
        let subject_owner = typed
            .closed_data_definition(definition.target_type)
            .map_or(definition.symbol, |subject| subject.symbol);
        let subject_identity = crate::source_state::reflection::construction::schema_type_identity(
            typed,
            definition.target_type,
            subject_owner,
        )
        .map_err(|_| unavailable("byte domain lost its exact selected subject application"))?;
        structural_domains.push(StructuralDomainDeclaration {
            subject_identity: identities.intern(&subject_identity),
            // The shared access-plan publisher binds saved rules after the
            // exact callable declarations and their commitments exist.
            access_policy: None,
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: Some(StructuralDomainPredicate {
                subject,
                proposition: semantic_vocabulary::Proposition::Equal(
                    semantic_vocabulary::ScalarTerm::ByteSequencePredicate {
                        predicate: source.predicate,
                        root: subject,
                        path: Vec::new(),
                    },
                    semantic_vocabulary::ScalarTerm::Boolean(true),
                ),
            }),
            id,
            semantic_domain,
            identity,
            carrier: source.carrier,
            content_projection: None,
            byte_predicate: Some(source.predicate),
            establishment_routes: None,
        });
        domain_bindings.push((source.source, source.carrier, id));
    }
    // Scalar fields name a primitive contract, not a nominal storage row.
    // Nominate the canonical existing plain declaration for that contract
    // once, so a reference captures declared field storage rather than
    // manufacturing a carrier from its receiving type.
    let mut primitive_carriers = std::collections::BTreeMap::new();
    for declaration in &structural_types {
        if let StructuralTypeShape::PrimitiveScalar(scalar) = declaration.shape
            && declaration.scalar_restriction.is_none()
            && declaration.requires.is_empty()
            && declaration.is_copyable()
            && !declaration.owns_linear_claim
            && declaration.no_code_affine_cleanup
            && declaration.descriptor_cleanup
        {
            primitive_carriers
                .entry(scalar)
                .and_modify(|known: &mut StructuralTypeId| *known = (*known).min(declaration.id))
                .or_insert(declaration.id);
        }
    }
    for declaration in &mut structural_types {
        let (fields, cases): (
            &mut [StructuralFieldDeclaration],
            &mut [StructuralCaseDeclaration],
        ) = match &mut declaration.shape {
            StructuralTypeShape::Record { fields, .. } => (fields, &mut []),
            StructuralTypeShape::Sum { cases } => (&mut [], cases),
            StructuralTypeShape::Mixed { fields, cases, .. } => (fields, cases),
            _ => continue,
        };
        for field in fields
            .iter_mut()
            .chain(cases.iter_mut().flat_map(|case| &mut case.fields))
        {
            if field.inline_carrier.is_none()
                && let StructuralFieldType::Scalar(scalar) = field.field_type
            {
                field.inline_carrier = primitive_carriers.get(&scalar).copied();
            }
        }
    }
    Ok(Declared {
        records: Records {
            field_openings: Default::default(),
            types,
            zero_eligibility: zero_eligibility(types),
            inhabitation: terminal_semantics::inhabitation::Inhabitation::prepare(
                &crate::body::inhabitation::SourceContracts(types),
            )
            .map_err(|_| {
                refuse(
                    entry,
                    Construct::Machine,
                    Unserved::Type("incomplete declared type contracts for emptiness"),
                )
            })?,
            primitives,
            slot_homes,
            field_identities,
            payload_identities,
        },
        identities: identities.build(),
        structural_types,
        structural_domains: crate::qualifications::StructuralDomains {
            declarations: structural_domains,
            source_bindings: domain_bindings,
        },
        native_layouts,
    })
}

pub(crate) fn byte_domain_identity(
    identities: &mut TerminalIdentityTableBuilder,
    declaration: TerminalIdentityIndex,
    carrier: TerminalIdentityIndex,
) -> Result<TerminalIdentityIndex, &'static str> {
    let family = identities
        .text(declaration)
        .filter(|text| !text.is_empty())
        .ok_or("byte domain has no declaration identity")?;
    let carrier_text = identities
        .text(carrier)
        .filter(|text| !text.is_empty())
        .ok_or("byte domain has no carrier identity")?;
    // Lengths keep embedded separators in source or region names unambiguous.
    let text = StructuralDomainDeclaration::carrier_qualified_identity(
        &format!("{}:{family}", family.len()),
        &format!("{}:{carrier_text}", carrier_text.len()),
    );
    if identities.as_table().is_invocation_local(declaration)
        || identities.as_table().is_invocation_local(carrier)
    {
        identities.intern_invocation_local(&text)
    } else {
        Ok(identities.intern(&text))
    }
}

#[cfg(test)]
mod byte_domain_identity_tests {
    use super::*;

    #[test]
    fn qualified_domains_keep_constituent_boundaries_and_invocation_custody() {
        let mut identities = TerminalIdentityTableBuilder::default();
        let first_source = identities.intern("a@b");
        let first_carrier = identities.intern("c");
        let second_source = identities.intern("a");
        let second_carrier = identities.intern("b@c");
        let first = byte_domain_identity(&mut identities, first_source, first_carrier).unwrap();
        let second = byte_domain_identity(&mut identities, second_source, second_carrier).unwrap();
        assert_ne!(first, second, "a source name cannot absorb a carrier name");

        let mut invocation = TerminalIdentityTableBuilder::for_invocation();
        let local = invocation.intern_invocation_local("local domain").unwrap();
        let carrier = invocation.intern("view carrier");
        let qualified = byte_domain_identity(&mut invocation, local, carrier).unwrap();
        assert!(invocation.as_table().is_invocation_local(qualified));
        assert_eq!(
            byte_domain_identity(&mut invocation, local, carrier).unwrap(),
            qualified
        );
    }
}

/// The view represented by an inline byte field: a shared borrowed view.
fn is_stored_view(carrier: terminal_psi::ByteSequenceCarrier) -> bool {
    carrier
        == terminal_psi::ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        }
}

// Calling storage and scalar homes name the same primitive structural type.
// Publish it here once; a matching identity with another shape is a broken
// correspondence, never permission to relabel that existing declaration.
pub(crate) fn declare_scalar_type(
    types: &mut Vec<StructuralTypeDeclaration>,
    identity: TerminalIdentityIndex,
    scalar_type: ScalarType,
) -> Result<StructuralTypeId, &'static str> {
    if identity.is_absent() {
        return Err("primitive structural type has no exact identity");
    }
    let mut matching = types
        .iter()
        .filter(|declared| declared.identity == identity);
    if let Some(declared) = matching.next() {
        if matching.next().is_some()
            || declared.shape != StructuralTypeShape::PrimitiveScalar(scalar_type)
        {
            return Err("primitive structural type has ambiguous or different storage");
        }
        return Ok(declared.id);
    }
    append_scalar_type(types, identity, scalar_type)
}

fn append_scalar_type(
    types: &mut Vec<StructuralTypeDeclaration>,
    identity: TerminalIdentityIndex,
    scalar_type: ScalarType,
) -> Result<StructuralTypeId, &'static str> {
    let ordinal = u64::try_from(types.len())
        .ok()
        .and_then(|length| length.checked_add(1))
        .ok_or("structural type identity overflow")?;
    let id = StructuralTypeId::new(ordinal).ok_or("structural type identity overflow")?;
    types.push(StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id,
        identity,
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: true,
        nominal_cleanup: None,
        shape: StructuralTypeShape::PrimitiveScalar(scalar_type),
        scalar_restriction: None,
    });
    Ok(id)
}

struct ScalarHomeDemand<'b> {
    value_type: ValueType,
    identity: Option<&'b String>,
    slot: Option<(MachineId, usize)>,
}

/// Collect the scalar places a statement needs and the bindings that own them.
fn statement_homes<'b>(
    statement: &'b Statement,
    slots: &[ValueType],
    homes: &mut impl FnMut(ValueType, Option<&'b String>, Option<usize>),
) {
    match statement {
        Statement::Observe { value, .. }
        | Statement::Bind { value, .. }
        | Statement::Decompose { subject: value }
        | Statement::Evaluate {
            expression: value, ..
        } => expression_homes(value, slots, homes),
        Statement::Store {
            slot_home,
            destination,
            value,
            ..
        } => {
            if let (Some(home), ExpressionKind::Slot(slot), Some(value_type)) =
                (slot_home, &destination.kind, destination.result)
            {
                homes(value_type, Some(home), Some(*slot));
            }
            expression_homes(destination, slots, homes);
            expression_homes(value, slots, homes);
        }
        Statement::RegisterAccess { inputs, .. } => {
            for input in inputs {
                expression_homes(input, slots, homes);
            }
        }
        Statement::GlobalDescriptorTable { operand, .. } => {
            expression_homes(operand, slots, homes);
        }
        // A scalar local declared without an initializer is its own home.
        Statement::AssemblyAdjacent { .. } | Statement::AssemblyRegister { .. } => {}
        Statement::AssemblyGraph { blocks, .. } => {
            for block in blocks {
                for statement in &block.statements {
                    statement_homes(statement, slots, homes);
                }
            }
        }
        Statement::Declare { slot, home, .. } => {
            if let Some(value_type @ ValueType::Scalar(..)) = slots.get(*slot).copied() {
                homes(value_type, home.as_ref(), None);
            }
        }
        Statement::Witness { .. } | Statement::CaptureReference { .. } => {}
        Statement::Dispatch {
            subject,
            arms,
            default,
            ..
        } => {
            expression_homes(subject, slots, homes);
            for (selector, arm, _) in arms {
                if let Some(condition) = selector.condition.as_deref() {
                    expression_homes(condition, slots, homes);
                }
                target_homes(arm, slots, homes);
            }
            if let Some((arm, _)) = default {
                target_homes(arm, slots, homes);
            }
        }
        Statement::Arm { guard, target, .. } => {
            if let Some(guard) = guard.condition() {
                expression_homes(guard, slots, homes);
            }
            target_homes(target, slots, homes);
        }
    }
}

fn target_homes<'b>(
    target: &'b Target,
    slots: &[ValueType],
    homes: &mut impl FnMut(ValueType, Option<&'b String>, Option<usize>),
) {
    if let Target::Value(value) | Target::AssemblyReturn(_, value) = target {
        expression_homes(value, slots, homes);
    }
}

fn expression_homes<'b>(
    expression: &'b Expression,
    slots: &[ValueType],
    homes: &mut impl FnMut(ValueType, Option<&'b String>, Option<usize>),
) {
    match &expression.kind {
        ExpressionKind::TheoremApplication { .. } | ExpressionKind::Applied { .. } => {}
        ExpressionKind::Atomic(operation) => {
            for operand in operation.inputs() {
                expression_homes(operand, slots, homes);
            }
        }
        ExpressionKind::RegisterAccess { inputs, .. } => {
            for input in inputs {
                expression_homes(input, slots, homes);
            }
        }
        ExpressionKind::DescriptorControl(operation) => {
            for (input, _) in operation.inputs() {
                expression_homes(input, slots, homes);
            }
        }
        ExpressionKind::SavedSubject(_)
        | ExpressionKind::Integer(_)
        | ExpressionKind::WideInteger(_)
        | ExpressionKind::Float(_)
        | ExpressionKind::ErasedApplication(_)
        | ExpressionKind::ScalarApplication { .. }
        | ExpressionKind::ByteLiteral(_)
        | ExpressionKind::MachineValue { .. }
        | ExpressionKind::Zero
        | ExpressionKind::Boolean(_)
        | ExpressionKind::Slot(_) => {}
        ExpressionKind::Borrow { place, home, .. }
        | ExpressionKind::StorageLocation { place, home, .. } => {
            if let (Some(home), Some(value_type @ ValueType::Scalar(..))) = (home, place.result) {
                let slot = match place.kind {
                    ExpressionKind::Slot(slot) => Some(slot),
                    _ => None,
                };
                homes(value_type, Some(home), slot);
            }
            expression_homes(place, slots, homes);
        }
        ExpressionKind::OwnedTemporary { value: operand, .. }
        | ExpressionKind::Not(operand)
        | ExpressionKind::BitwiseNot(operand)
        | ExpressionKind::Cast(operand)
        | ExpressionKind::Requalify(operand)
        | ExpressionKind::Establish { operand, .. }
        | ExpressionKind::RequireValueIndices { operand, .. }
        | ExpressionKind::NativeBorrow { operand, .. }
        | ExpressionKind::EstablishAccessReference { place: operand, .. }
        | ExpressionKind::Referent(operand)
        | ExpressionKind::Field { base: operand, .. }
        | ExpressionKind::CollectionView { base: operand, .. }
        | ExpressionKind::CollectionFixedArray { base: operand, .. }
        | ExpressionKind::CollectionMeasure { base: operand, .. }
        | ExpressionKind::ByteSequencePredicate { base: operand, .. }
        | ExpressionKind::Payload { base: operand, .. }
        | ExpressionKind::IsCase {
            subject: operand, ..
        } => expression_homes(operand, slots, homes),
        ExpressionKind::PackedInteger {
            operands: elements, ..
        }
        | ExpressionKind::Array { elements } => {
            for element in elements {
                expression_homes(element, slots, homes);
            }
        }
        ExpressionKind::CollectionSubslice { base, start, end } => {
            for operand in std::iter::once(base.as_ref())
                .chain(start.as_deref())
                .chain(end.as_deref())
            {
                expression_homes(operand, slots, homes);
            }
        }
        ExpressionKind::Index { base, index } | ExpressionKind::ByteElement { base, index, .. } => {
            expression_homes(base, slots, homes);
            expression_homes(index, slots, homes);
        }
        ExpressionKind::Record { fields, .. } | ExpressionKind::Case { fields, .. } => {
            for (_, operand) in fields {
                expression_homes(operand, slots, homes);
            }
        }
        ExpressionKind::Block {
            statements, value, ..
        } => {
            for statement in statements {
                statement_homes(statement, slots, homes);
            }
            if let Some(value) = value {
                expression_homes(value, slots, homes);
            }
        }
        ExpressionKind::Match {
            subjects,
            arms,
            default,
            ..
        } => {
            for subject in subjects {
                expression_homes(&subject.value, slots, homes);
            }
            for (selector, arm) in arms {
                if let Some(condition) = selector.test() {
                    expression_homes(condition, slots, homes);
                }
                expression_homes(arm, slots, homes);
            }
            if let Some(arm) = default {
                expression_homes(arm, slots, homes);
            }
        }
        ExpressionKind::TestMembership {
            subject: left,
            predicate: right,
            ..
        }
        | ExpressionKind::Strict { left, right, .. }
        | ExpressionKind::ShortCircuit { left, right, .. } => {
            expression_homes(left, slots, homes);
            expression_homes(right, slots, homes);
        }
        ExpressionKind::Call {
            callee, arguments, ..
        } => {
            if let crate::body::CallTarget::Selected { callable, .. } = callee {
                expression_homes(callable, slots, homes);
            }
            for argument in arguments {
                expression_homes(argument, slots, homes);
            }
        }
    }
}

/// Keep the source loan's authority on the structural place it lends.
pub(crate) fn borrowed_access(access: language_core::ReferenceAccess) -> StructuralAccess {
    match access {
        language_core::ReferenceAccess::Shared => StructuralAccess::SharedBorrow,
        language_core::ReferenceAccess::Mutable => StructuralAccess::MutableBorrow,
        language_core::ReferenceAccess::WriteOnly => StructuralAccess::WriteOnlyBorrow,
    }
}

impl Records<'_> {
    /// The memberships every value of `record` carries. Each domain belongs
    /// to the exact storage its qualification describes.
    /// `wiki/spec/language/dependent_values.md`: "A data declaration's field
    /// qualifications and `requires` clauses define its default domain", so
    /// a field's domains are a property of every place of its owner, and the
    /// lowered form states them there rather than on the field.
    fn value_memberships(
        &self,
        record: StructuralTypeId,
        qualification: Qualification,
        qualifications: &crate::qualifications::Qualifications,
        machine: MachineId,
    ) -> Checked<Memberships> {
        let mut memberships = Memberships::default();
        self.collect_memberships(
            record,
            qualification,
            &mut Vec::new(),
            qualifications,
            machine,
            &mut memberships,
        )?;
        memberships.1.sort_unstable();
        memberships.1.dedup();
        Ok(memberships)
    }

    fn collect_memberships(
        &self,
        record: StructuralTypeId,
        qualification: Qualification,
        prefix: &mut Vec<StructuralPathSegment>,
        qualifications: &crate::qualifications::Qualifications,
        machine: MachineId,
        memberships: &mut Memberships,
    ) -> Checked<()> {
        // A data type cannot contain itself by value, so the walk is bounded
        // by its nesting; the bound only refuses a malformed table.
        if prefix.len() > 2 * self.types.len() + 2 {
            return Err(refuse(
                machine,
                Construct::Machine,
                Unserved::Type("data type contains itself by value"),
            ));
        }
        // Scalar homes live in their own roster and have no record fields.
        if self.types.get(record).is_none() && self.is_primitive_home(record) {
            memberships
                .0
                .extend(qualifications.structural(machine, record, qualification)?);
            return Ok(());
        }
        let declaration =
            terminal_check_tables::row(self.types, record, machine, Construct::Machine)?;
        // Byte descriptors retain their exact domain memberships too. Their
        // primitive predicates are established separately by the byte judgment;
        // this transport path neither erases membership nor proves its bytes.
        // A reference's source qualification belongs to its referent. The
        // same path also carries the referent's field qualifications.
        if let StorageShape::Reference { referent, .. } = declaration.shape {
            if let Some((value_type, _)) = self.primitive_types().find(|(_, id)| *id == referent) {
                // The scalar qualification catalog publishes the complete
                // referent type. A structural domain would name a different
                // carrier; accept the scalar row only on exact type agreement.
                if value_type.qualification() != qualification {
                    return Err(refuse(
                        machine,
                        Construct::Machine,
                        Unserved::Type(
                            "scalar reference differs from its qualified referent storage",
                        ),
                    ));
                }
                return Ok(());
            }
            prefix.push(StructuralPathSegment::Referent);
            self.collect_memberships(
                referent,
                qualification,
                prefix,
                qualifications,
                machine,
                memberships,
            )?;
            prefix.pop();
            return Ok(());
        }
        let domains = qualifications.structural(machine, record, qualification)?;
        if prefix.is_empty() {
            memberships.0.extend(domains);
        } else {
            memberships.1.extend(domains.into_iter().map(|domain| {
                terminal_psi::StructuralPathQualification {
                    path: prefix.clone(),
                    domain,
                }
            }));
        }
        if let StorageShape::FixedArray {
            element,
            qualification,
            ..
        }
        | StorageShape::ElementView {
            element,
            qualification,
            ..
        } = declaration.shape
        {
            prefix.push(StructuralPathSegment::AllElements);
            self.collect_memberships(
                element,
                qualification,
                prefix,
                qualifications,
                machine,
                memberships,
            )?;
            prefix.pop();
        }
        let mut members: Vec<(
            Option<StructuralCaseId>,
            &RecordField,
            TerminalIdentityIndex,
        )> = Vec::new();
        let missing = || {
            refuse(
                machine,
                Construct::Machine,
                Unserved::Type("a field has no declared identity"),
            )
        };
        for (position, field) in declaration.fields().iter().enumerate() {
            let identity = terminal_check_tables::row(
                &self.field_identities,
                record,
                machine,
                Construct::Machine,
            )?
            .get(position)
            .copied()
            .ok_or_else(missing)?;
            members.push((None, field, identity));
        }
        for (ordinal, case) in declaration.cases().iter().enumerate() {
            for (position, field) in case.fields.iter().enumerate() {
                let identity = terminal_check_tables::row(
                    &self.payload_identities,
                    record,
                    machine,
                    Construct::Machine,
                )?
                .get(ordinal)
                .and_then(|fields| fields.get(position))
                .copied()
                .ok_or_else(missing)?;
                members.push((Some(case.id), field, identity));
            }
        }
        for (case, field, identity) in members {
            let ValueType::Record(inner, qualification, _) = field.value_type else {
                continue;
            };
            let depth = prefix.len();
            if let Some(case) = case {
                prefix.push(StructuralPathSegment::Case(case));
            }
            prefix.push(StructuralPathSegment::Field(identity));
            self.collect_memberships(
                inner,
                qualification,
                prefix,
                qualifications,
                machine,
                memberships,
            )?;
            prefix.truncate(depth);
        }
        Ok(())
    }

    pub(crate) fn primitive_types(
        &self,
    ) -> impl Iterator<Item = (ValueType, StructuralTypeId)> + '_ {
        self.primitives
            .iter()
            .map(|(value_type, _, id)| (*value_type, *id))
    }

    fn is_primitive_home(&self, record: StructuralTypeId) -> bool {
        self.primitives
            .iter()
            .any(|(_, _, primitive)| *primitive == record)
    }

    pub(super) fn multiplicity(
        &self,
        record: StructuralTypeId,
        machine: MachineId,
    ) -> Checked<StructuralMultiplicity> {
        if self.is_primitive_home(record) {
            return Ok(StructuralMultiplicity::Unrestricted);
        }
        let record = terminal_check_tables::row(self.types, record, machine, Construct::Machine)?;
        Ok(record.multiplicity)
    }
    pub(super) fn slot_homes(
        &self,
        member: MachineId,
        machine: MachineId,
    ) -> Checked<&[Option<StructuralTypeId>]> {
        let homes =
            terminal_check_tables::row(&self.slot_homes, member, machine, Construct::Machine)?;
        Ok(homes)
    }

    /// Resolve the exact scalar home already published for this source type.
    pub(super) fn primitive(
        &self,
        value_type: ValueType,
        identity: Option<&str>,
        machine: MachineId,
    ) -> Checked<StructuralTypeId> {
        let mut matching = self
            .primitives
            .iter()
            .filter(|(known, home, _)| *known == value_type && Some(home.as_str()) == identity);
        let found = matching.next();
        if let Some((_, _, home)) = found
            && matching.next().is_none()
        {
            return Ok(*home);
        }
        Err(Refusal {
            reason: RefusalReason::ForeignIdentity,
            site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Machine),
            source_span: None,
            detail: String::from("a scalar place's exact primitive type is not uniquely declared"),
            obligation: None,
        })
    }
}

/// What a slot holds: a scalar slot the value bound to it, a record slot the
/// root place of the value its formal, initializer or last whole assignment
/// established, and a scalar local declared without an initializer the root
/// place that is its home.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Bound {
    UninitializedRegister,
    Scalar(ValueId),
    Record(PlaceId),
    Observed(usize),
    Home(PlaceId),
    /// An `[erased]` formal or local: the term it names. Nothing evaluates
    /// it and no runtime expression may read it.
    Erased(Witness),
}

/// The term an erased binding names, with its operands already formed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Witness {
    Application(usize),
    Value(ValueId, ScalarType),
    Integer(
        semantic_vocabulary::IntegerType,
        semantic_vocabulary::IntegerValue,
    ),
    Boolean(bool),
}

impl Witness {
    pub(super) fn term(
        self,
        applications: &[semantic_vocabulary::ScalarTerm],
    ) -> semantic_vocabulary::ScalarTerm {
        use semantic_vocabulary::ScalarTerm;
        match self {
            Self::Application(index) => applications[index].clone(),
            Self::Value(id, scalar_type) => ScalarTerm::Value { id, scalar_type },
            Self::Integer(scalar_type, value) => ScalarTerm::Integer { scalar_type, value },
            Self::Boolean(value) => ScalarTerm::Boolean(value),
        }
    }
}

/// One step of a path beneath a root: a field of the record `owner`, or the
/// payload field of one case of the sum `owner`. A payload step is two
/// segments of the place, `Case` then `Field`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Step {
    Referent {
        owner: StructuralTypeId,
    },
    Index {
        owner: StructuralTypeId,
        element: StructuralTypeId,
        selector: ValueId,
        fixed: Option<u64>,
    },
    Field {
        owner: StructuralTypeId,
        field: usize,
    },
    Payload {
        owner: StructuralTypeId,
        case: usize,
        field: usize,
    },
}

/// One dispatch arm the open block lies in. For a case arm: the sum place
/// the dispatch selected on, the case, and for each payload field in
/// declaration order the block parameter it arrived as, `None` for a data
/// payload field, which has no value identity. The wildcard arm has no case.
/// The parameters are cleared once a write or exclusive loan in the arm may
/// change the subject, since they hold its payload at dispatch time.
/// control_flow.md: "Selected payload fields become scalar parameters on
/// that case's edge before cleanup."
#[derive(Debug, Clone)]
pub(super) struct Chosen {
    capture: Option<(
        arena::Handle<crate::source_state::expression::CompletedValueCapture>,
        Located,
    )>,
    place: ExactPlaceId,
    case: Option<usize>,
    parameters: Vec<Option<ValueId>>,
}

impl Chosen {
    /// A join must reload any selected payload whose cached parameters were
    /// invalidated on an incoming path. Keep disjoint selections unchanged.
    pub(super) fn retain_invalidation(&mut self, incoming: &Self) {
        debug_assert_eq!(self.place, incoming.place);
        if incoming.parameters.is_empty() {
            self.parameters.clear();
        }
    }

    /// Fallthrough retains the saved subject's storage and lifetime, without
    /// granting any particular case or carrying a case's payload parameters.
    pub(super) fn without_case(&self) -> Self {
        Self {
            capture: self.capture.clone(),
            place: self.place,
            case: None,
            parameters: Vec::new(),
        }
    }

    /// A computed subject owns its complete temporary root, including any
    /// sibling fields outside the projected sum selected by this match.
    pub(super) fn temporary(&self) -> Option<PlaceId> {
        self.capture
            .as_ref()
            .and_then(|(_, at)| at.fresh.then_some(at.root))
    }
}

/// A captured call loan and the staging home, if evaluating the argument
/// created a descriptor value that its normal continuation must retire.
pub(super) struct Lent {
    pub argument: (PlaceId, Vec<Step>, StructuralAccess),
    pub place: ExactPlaceId,
    pub lender: Lender,
    pub temporary: Option<PlaceId>,
}

/// The storage a record-typed expression names, before anything is copied.
#[derive(Debug, Clone)]
pub(super) struct Located {
    root: PlaceId,
    place: ExactPlaceId,
    /// The steps from the root to the place.
    path: Vec<Step>,
    /// The record type of the place itself.
    record: StructuralTypeId,
    /// The root was produced by this expression's own operation, so no slot
    /// names it and it can be used as the value without a copy.
    fresh: bool,
}

type CaseSelection = (Vec<(BlockId, Chosen)>, Option<(BlockId, Chosen)>);

/// A structural root's whole-value domains and the projected domains of the
/// fields beneath it.
pub(super) type Memberships = (
    Vec<semantic_vocabulary::StructuralDomainId>,
    Vec<terminal_psi::StructuralPathQualification>,
);

/// An evaluated operand of a record literal.
#[derive(Clone, Copy)]
enum Operand {
    Scalar(ValueId),
    Record(PlaceId),
}

fn owned_result(
    place: PlaceId,
    record: StructuralTypeId,
    multiplicity: StructuralMultiplicity,
    (qualifications, projected_qualifications): Memberships,
) -> StructuralOperationResult {
    StructuralOperationResult {
        place,
        structural_type: record,
        multiplicity,
        qualifications,
        projected_qualifications,
        additional_input_qualifications: Vec::new(),
        qualification_establishments: Vec::new(),
        claims: Vec::new(),
    }
}

impl<'a> Lowering<'a> {
    pub(super) fn observe_membership(
        &mut self,
        subject: &Expression,
        domain: crate::body::DomainInstance,
        source: SourceOrigin,
    ) -> Evaluation<()> {
        use terminal_check_tables::obligations::MembershipSubject;
        let (question, at) = match subject.result {
            Some(ValueType::Scalar(..)) => {
                let value = continuing!(self.scalar(subject));
                let domain = self
                    .qualifications
                    .scalar_domain_id(domain)
                    .ok_or_else(|| self.internal("membership test lost its exact scalar domain"))?;
                (MembershipSubject::Scalar { value, domain }, self.here()?)
            }
            Some(ValueType::Record(_, qualification, _)) => {
                let value = continuing!(self.located(subject));
                let domain = self
                    .qualifications
                    .structural_domain_id(domain, value.record)
                    .ok_or_else(|| {
                        self.internal("membership test lost its exact structural domain")
                    })?;
                // Observe the completed place before this edge can retire its
                // owner. The ordinary shared capture keeps it live until the
                // test, including when an empty predicate needs no fields.
                let continuation = self.block(source);
                let site = ExecutionSite::Block(self.current()?);
                self.measure_indexed_views(value.root, &value.path, source)?;
                let path = self.storage_path(&value.path, site, source)?;
                let at = self.here()?;
                let held = self.memberships(value.record, qualification)?;
                self.forward_borrow(
                    continuation,
                    StructuralArgument {
                        place: value.root,
                        path,
                        access: StructuralAccess::SharedBorrow,
                    },
                    value.record,
                    held,
                    source,
                )?;
                (
                    MembershipSubject::Structural {
                        place: value.place,
                        domain,
                    },
                    at,
                )
            }
            _ => return Err(self.internal("membership test needs a runtime value")),
        };
        self.obligation(
            ObligationKind::ExecutableMembership { subject: question },
            at,
            source,
        );
        Ok(Reached::Value(()))
    }

    /// A complete pattern ends the wrapper at its captured place. It neither
    /// acquires another home nor copies or moves any component's contents.
    pub(super) fn decompose(&mut self, subject: &Expression) -> Evaluation<()> {
        let (root, steps, _, _) = continuing!(self.capture_place(subject));
        let operation = self.operation_identity(subject.source);
        let path =
            self.storage_path(&steps, ExecutionSite::Operation(operation), subject.source)?;
        self.emit(
            operation,
            None,
            OperationKind::DecomposeStructuralValue {
                subject: StructuralArgument {
                    place: root,
                    path,
                    access: StructuralAccess::Owned,
                },
            },
        )?;
        Ok(Reached::Value(()))
    }

    pub(super) fn record_type(&self, record: StructuralTypeId) -> Checked<&'a RecordType> {
        terminal_check_tables::row(self.records.types, record, self.id, Construct::Machine)
    }

    /// Whether a field of this type is a byte field of its record, holding
    /// a shared view's descriptor (`declare`).
    pub(super) fn is_stored_view(&self, record: StructuralTypeId) -> Checked<bool> {
        Ok(matches!(self.record_type(record)?.shape,
            StorageShape::ByteSequence(carrier) if is_stored_view(carrier)))
    }

    /// Mints a root place: its Terminal `PlaceId`, its row and its `roots`
    /// entry, all three by `push` so they stay the same integer.
    pub(super) fn root(
        &mut self,
        kind: StructuralPlaceKind,
        record: StructuralTypeId,
    ) -> Checked<(PlaceId, ExactPlaceId)> {
        let place: PlaceId = self.roots.push((kind, record));
        let exact = self.tables.places.push(PlaceRow {
            origin: PlaceOrigin::Root(place),
            children: Vec::new(),
        });
        if self.tables.roots.push(exact) != place {
            return Err(self.internal("a root place and its table row disagree"));
        }
        Ok((place, exact))
    }

    pub(super) fn exact_root(&self, place: PlaceId) -> Checked<ExactPlaceId> {
        terminal_check_tables::row(&self.tables.roots, place, self.id, Construct::Machine).copied()
    }

    fn project(&mut self, parent: ExactPlaceId, segment: Segment) -> Checked<ExactPlaceId> {
        terminal_check_tables::bindings::intern_projection(
            self.id,
            &mut self.tables.places,
            parent,
            segment,
        )
    }

    fn write(&mut self, place: ExactPlaceId, at: ProgramPoint, content: Content) -> Checked<()> {
        terminal_check_tables::row(&self.tables.places, place, self.id, Construct::Place(place))?;
        self.writes.push(WriteRow { place, at, content });
        self.touch_selected(place)
    }

    /// A store, move or exclusive loan reaching `place` may change any
    /// enclosing dispatch subject it overlaps, so that arm's payload block
    /// parameters no longer hold the subject's current payload. Later reads
    /// of the payload are ordinary `Case` reads the checker judges.
    /// structural_access.md: "A read is not equality with the initializer or
    /// a previous read: intervening stores and calls can change storage".
    fn touch_selected(&mut self, place: ExactPlaceId) -> Checked<()> {
        for position in 0..self.selected.len() {
            let chosen = &self.selected[position];
            if !chosen.parameters.is_empty() && self.may_touch(chosen.place, place)? {
                self.selected[position].parameters.clear();
            }
        }
        Ok(())
    }

    /// The root and segments that reach `place`, root first.
    fn lineage(&self, mut place: ExactPlaceId) -> Checked<(PlaceId, Vec<Segment>)> {
        let mut segments = Vec::new();
        loop {
            let row = self
                .tables
                .places
                .get(place)
                .ok_or_else(|| self.internal("an exact place has no row"))?;
            match row.origin {
                PlaceOrigin::Root(root) => {
                    segments.reverse();
                    return Ok((root, segments));
                }
                PlaceOrigin::Projection { parent, segment } => {
                    segments.push(segment);
                    place = parent;
                }
            }
        }
    }

    /// Whether a write to `place` may change `subject`, by the checker's own
    /// relation: distinct roots are distinct storage, and beneath one root
    /// `place_paths::may_overlap` decides.
    fn may_touch(&self, subject: ExactPlaceId, place: ExactPlaceId) -> Checked<bool> {
        let (subject_root, subject_path) = self.lineage(subject)?;
        let (root, path) = self.lineage(place)?;
        Ok(subject_root == root
            && terminal_semantics::storage::place_paths::may_overlap(&subject_path, &path))
    }

    /// Register a demanded scalar leaf. Logical identities are allocated in
    /// exact-place order after lowering, including leaves named only in clauses.
    fn initial_content(&mut self, leaf: ExactPlaceId, scalar_type: ScalarType) -> Checked<()> {
        let index = usize::try_from(leaf.get() - 1)
            .map_err(|_| self.internal("place identity exceeds the address space"))?;
        if self.demanded_contents.len() <= index {
            self.demanded_contents.resize(index + 1, None);
        }
        if self.demanded_contents[index].is_some_and(|previous| previous != scalar_type) {
            return Err(self.internal("a demanded storage leaf has two scalar types"));
        }
        self.demanded_contents[index] = Some(scalar_type);
        Ok(())
    }

    /// Register a sum whose case a clause may test at a boundary. As for a
    /// leaf, its names are allocated in exact-place order after lowering.
    fn initial_case(&mut self, sum: ExactPlaceId, sum_type: StructuralTypeId) -> Checked<()> {
        let index = usize::try_from(sum.get() - 1)
            .map_err(|_| self.internal("place identity exceeds the address space"))?;
        if self.demanded_cases.len() <= index {
            self.demanded_cases.resize(index + 1, None);
        }
        if self.demanded_cases[index].is_some_and(|previous| previous != sum_type) {
            return Err(self.internal("a demanded sum place has two types"));
        }
        self.demanded_cases[index] = Some(sum_type);
        Ok(())
    }

    /// Register the storage leaves a use or type contract observes. Calls and
    /// invocation entry supply identities only at independently checked boundaries.
    pub(super) fn name_contents(
        &mut self,
        place: ExactPlaceId,
        value_type: ValueType,
    ) -> Checked<()> {
        match value_type {
            ValueType::Rigid(_) => Err(self.internal("a field of a rigid type")),
            ValueType::Scalar(scalar_type, _) => self.initial_content(place, scalar_type),
            ValueType::Record(record, _, _) => {
                let data = self.record_type(record)?;
                let subject = terminal_check_tables::program::self_place()
                    .ok_or_else(|| self.internal("data subject identity"))?;
                for clause in &data.requires {
                    self.name_clause_contents(clause, &[(subject, place)], None)?;
                }
                if matches!(data.shape, StorageShape::FixedArray { .. }) {
                    return Ok(());
                }
                if let StorageShape::PrimitiveScalar { scalar_type, .. } = data.shape {
                    return self.initial_content(place, scalar_type);
                }
                if data.shape.descriptor_length_operation().is_some() {
                    let extent = self.project(place, Segment::Extent)?;
                    let scalar_type = ScalarType::Integer(
                        semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned,
                            64,
                        )
                        .expect("u64 is valid"),
                    );
                    return self.initial_content(extent, scalar_type);
                }
                for field in data.fields() {
                    let leaf = self.project(place, Segment::Field(field.id))?;
                    self.name_contents(leaf, field.value_type)?;
                }
                // Which case an input or call result holds is not known, so
                // the sum gets one name per case, and every payload leaf an
                // initial identity; the checker lets a read reach one only
                // where that case is established.
                if !data.cases().is_empty() {
                    self.initial_case(place, record)?;
                }
                for case in data.cases().iter().filter(|case| !case.fields.is_empty()) {
                    let payload = self.project(place, Segment::Case(case.id))?;
                    for field in &case.fields {
                        let leaf = self.project(payload, Segment::Field(field.id))?;
                        self.name_contents(leaf, field.value_type)?;
                    }
                }
                Ok(())
            }
        }
    }

    /// Register every leaf a `requires` clause names, for each data type a
    /// field access passes through on its way from `root` down `steps`. A
    /// clause such as `self.i <= 5 && self.j <= 4` is stated over all of
    /// its fields at once: the goal of a store into `i` names what `j`
    /// holds there, and what a formal held at entry is known under the
    /// clause only when each field it names has an entry value
    /// (`terminal-psi-to-terminal-psi`, `Storage::entry_type_premises`).
    /// The names stop at a runtime index or a case payload: neither has a
    /// fixed place an entry value could belong to.
    fn name_passed_clauses(&mut self, root: PlaceId, steps: &[Step]) -> Checked<()> {
        let subject = terminal_check_tables::program::self_place()
            .ok_or_else(|| self.internal("data subject identity"))?;
        let mut place = self.exact_root(root)?;
        for step in steps {
            let owner = match *step {
                Step::Field { owner, .. }
                | Step::Referent { owner }
                | Step::Index {
                    owner,
                    fixed: Some(_),
                    ..
                } => owner,
                Step::Index { fixed: None, .. } | Step::Payload { .. } => break,
            };
            let data = self.record_type(owner)?;
            for clause in &data.requires {
                self.name_clause_contents(clause, &[(subject, place)], None)?;
            }
            place = self.step(place, *step)?;
        }
        Ok(())
    }

    /// The declared field or payload field a step selects.
    fn declared(&self, step: Step) -> Checked<&'a RecordField> {
        match step {
            Step::Index { .. } | Step::Referent { .. } => None,
            Step::Field { owner, field } => self.record_type(owner)?.fields().get(field),
            Step::Payload { owner, case, field } => self
                .record_type(owner)?
                .cases()
                .get(case)
                .and_then(|case| case.fields.get(field)),
        }
        .ok_or_else(|| self.internal("a field is past its declaration"))
    }

    fn case_of(&self, owner: StructuralTypeId, case: usize) -> Checked<&'a crate::body::CaseType> {
        self.record_type(owner)?
            .cases()
            .get(case)
            .ok_or_else(|| self.internal("a case is past its sum's declaration"))
    }

    /// A nested projection can be typed as Link<opened S> while its parent
    /// place still stores Link<schema S>. Resolve the checked loan coordinate
    /// in the stored declaration, just as the operation's named path does.
    fn stored_field_id(
        &self,
        parent: ExactPlaceId,
        step: Step,
    ) -> Checked<semantic_vocabulary::StructuralFieldId> {
        let selected = self.declared(step)?.id;
        let Step::Field { owner, .. } = step else {
            return Ok(selected);
        };
        if self.records.field_openings.is_empty() {
            return Ok(selected);
        }
        let (root, path) = self.lineage(parent)?;
        let (_, root_type) = self
            .roots
            .get(root)
            .ok_or_else(|| self.internal("field parent has no root type"))?;
        let Some(stored) = terminal_semantics::descriptor_lifetimes::descriptor_location_type(
            self.structural_types,
            *root_type,
            &path,
        ) else {
            return Ok(selected);
        };
        if owner == stored {
            return Ok(selected);
        }

        use semantic_vocabulary::CanonicalStructuralPathSegment::Field;
        let mapped = terminal_semantics::call_projection::translate(
            self.structural_types,
            owner,
            stored,
            &[Field(selected)],
        );
        match mapped.as_deref() {
            Some([Field(field)]) => Ok(*field),
            _ => Err(self.internal("opened member does not match its declared storage field")),
        }
    }

    /// The place one step beneath `parent`, interned.
    fn step(&mut self, parent: ExactPlaceId, step: Step) -> Checked<ExactPlaceId> {
        if let Step::Referent { owner } = step {
            if !matches!(
                self.record_type(owner)?.shape,
                StorageShape::Reference { .. }
            ) {
                return Err(self.internal("a referent step has no reference descriptor"));
            }
            return self.project(parent, Segment::Referent);
        }
        if let Step::Index {
            selector, fixed, ..
        } = step
        {
            return self.project(
                parent,
                match fixed {
                    Some(index) => Segment::FixedIndex(index),
                    None => Segment::RuntimeIndex { selector },
                },
            );
        }
        let field = self.stored_field_id(parent, step)?;
        let parent = match step {
            Step::Index { .. } | Step::Referent { .. } => {
                return Err(self.internal("a non-field step was not projected"));
            }
            Step::Field { .. } => parent,
            Step::Payload { owner, case, .. } => {
                let case = self.case_of(owner, case)?.id;
                self.project(parent, Segment::Case(case))?
            }
        };
        self.project(parent, Segment::Field(field))
    }

    /// The Terminal Psi storage path of `steps`: each field by the interned
    /// identity its declaration carries, each case by its identity. It is
    /// written into operations, which is the form Terminal Psi gives them;
    /// nothing here compares it.
    pub(super) fn storage_path(
        &mut self,
        steps: &[Step],
        site: ExecutionSite,
        source: SourceOrigin,
    ) -> Checked<Vec<StructuralPathSegment>> {
        let mut path = Vec::with_capacity(steps.len());
        for step in steps {
            let identity = match *step {
                Step::Referent { .. } => {
                    path.push(StructuralPathSegment::Referent);
                    continue;
                }
                Step::Index {
                    owner,
                    selector,
                    fixed,
                    ..
                } => {
                    let extent = self.index_extent(owner)?;
                    if let Some(index) = fixed
                        && !matches!(extent, CollectionExtent::Fixed(length) if index < length)
                    {
                        return Err(self
                            .internal("a captured fixed index exceeds its declared array extent"));
                    }
                    let segment = match fixed {
                        Some(index) => StructuralPathSegment::FixedIndex(index),
                        None => {
                            let before = self.here()?;
                            let obligation = self.obligation(
                                ObligationKind::OperationSafety { site },
                                before,
                                source,
                            );
                            StructuralPathSegment::RuntimeIndex {
                                index: selector,
                                obligation,
                            }
                        }
                    };
                    path.push(segment);
                    continue;
                }
                Step::Field { owner, field } => terminal_check_tables::row(
                    &self.records.field_identities,
                    owner,
                    self.id,
                    Construct::Machine,
                )?
                .get(field),
                Step::Payload { owner, case, field } => {
                    path.push(StructuralPathSegment::Case(self.case_of(owner, case)?.id));
                    terminal_check_tables::row(
                        &self.records.payload_identities,
                        owner,
                        self.id,
                        Construct::Machine,
                    )?
                    .get(case)
                    .and_then(|fields| fields.get(field))
                }
            };
            path.push(StructuralPathSegment::Field(*identity.ok_or_else(
                || self.internal("a field has no declared identity"),
            )?));
        }
        Ok(path)
    }

    fn array_element(
        &self,
        array: StructuralTypeId,
    ) -> Checked<(StructuralTypeId, Qualification, CollectionExtent)> {
        match self.record_type(array)?.shape {
            StorageShape::FixedArray {
                element,
                qualification,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => Ok((element, qualification, CollectionExtent::Fixed(length))),
            StorageShape::FixedArray {
                element,
                qualification,
                length: terminal_psi::ArrayExtent::Parameter { owner, value },
            } => Ok((
                element,
                qualification,
                CollectionExtent::Parameter { owner, value },
            )),
            StorageShape::FixedArray {
                element,
                qualification,
                length: terminal_psi::ArrayExtent::Application(application),
            } => Ok((
                element,
                qualification,
                CollectionExtent::Application(application),
            )),
            StorageShape::ElementView {
                element,
                qualification,
                ..
            } => Ok((element, qualification, CollectionExtent::StoredLength)),
            _ => Err(self.internal("a collection has no element/extent declaration")),
        }
    }

    fn storage_value_type(
        &self,
        storage: StructuralTypeId,
        record_qualification: Qualification,
    ) -> Checked<ValueType> {
        Ok(match self.record_type(storage)?.shape {
            StorageShape::PrimitiveScalar {
                scalar_type,
                qualification,
            } => ValueType::Scalar(scalar_type, qualification),
            _ => ValueType::Record(storage, record_qualification, crate::body::Regions::NONE),
        })
    }

    fn index_extent(&self, owner: StructuralTypeId) -> Checked<CollectionExtent> {
        if let StorageShape::ByteSequence(carrier) = self.record_type(owner)?.shape {
            return Ok(match carrier {
                terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity } => {
                    CollectionExtent::LiveLength { capacity }
                }
                // A bounded byte reference is a pointer to its exact declared
                // extent; an owned byte carrier above has a separate live length.
                terminal_psi::ByteSequenceCarrier::BoundedView { capacity, .. } => {
                    CollectionExtent::Fixed(capacity)
                }
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. } => {
                    CollectionExtent::StoredLength
                }
            });
        }
        self.array_element(owner).map(|(_, _, extent)| extent)
    }

    fn index_step(
        &mut self,
        owner: StructuralTypeId,
        element: StructuralTypeId,
        expression: &Expression,
    ) -> Evaluation<Step> {
        // A literal index the array's length admits becomes a fixed path
        // step, which needs no proof. Any other index, a literal outside
        // the length included, becomes a runtime step that owes the
        // operation-safety obligation `index < length`; the lowered-form
        // checker then refuses an out-of-range literal with the same
        // "cannot prove index is within length" diagnostic as any other
        // unproved index.
        let extent = self.index_extent(owner)?;
        let fixed = match (extent, &expression.kind) {
            (
                CollectionExtent::Fixed(length),
                ExpressionKind::Integer(IntegerValue::Unsigned(value)),
            ) => u64::try_from(*value).ok().filter(|index| *index < length),
            (
                CollectionExtent::Fixed(length),
                ExpressionKind::Integer(IntegerValue::Signed(value)),
            ) => u64::try_from(*value).ok().filter(|index| *index < length),
            _ => None,
        };
        let selector = continuing!(self.scalar(expression));
        Ok(Reached::Value(Step::Index {
            owner,
            element,
            selector,
            fixed,
        }))
    }

    /// `value as +D` or `value as -D` on a record: a jump, at the cast, to a
    /// block whose one structural parameter is the result in its new
    /// domains, and the module's row naming that edge as the explicit change
    /// (`terminal_psi::StructuralQualificationChange`). A routed domain's row
    /// names the route this machine issues it by. `as =D` keeps the type, so
    /// it is the operand itself.
    ///
    /// A reference displays its domains on its referent (domains.md,
    /// "Mutable views"), as the memberships beneath its one `Referent` step,
    /// and a cast changes those the same way.
    ///
    /// `clauses` are what `value as +D` proves for a domain with predicates
    /// (`ExpressionKind::Establish`), each over the plain value at
    /// `self_place()`. They become the invariant of the cast's block, stated
    /// over its parameter, so the edge into it owes them of the operand
    /// (control_flow.md: "Every arrival proves the predicate under
    /// simultaneous destination-parameter to actual-argument substitution")
    /// and everything after knows them of the result, as `prove_membership`
    /// does for a scalar.
    fn requalify(
        &mut self,
        operand: &Expression,
        expression: &Expression,
        clauses: &[semantic_vocabulary::Proposition],
        stated: Option<&terminal_check_tables::program::EstablishedCondition>,
    ) -> Evaluation<Located> {
        let Some(ValueType::Record(record, after, _)) = expression.result else {
            return Err(self.internal("a record cast has no record result"));
        };
        let before = operand
            .result
            .map_or(Qualification::NONE, ValueType::qualification);
        let (whole, projected) = self.memberships(record, after)?;
        let (held, before_projected) = self.memberships(record, before)?;
        let (shown, displayed) = if matches!(
            self.record_type(record)?.shape,
            StorageShape::Reference { .. }
        ) {
            let referent = |projected: &[terminal_psi::StructuralPathQualification]| {
                projected
                    .iter()
                    .filter(|row| row.path == [StructuralPathSegment::Referent])
                    .map(|row| row.domain)
                    .collect::<Vec<_>>()
            };
            (referent(&projected), referent(&before_projected))
        } else {
            (Vec::new(), Vec::new())
        };
        let changes_memberships = held != whole || shown != displayed;
        if !changes_memberships {
            if clauses.is_empty() {
                return self.located(operand);
            }
            // A byte view's qualification is a predicate over its backing
            // bytes. The ordinary predicate edge proves it of the operand.
            if !matches!(
                self.record_type(record)?.shape,
                StorageShape::ByteSequence(_)
            ) || before == after
            {
                return Err(self.internal("a cast that proves predicates adds no domain"));
            }
        }
        let added: Vec<_> = whole
            .iter()
            .filter(|domain| !held.contains(domain))
            .chain(shown.iter().filter(|domain| !displayed.contains(domain)))
            .copied()
            .collect();
        if !added.is_empty()
            && (held.iter().any(|domain| !whole.contains(domain))
                || displayed.iter().any(|domain| !shown.contains(domain)))
        {
            return Err(refuse(
                self.id,
                Construct::Machine,
                Unserved::Expression("a record cast that both adds and removes domains"),
            ));
        }
        let establishments = self
            .qualifications
            .structural_establishments(self.id, &added)?;
        let value = continuing!(self.record(operand));
        let cast = self.block(expression.source);
        let (place, exact) = self.root(
            StructuralPlaceKind::BlockParameter {
                block: cast,
                position: 0,
            },
            record,
        )?;
        let parameter = terminal_psi::StructuralParameterDeclaration {
            place,
            position: 0,
            structural_type: record,
            multiplicity: self.held_multiplicity(value, record)?,
            access: StructuralAccess::Owned,
            qualifications: whole,
            projected_qualifications: projected,
            additional_input_qualifications: Vec::new(),
        };
        let id = self.id;
        self.blocks
            .get_mut(cast)
            .ok_or(Refusal {
                reason: RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Machine(id, Construct::Block(cast)),
                source_span: None,
                detail: String::from("a record cast's block is past its function"),
                obligation: None,
            })?
            .structural_parameters
            .push(parameter);
        // Adding a domain still needs an arrival proof, even for an empty
        // predicate theory.
        let subject = crate::body::self_place()
            .ok_or_else(|| self.internal("cast subject place identity"))?;
        let mut predicate = Vec::with_capacity(clauses.len());
        for clause in clauses {
            self.name_clause_contents(clause, &[(subject, exact)], None)?;
            predicate.push(crate::canonical::substitute_parameters(
                clause,
                &[],
                &[Some(crate::canonical::FormalStorage::whole(place))],
                &self.tables.values,
                id,
            )?);
        }
        if let Some(stated) = stated {
            self.sources
                .predicate_establishments
                .push((cast, stated.clone()));
        }
        // Removing a domain leaves the same value. Keep its existing facts
        // in scope, just as for a scalar cast that only removes domains.
        let only_removes_domains =
            changes_memberships && added.is_empty() && clauses.is_empty() && stated.is_none();
        if !only_removes_domains {
            self.invariants.push(terminal_psi::ScalarBlockInvariant {
                machine: id,
                header: cast,
                predicate: crate::canonical::conjunction(predicate, id)?,
                arrivals: Vec::new(),
            });
        }
        let edge_ordinal = self.tables.edges.len() as u64 + 1;
        self.jump_with_structural(
            cast,
            Vec::new(),
            vec![StructuralArgument::whole(value, StructuralAccess::Owned)],
            expression.source,
        )?;
        if changes_memberships {
            let edge = semantic_vocabulary::EdgeId::new(edge_ordinal)
                .ok_or_else(|| self.internal("qualification edge identity overflow"))?;
            self.structural_changes
                .push(terminal_psi::StructuralQualificationChange {
                    machine: id,
                    edge,
                    argument_ordinal: 0,
                    source: value,
                    destination: place,
                    establishments,
                });
        }
        self.enter(cast);
        Ok(Reached::Value(Located {
            root: place,
            place: exact,
            path: Vec::new(),
            record,
            fresh: true,
        }))
    }

    fn require_value_indices(
        &mut self,
        operand: &Expression,
        indices: &[(
            semantic_vocabulary::StructuralFieldId,
            crate::body::ValueIndexExpectation,
        )],
        expression: &Expression,
    ) -> Evaluation<Located> {
        let Some(ValueType::Record(record, qualification, _)) = expression.result else {
            return Err(self.internal("a value-index check has no record result"));
        };
        let (whole, projected) = self.memberships(record, qualification)?;
        let value = continuing!(self.record(operand));
        let mut expected_terms = Vec::with_capacity(indices.len());
        for (field, expectation) in indices {
            let term = match expectation {
                crate::body::ValueIndexExpectation::Expression(expected) => {
                    self.witness(expected)?.term(&self.erased_applications)
                }
                crate::body::ValueIndexExpectation::SameAsSlot(slot) => {
                    let Some(Bound::Record(dest_root)) = *self.slot_mut(*slot)? else {
                        return Err(
                            self.internal("reassigned value-indexed slot has no bound record root")
                        );
                    };
                    if let Some(captured) = self.place_value_indices.get(&(dest_root, *field)) {
                        captured.clone()
                    } else {
                        let scalar_type = self
                            .record_type(record)?
                            .erased
                            .iter()
                            .find(|erased| erased.id == *field)
                            .and_then(|erased| erased.value_type.scalar())
                            .ok_or_else(|| {
                                self.internal("reassigned value-index field has no scalar carrier")
                            })?;
                        let path =
                            vec![semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                                *field,
                            )];
                        match scalar_type {
                            ScalarType::Integer(scalar_type) => {
                                semantic_vocabulary::ScalarTerm::IntegerField {
                                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                                    root: dest_root,
                                    path,
                                    scalar_type,
                                }
                            }
                            ScalarType::Boolean => semantic_vocabulary::ScalarTerm::BooleanField {
                                version: semantic_vocabulary::ContentPlaceVersion::Current,
                                root: dest_root,
                                path,
                            },
                            _ => {
                                return Err(
                                    self.internal("value index has an unsupported scalar carrier")
                                );
                            }
                        }
                    }
                }
            };
            expected_terms.push((*field, term));
        }
        let check = self.block(expression.source);
        let (place, exact) = self.root(
            StructuralPlaceKind::BlockParameter {
                block: check,
                position: 0,
            },
            record,
        )?;
        for (field, term) in &expected_terms {
            self.place_value_indices
                .insert((place, *field), term.clone());
        }
        // Pass every referenced scalar ValueId as a scalar block parameter of
        // `check` so the block invariant names only in-scope parameters.
        let mut scalar_args: Vec<(semantic_vocabulary::ValueId, ScalarType)> = Vec::new();
        for (_, term) in &expected_terms {
            collect_scalar_value_ids(term, &mut scalar_args);
        }
        let mut arg_ids = Vec::with_capacity(scalar_args.len());
        let mut remap = Vec::with_capacity(scalar_args.len());
        for (position, (original, scalar_type)) in scalar_args.into_iter().enumerate() {
            let param = self.value(
                scalar_type,
                ValueOrigin::BlockParameter {
                    block: check,
                    position: position as u32,
                },
            );
            self.parameter(check, param, scalar_type)?;
            arg_ids.push(original);
            remap.push((original, param));
        }
        for (_, term) in &mut expected_terms {
            remap_scalar_value_ids(term, &remap);
        }
        let parameter = terminal_psi::StructuralParameterDeclaration {
            place,
            position: 0,
            structural_type: record,
            multiplicity: self.held_multiplicity(value, record)?,
            access: StructuralAccess::Owned,
            qualifications: whole,
            projected_qualifications: projected,
            additional_input_qualifications: Vec::new(),
        };
        let id = self.id;
        self.blocks
            .get_mut(check)
            .ok_or(Refusal {
                reason: RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Machine(id, Construct::Block(check)),
                source_span: None,
                detail: String::from("a value-index check block is past its function"),
                obligation: None,
            })?
            .structural_parameters
            .push(parameter);
        let subject = crate::body::self_place()
            .ok_or_else(|| self.internal("value-index subject place identity"))?;
        let mut predicate = Vec::with_capacity(expected_terms.len());
        for (field, expected) in expected_terms {
            let scalar_type = expected.scalar_type();
            let path = vec![semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                field,
            )];
            let self_field = match scalar_type {
                ScalarType::Integer(scalar_type) => semantic_vocabulary::ScalarTerm::IntegerField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: subject,
                    path: path.clone(),
                    scalar_type,
                },
                ScalarType::Boolean => semantic_vocabulary::ScalarTerm::BooleanField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: subject,
                    path: path.clone(),
                },
                _ => {
                    return Err(self.internal("value index has an unsupported scalar carrier"));
                }
            };
            self.name_clause_contents(
                &semantic_vocabulary::Proposition::Equal(self_field.clone(), self_field),
                &[(subject, exact)],
                None,
            )?;
            let actual = match scalar_type {
                ScalarType::Integer(scalar_type) => semantic_vocabulary::ScalarTerm::IntegerField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: place,
                    path,
                    scalar_type,
                },
                ScalarType::Boolean => semantic_vocabulary::ScalarTerm::BooleanField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: place,
                    path,
                },
                _ => unreachable!("checked above"),
            };
            predicate.push(crate::canonical::equal(actual, expected, id)?);
        }
        self.invariants.push(terminal_psi::ScalarBlockInvariant {
            machine: id,
            header: check,
            predicate: crate::canonical::conjunction(predicate, id)?,
            arrivals: Vec::new(),
        });
        self.jump_with_structural(
            check,
            arg_ids,
            vec![StructuralArgument::whole(value, StructuralAccess::Owned)],
            expression.source,
        )?;
        self.enter(check);
        Ok(Reached::Value(Located {
            root: place,
            place: exact,
            path: Vec::new(),
            record,
            fresh: true,
        }))
    }
}

fn collect_scalar_value_ids(
    term: &semantic_vocabulary::ScalarTerm,
    out: &mut Vec<(semantic_vocabulary::ValueId, ScalarType)>,
) {
    let mut pending = vec![term];
    while let Some(current) = pending.pop() {
        if let semantic_vocabulary::ScalarTerm::Value { id, scalar_type } = *current {
            if !out.iter().any(|(existing, _)| *existing == id) {
                out.push((id, scalar_type));
            }
        } else {
            pending.extend(current.operands());
        }
    }
}

fn remap_scalar_value_ids(
    term: &mut semantic_vocabulary::ScalarTerm,
    remap: &[(semantic_vocabulary::ValueId, semantic_vocabulary::ValueId)],
) {
    let mut pending = vec![term];
    while let Some(current) = pending.pop() {
        if let semantic_vocabulary::ScalarTerm::Value { id, .. } = current {
            if let Some((_, replacement)) = remap.iter().find(|(original, _)| original == id) {
                *id = *replacement;
            }
        } else {
            pending.extend(current.operands_mut());
        }
    }
}

impl<'a> Lowering<'a> {
    /// The multiplicity the root `value` was declared with, which a cast
    /// passes on unchanged: a freshly formed reference owns its loan and is
    /// affine although its type permits copies
    /// (`required_result_multiplicity`). A root this machine declared
    /// nowhere has its type's.
    fn held_multiplicity(
        &self,
        value: PlaceId,
        record: StructuralTypeId,
    ) -> Checked<StructuralMultiplicity> {
        for (_, draft) in self.blocks.iter() {
            if let Some(parameter) = draft
                .structural_parameters
                .iter()
                .find(|parameter| parameter.place == value)
            {
                return Ok(parameter.multiplicity);
            }
            if let Some(result) = draft
                .operations
                .iter()
                .filter_map(|operation| operation.result.structural())
                .find(|result| result.place == value)
            {
                return Ok(result.multiplicity);
            }
        }
        self.records.multiplicity(record, self.id)
    }

    /// The memberships of a root holding a value of `record` in
    /// `qualification`: the type's own domains and its fields'.
    pub(super) fn memberships(
        &self,
        record: StructuralTypeId,
        qualification: Qualification,
    ) -> Checked<Memberships> {
        self.records
            .value_memberships(record, qualification, self.qualifications, self.id)
    }

    /// Emits an operation whose result is a fresh record root.
    pub(super) fn produce(
        &mut self,
        operation: OperationId,
        value_type: ValueType,
        kind: OperationKind,
    ) -> Checked<(PlaceId, ExactPlaceId)> {
        let ValueType::Record(record, qualification, _) = value_type else {
            return Err(self.internal("a structural result has no complete record type"));
        };
        let memberships = self.memberships(record, qualification)?;
        let (place, exact) = self.root(
            StructuralPlaceKind::OperationResult {
                producer: operation,
                structural_type: record,
            },
            record,
        )?;
        let type_multiplicity = self.records.multiplicity(record, self.id)?;
        // The operation can create an owned permission independently of
        // the type's copy permission. Keep that creation contract while
        // ordinary value producers retain their type's multiplicity.
        let multiplicity = terminal_semantics::StructuralEffectSemanticRow::for_tag(
            terminal_semantics::OperationSemanticTag::for_operation(&kind),
        )
        .and_then(|row| row.schema().required_result_multiplicity())
        .unwrap_or(type_multiplicity);
        self.draft()?.operations.push(Operation::unsuspended(
            operation,
            OperationResult::Structural(owned_result(place, record, multiplicity, memberships)),
            kind,
        ));
        self.point = Some(ProgramPoint::AfterOperation(operation));
        Ok((place, exact))
    }

    /// The value a join parameter of `multiplicity` receives from `place`.
    /// A fresh `EstablishReference` result is an affine loan carrier even
    /// though its reference type is copyable, while the join of a value
    /// `match` holds the type's unrestricted copy. Such an arrival passes a
    /// copy, just as an arm naming a reference local does, and ordinary
    /// affine cleanup ends the arm's own root. A view's descriptor already
    /// crosses the join as its affine root and keeps doing so.
    pub(super) fn join_arrival(
        &mut self,
        place: PlaceId,
        record: StructuralTypeId,
        qualification: Qualification,
        multiplicity: StructuralMultiplicity,
        source: SourceOrigin,
    ) -> Checked<PlaceId> {
        if !matches!(
            self.record_type(record)?.shape,
            StorageShape::Reference { .. }
        ) {
            return Ok(place);
        }
        let Some((StructuralPlaceKind::OperationResult { producer, .. }, _)) =
            self.roots.get(place).copied()
        else {
            return Ok(place);
        };
        // A fresh formation is produced in the arm's own block, where the
        // arrival jumps from; a value made earlier is found in its block.
        let arm = self.current()?;
        let produced = self
            .blocks
            .get(arm)
            .into_iter()
            .chain(self.blocks.values())
            .flat_map(|draft| &draft.operations)
            .find(|operation| operation.id == producer)
            .and_then(|operation| match &operation.result {
                OperationResult::Structural(result) if result.place == place => {
                    Some(result.multiplicity)
                }
                _ => None,
            })
            .ok_or_else(|| self.internal("a match arrival has no producing operation"))?;
        if produced == multiplicity || multiplicity != StructuralMultiplicity::Unrestricted {
            return Ok(place);
        }
        let operation = self.operation_identity(source);
        let value_type = ValueType::Record(record, qualification, crate::body::Regions::NONE);
        let (copy, exact) = self.produce(
            operation,
            value_type,
            OperationKind::StructuralLeafCopy {
                source: place,
                path: Vec::new(),
            },
        )?;
        self.write(
            exact,
            ProgramPoint::AfterOperation(operation),
            Content::Overwritten,
        )?;
        Ok(copy)
    }

    /// A call's record result holds values this machine cannot name.
    pub(super) fn unknown_contents(
        &mut self,
        root: ExactPlaceId,
        operation: OperationId,
    ) -> Checked<()> {
        self.write(
            root,
            ProgramPoint::AfterOperation(operation),
            Content::Overwritten,
        )
    }

    pub(super) fn observe(&mut self, slot: usize, expression: &Expression) -> Evaluation<()> {
        let at = continuing!(self.located(expression));
        let index = self.observed.len();
        self.observed.push(at);
        *self.slot_mut(slot)? = Some(Bound::Observed(index));
        Ok(Reached::Value(()))
    }

    fn located(&mut self, expression: &Expression) -> Evaluation<Located> {
        let Some(value_type @ ValueType::Record(record, qualification, _)) = expression.result
        else {
            return Err(self.internal("a scalar expression is used as a record"));
        };
        match &expression.kind {
            ExpressionKind::TheoremApplication { .. } | ExpressionKind::Applied { .. } => {
                Err(self.internal("a logical application is used as storage"))
            }
            ExpressionKind::Atomic(crate::body::AtomicOperation::Access(access)) => {
                let Value::Record(root) =
                    continuing!(self.atomic_access(access, Some(value_type), expression.source))
                else {
                    return Err(self.internal("a structural atomic operation produced no outcome"));
                };
                Ok(Reached::Value(Located {
                    root,
                    place: self.exact_root(root)?,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::Atomic(crate::body::AtomicOperation::Fence(_)) => {
                Err(self.internal("an atomic fence has no result"))
            }
            ExpressionKind::RegisterAccess { .. } | ExpressionKind::DescriptorControl(_) => {
                Err(self.internal("a scalar hardware control operation is used as storage"))
            }
            ExpressionKind::Block { statements, value } => {
                for statement in statements {
                    continuing!(self.statement(statement));
                }
                let value = value
                    .as_deref()
                    .ok_or_else(|| self.internal("a structural block has no final value"))?;
                self.located(value)
            }
            ExpressionKind::OwnedTemporary { .. } => {
                let (root, path, place, _) = continuing!(self.capture_place(expression));
                // A reference into this copy can outlive the call that borrows it.
                // Normal owned-root cleanup retires its storage.
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path,
                    record,
                    fresh: false,
                }))
            }
            ExpressionKind::Zero => {
                let (root, place) = self.establish_zeroed(value_type, expression.source)?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::TestMembership {
                subject,
                domain,
                predicate,
            } => {
                continuing!(self.observe_membership(subject, *domain, expression.source));
                self.located(predicate)
            }
            ExpressionKind::SavedSubject(capture) => {
                let mut at = self
                    .selected
                    .iter()
                    .rev()
                    .filter_map(|chosen| chosen.capture.as_ref())
                    .find(|(id, _)| id == capture)
                    .map(|(_, place)| place.clone())
                    .ok_or_else(|| self.internal("a saved subject is outside its match capture"))?;
                if at.record != record {
                    return Err(self.internal("a saved subject has another type than its capture"));
                }
                at.fresh = false;
                Ok(Reached::Value(at))
            }
            ExpressionKind::Slot(slot) => {
                let bound = *self.slot_mut(*slot)?;
                match bound {
                    Some(Bound::Observed(index)) => {
                        Ok(Reached::Value(self.observed[index].clone()))
                    }
                    Some(Bound::Record(root)) => Ok(Reached::Value(Located {
                        root,
                        place: self.exact_root(root)?,
                        path: Vec::new(),
                        record,
                        fresh: false,
                    })),
                    Some(
                        Bound::Scalar(_)
                        | Bound::UninitializedRegister
                        | Bound::Home(_)
                        | Bound::Erased(_),
                    ) => Err(self.internal("a scalar slot is used as a record")),
                    None => Err(self.internal("a slot is read before it is bound")),
                }
            }
            ExpressionKind::Field { base, field } => {
                let mut at = continuing!(self.located(base));
                let step = Step::Field {
                    owner: at.record,
                    field: *field,
                };
                at.place = self.step(at.place, step)?;
                at.path.push(step);
                at.record = record;
                Ok(Reached::Value(at))
            }
            ExpressionKind::Payload { base, case, field } => {
                let mut at = continuing!(self.located(base));
                let step = Step::Payload {
                    owner: at.record,
                    case: *case,
                    field: *field,
                };
                at.place = self.step(at.place, step)?;
                at.path.push(step);
                at.record = record;
                Ok(Reached::Value(at))
            }
            ExpressionKind::Index { base, index } => {
                let mut at = continuing!(self.located(base));
                let (element, _, _) = self.array_element(at.record)?;
                if element != record {
                    return Err(self.internal("an indexed value has another element storage type"));
                }
                let step = continuing!(self.index_step(at.record, element, index));
                at.place = self.step(at.place, step)?;
                at.path.push(step);
                at.record = record;
                Ok(Reached::Value(at))
            }
            ExpressionKind::Array { elements } => {
                let (root, place) =
                    continuing!(self.establish_array(record, elements, expression.source));
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::ByteLiteral(bytes) => {
                if !matches!(self.record_type(record)?.shape,
                    crate::StorageShape::ByteSequence(carrier) if carrier.is_shared_readable_view())
                {
                    return Err(self.internal("a byte literal requires a shared byte view"));
                }
                let operation = self.operation_identity(expression.source);
                let (root, place) = self.root(
                    StructuralPlaceKind::ByteSequenceLiteral {
                        declaration_ordinal: self.position(self.roots.len())?,
                        structural_type: record,
                    },
                    record,
                )?;
                self.emit(
                    operation,
                    None,
                    OperationKind::EstablishByteSequenceLiteral {
                        destination: root,
                        bytes: bytes.clone(),
                        qualifications: self.qualifications.structural(
                            self.id,
                            record,
                            value_type.qualification(),
                        )?,
                    },
                )?;
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::CollectionView {
                base,
                access,
                element,
            } => {
                let captured = continuing!(self.capture_place(base));
                let ValueType::Record(backing, _, _) = captured.3 else {
                    return Err(self.internal("a collection view has no collection backing"));
                };
                let representation = match self.record_type(backing)?.shape {
                    StorageShape::FixedArray {
                        element: stored, ..
                    }
                    | StorageShape::ElementView {
                        element: stored, ..
                    } => stored != *element,
                    StorageShape::ByteSequence(_) => false,
                    _ => return Err(self.internal("a collection view has another backing shape")),
                };
                // Measure the captured descriptor, not a later read of its
                // source expression. The separate safety obligation checks
                // that scaling this exact count fits the result's u64 count.
                let source_length = if representation {
                    let at = Located {
                        root: captured.0,
                        path: captured.1.clone(),
                        place: captured.2,
                        record: backing,
                        fresh: false,
                    };
                    Some(self.collection_length_at(&at, expression.source)?.2)
                } else {
                    None
                };
                let lent_access = borrowed_access(*access);
                let lent = self.captured_loan(base, lent_access, captured, None)?;
                let operation = self.operation_identity(expression.source);
                let before = self.here()?;
                let region = if let Some(source_length) = source_length {
                    let obligation = self.obligation(
                        ObligationKind::OperationSafety {
                            site: ExecutionSite::Operation(operation),
                        },
                        before,
                        expression.source,
                    );
                    terminal_psi::ElementViewRegion::WholeRepresentation {
                        source_length,
                        obligation,
                    }
                } else {
                    terminal_psi::ElementViewRegion::WholeCollection
                };
                self.obligation(
                    ObligationKind::Loan {
                        captured: lent.place,
                        access: *access,
                        lender: lent.lender,
                    },
                    before,
                    expression.source,
                );
                let source = StructuralArgument {
                    place: lent.argument.0,
                    path: self.storage_path(
                        &lent.argument.1,
                        ExecutionSite::Operation(operation),
                        expression.source,
                    )?,
                    access: lent.argument.2,
                };
                let (root, place) = self.root(
                    StructuralPlaceKind::OperationResult {
                        producer: operation,
                        structural_type: record,
                    },
                    record,
                )?;
                let kind = match access {
                    language_core::ReferenceAccess::Shared => OperationKind::EstablishElementView {
                        destination: root,
                        source,
                        element: *element,
                        region,
                    },
                    language_core::ReferenceAccess::Mutable => {
                        OperationKind::EstablishMutableElementView {
                            destination: root,
                            source,
                            element: *element,
                            region,
                        }
                    }
                    language_core::ReferenceAccess::WriteOnly => {
                        return Err(self.internal("write-only array view"));
                    }
                };
                let multiplicity = self.records.multiplicity(record, self.id)?;
                let memberships = self.memberships(record, value_type.qualification())?;
                self.draft()?.operations.push(Operation::unsuspended(
                    operation,
                    OperationResult::Structural(owned_result(
                        root,
                        record,
                        multiplicity,
                        memberships,
                    )),
                    kind,
                ));
                self.point = Some(ProgramPoint::AfterOperation(operation));
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::CollectionFixedArray { base, extent } => {
                // The reference covers the captured view's whole window, and
                // owes that window's measured length equal to its extent.
                let captured = continuing!(self.record(base));
                let Some(ValueType::Record(view, _, _)) = base.result else {
                    return Err(self.internal("a fixed-array cast lost its view"));
                };
                // The reference lends the view's own access.
                let shape = &self.record_type(view)?.shape;
                let access = match shape {
                    StorageShape::ElementView {
                        access:
                            Some(
                                access @ (StructuralAccess::SharedBorrow
                                | StructuralAccess::MutableBorrow),
                            ),
                        ..
                    }
                    | StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView {
                            access:
                                Some(
                                    access @ (StructuralAccess::SharedBorrow
                                    | StructuralAccess::MutableBorrow),
                                ),
                        },
                    ) => *access,
                    _ => {
                        return Err(self.internal(
                            "a fixed-array cast of a view that is neither shared nor mutable",
                        ));
                    }
                };
                let reads_length = shape
                    .descriptor_length_operation()
                    .ok_or_else(|| self.internal("a fixed-array cast has no readable view"))?;
                let source = StructuralArgument {
                    place: captured,
                    path: Vec::new(),
                    access,
                };
                let exact = self.exact_root(captured)?;
                self.name_contents(exact, ValueType::record(view))?;
                self.project(exact, Segment::Extent)?;
                let count = ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        64,
                    )
                    .expect("u64 is valid"),
                );
                let measurement = self.operation_identity(expression.source);
                let Value::Scalar(length) =
                    self.emit(measurement, Some(count), reads_length(source.clone()))?
                else {
                    return Err(self.internal("a view length is not scalar"));
                };
                let operation = self.operation_identity(expression.source);
                let before = self.here()?;
                let obligation = self.obligation(
                    ObligationKind::OperationSafety {
                        site: ExecutionSite::Operation(operation),
                    },
                    before,
                    expression.source,
                );
                let (root, place) = self.produce(
                    operation,
                    value_type,
                    OperationKind::ElementViewFixedArray {
                        source,
                        length,
                        extent: *extent,
                        obligation,
                    },
                )?;
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::CollectionSubslice { base, start, end } => {
                // Capture the descriptor before evaluating either endpoint.
                // A later call may replace the original descriptor home.
                let captured = continuing!(self.record(base));
                let count = ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        64,
                    )
                    .expect("u64 is valid"),
                );
                let start = if let Some(start) = start {
                    continuing!(self.scalar(start))
                } else {
                    let operation = self.operation_identity(expression.source);
                    let Value::Scalar(zero) = self.emit(
                        operation,
                        Some(count),
                        OperationKind::IntegerConstant {
                            value: semantic_vocabulary::IntegerValue::Unsigned(0),
                        },
                    )?
                    else {
                        return Err(self.internal("a range start is not scalar"));
                    };
                    zero
                };
                let end = if let Some(end) = end {
                    Some(continuing!(self.scalar(end)))
                } else {
                    None
                };
                let source = StructuralArgument {
                    place: captured,
                    path: Vec::new(),
                    // A window of a descriptor reads it as the descriptor
                    // measurement does. A mutable byte formal has no access in
                    // its carrier (its slot holds the permission), so its
                    // window observes the bytes shared, like `collection_length_at`.
                    access: match self.record_type(record)?.shape {
                        StorageShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView {
                                access: Some(access),
                            },
                        )
                        | StorageShape::ElementView {
                            access: Some(access),
                            ..
                        } => access,
                        StorageShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { access: None },
                        ) => StructuralAccess::SharedBorrow,
                        _ => return Err(self.internal("a range lost its descriptor access")),
                    },
                };
                let exact = self.exact_root(captured)?;
                self.name_contents(exact, ValueType::record(record))?;
                self.project(exact, Segment::Extent)?;
                let shape = &self.record_type(record)?.shape;
                let reads_length = shape
                    .descriptor_length_operation()
                    .ok_or_else(|| self.internal("a range has no readable descriptor"))?;
                let reads_elements = matches!(shape, StorageShape::ElementView { .. });
                let measurement = self.operation_identity(expression.source);
                let Value::Scalar(length) =
                    self.emit(measurement, Some(count), reads_length(source.clone()))?
                else {
                    return Err(self.internal("a range length is not scalar"));
                };
                let operation = self.operation_identity(expression.source);
                let before = self.here()?;
                let obligation = self.obligation(
                    ObligationKind::OperationSafety {
                        site: ExecutionSite::Operation(operation),
                    },
                    before,
                    expression.source,
                );
                let end = end.unwrap_or(length);
                let kind = if reads_elements {
                    OperationKind::ElementViewSubslice {
                        source,
                        start,
                        end,
                        length,
                        obligation,
                    }
                } else {
                    OperationKind::ByteSequenceSubslice {
                        source,
                        start,
                        end,
                        length,
                        obligation,
                    }
                };
                let (root, place) = self.produce(operation, value_type, kind)?;
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::Record {
                fields,
                erased,
                package_witnesses,
            } => {
                let (root, place) = continuing!(self.establish(
                    record,
                    fields,
                    erased,
                    package_witnesses,
                    expression.source
                ));
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::Case {
                case,
                fields,
                erased,
            } => {
                let (root, place) = continuing!(self.establish_case(
                    record,
                    *case,
                    fields,
                    erased,
                    expression.source
                ));
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::PackedInteger {
                operation: primitive,
                operands,
            } => {
                let mut captured = Vec::with_capacity(operands.len());
                let mut homes = Vec::new();
                for (position, operand) in operands.iter().enumerate() {
                    let ExpressionKind::Borrow {
                        access: language_core::ReferenceAccess::Shared,
                        place,
                        ..
                    } = &operand.kind
                    else {
                        return Err(self
                            .internal("packed arithmetic requires a shared loan for each input"));
                    };
                    let lent = continuing!(self.lend(
                        place,
                        language_core::ReferenceAccess::Shared,
                        position + 1 < operands.len()
                    ));
                    captured.push(lent.argument);
                    homes.extend(lent.temporary);
                }
                let operation = self.operation_identity(expression.source);
                let site = terminal_check_tables::obligations::ExecutionSite::Operation(operation);
                let arguments = self.structural_arguments(captured, site, expression.source)?;
                let kind = match primitive {
                    crate::body::PackedIntegerOperation::Unary(primitive) => {
                        let [source] = arguments.try_into().map_err(|_| {
                            self.internal("packed unary operation requires one array")
                        })?;
                        OperationKind::PackedIntegerUnary {
                            operation: *primitive,
                            source,
                        }
                    }
                    crate::body::PackedIntegerOperation::Binary(primitive) => {
                        let [left, right] = arguments.try_into().map_err(|_| {
                            self.internal("packed binary operation requires two arrays")
                        })?;
                        OperationKind::PackedIntegerBinary {
                            operation: *primitive,
                            left,
                            right,
                        }
                    }
                };
                let (root, place) = self.produce(operation, value_type, kind)?;
                self.unknown_contents(place, operation)?;
                self.name_contents(place, value_type)?;
                self.retire_homes(&homes, expression.source)?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::Call {
                callee,
                required_contract,
                static_reach_binding,
                static_reach_arguments,
                forwarded_binders,
                proof_arguments,
                arguments,
                designated,
            } => {
                match continuing!(self.call(
                    callee,
                    *required_contract,
                    arguments,
                    *designated,
                    expression.result,
                    (
                        expression.source,
                        *static_reach_binding,
                        static_reach_arguments,
                        forwarded_binders,
                        proof_arguments,
                    ),
                    expression.call_context.unwrap_or_default(),
                )) {
                    Value::Record(root) => Ok(Reached::Value(Located {
                        root,
                        place: self.exact_root(root)?,
                        path: Vec::new(),
                        record,
                        fresh: true,
                    })),
                    Value::Scalar(_) | Value::Unit => {
                        Err(self.internal("a record call produced no record"))
                    }
                }
            }
            ExpressionKind::Match {
                subjects,
                arms,
                default,
            } => {
                let result_type = expression
                    .result
                    .ok_or_else(|| self.internal("a data match has no complete result type"))?;
                let Value::Record(root) = continuing!(self.match_value(
                    subjects,
                    arms,
                    default.as_deref(),
                    Some(result_type),
                    expression.source,
                )) else {
                    return Err(
                        self.internal("a data match did not produce its structural parameter")
                    );
                };
                Ok(Reached::Value(Located {
                    root,
                    place: self.exact_root(root)?,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::Integer(_)
            | ExpressionKind::WideInteger(_)
            | ExpressionKind::Float(_)
            | ExpressionKind::Boolean(_)
            | ExpressionKind::MachineValue { .. }
            | ExpressionKind::IsCase { .. }
            | ExpressionKind::ByteElement { .. }
            | ExpressionKind::StorageLocation { .. }
            | ExpressionKind::CollectionMeasure { .. }
            | ExpressionKind::ByteSequencePredicate { .. }
            | ExpressionKind::ErasedApplication(_)
            | ExpressionKind::ScalarApplication { .. }
            | ExpressionKind::Strict { .. }
            | ExpressionKind::Not(_)
            | ExpressionKind::BitwiseNot(_)
            | ExpressionKind::Cast(_)
            | ExpressionKind::ShortCircuit { .. } => {
                Err(self.internal("a scalar operation has a record type"))
            }
            // The operand's value under another set of domains: nothing is
            // computed (domains.md: "removing `D` with a cast changes no bits
            // or geometry"), but the result is a distinct place of a distinct
            // type, reached through the cast's own edge.
            ExpressionKind::Requalify(operand) => self.requalify(operand, expression, &[], None),
            ExpressionKind::Establish {
                operand,
                clauses,
                stated,
                ..
            } => self.requalify(operand, expression, clauses, Some(stated)),
            ExpressionKind::RequireValueIndices { operand, indices } => {
                self.require_value_indices(operand, indices, expression)
            }
            ExpressionKind::Borrow { access, place, .. } => {
                let StorageShape::Reference {
                    referent,
                    access: declared,
                } = self.record_type(record)?.shape
                else {
                    return Err(self.internal("a persistent loan has no reference descriptor type"));
                };
                if declared != borrowed_access(*access) {
                    return Err(self.internal("a reference formation changed its source access"));
                }
                let reinterpret = place.result.map(ValueType::erased)
                    != Some(self.storage_value_type(referent, qualification)?.erased());
                if reinterpret && *access != language_core::ReferenceAccess::Shared {
                    return Err(refuse(
                        self.id,
                        Construct::Machine,
                        Unserved::Expression(
                            "exclusive reference view without restoration evidence",
                        ),
                    ));
                }
                // A persistent reference borrows the original storage. The
                // descriptor snapshot used for a call argument expires with
                // that call and cannot become this reference's backing.
                let captured = continuing!(self.capture_loan_backing(place, *access));
                let shared_descriptor = reinterpret
                    && declared == StructuralAccess::SharedBorrow
                    && captured.1.is_empty()
                    && self.root_loan_access(captured.0) == Some(StructuralAccess::MutableBorrow)
                    && if let ValueType::Record(actual, _, _) = captured.3 {
                        match (
                            &self.record_type(actual)?.shape,
                            &self.record_type(referent)?.shape,
                        ) {
                            (
                                StorageShape::ByteSequence(source),
                                StorageShape::ByteSequence(referent),
                            ) => terminal_semantics::shared_byte_descriptor_storage_matches(
                                *source, *referent,
                            ),
                            _ => false,
                        }
                    } else {
                        false
                    };
                let lent = self.captured_loan(place, declared, captured, None)?;
                let storage = if reinterpret && !shared_descriptor {
                    let byte_offset = self.zero(
                        ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                64,
                            )
                            .expect("u64 is valid"),
                        ),
                        expression.source,
                    )?;
                    Some(terminal_psi::ReferenceStorageView {
                        byte_offset,
                        stored_scalar: match self.record_type(referent)?.shape {
                            StorageShape::PrimitiveScalar { .. } => {
                                place.result.and_then(ValueType::scalar)
                            }
                            _ => None,
                        },
                    })
                } else {
                    None
                };
                let operation = self.operation_identity(expression.source);
                let before = self.here()?;
                self.obligation(
                    ObligationKind::Loan {
                        captured: lent.place,
                        access: *access,
                        lender: lent.lender,
                    },
                    before,
                    expression.source,
                );
                let source = StructuralArgument {
                    place: lent.argument.0,
                    path: self.storage_path(
                        &lent.argument.1,
                        ExecutionSite::Operation(operation),
                        expression.source,
                    )?,
                    access: lent.argument.2,
                };
                let (root, place) = self.produce(
                    operation,
                    value_type,
                    OperationKind::EstablishReference { source, storage },
                )?;
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::EstablishAccessReference {
                access,
                place,
                resident,
            } => {
                let Some(value_type @ ValueType::Record(record, _, _)) = expression.result else {
                    return Err(self.internal("placed access reference has no record result"));
                };
                let StorageShape::Reference {
                    access: declared, ..
                } = self.record_type(record)?.shape
                else {
                    return Err(
                        self.internal("placed access reference has no reference descriptor type")
                    );
                };
                if declared != borrowed_access(*access) {
                    return Err(self.internal("placed access reference changed its source access"));
                }
                let captured = continuing!(self.capture_loan_backing(place, *access));
                let lent = self.captured_loan(place, declared, captured, None)?;
                let resident = match resident {
                    None => None,
                    Some(info) => {
                        let granted = self
                            .qualifications
                            .structural_domain_id(info.granted, info.extent_carrier)
                            .ok_or_else(|| {
                                self.internal(
                                    "resident access reference lost its Granted domain identity",
                                )
                            })?;
                        let resident = self
                            .qualifications
                            .structural_domain_id(info.resident, info.extent_carrier)
                            .ok_or_else(|| {
                                self.internal(
                                    "resident access reference lost its Resident domain identity",
                                )
                            })?;
                        Some(terminal_psi::ResidentReferenceSource {
                            base: info.base,
                            length: info.length,
                            granted,
                            resident,
                        })
                    }
                };
                let operation = self.operation_identity(expression.source);
                let before = self.here()?;
                self.obligation(
                    ObligationKind::Loan {
                        captured: lent.place,
                        access: *access,
                        lender: lent.lender,
                    },
                    before,
                    expression.source,
                );
                let source = StructuralArgument {
                    place: lent.argument.0,
                    path: self.storage_path(
                        &lent.argument.1,
                        ExecutionSite::Operation(operation),
                        expression.source,
                    )?,
                    access: lent.argument.2,
                };
                let (root, place) = self.produce(
                    operation,
                    value_type,
                    OperationKind::EstablishAccessReference { source, resident },
                )?;
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::NativeBorrow {
                operation: form,
                operand,
                ..
            } => {
                use language_core::sealed_intrinsics::NativeBorrow;
                let (operation, kind, backing) = match form {
                    NativeBorrow::SharedAt | NativeBorrow::MutableAt => {
                        let address = continuing!(self.scalar(operand));
                        (
                            self.operation_identity(expression.source),
                            OperationKind::BorrowAt { address },
                            None,
                        )
                    }
                    NativeBorrow::Upgrade => {
                        let at = continuing!(self.located(operand));
                        let operation = self.operation_identity(expression.source);
                        let path = self.storage_path(
                            &at.path,
                            ExecutionSite::Operation(operation),
                            expression.source,
                        )?;
                        let captured = match self.record_type(at.record)?.shape {
                            StorageShape::Reference { .. } => {
                                self.step(at.place, Step::Referent { owner: at.record })?
                            }
                            StorageShape::ByteSequence(_) | StorageShape::ElementView { .. } => {
                                at.place
                            }
                            _ => {
                                return Err(self.internal(
                                    "upgrade operand has no reference or view descriptor",
                                ));
                            }
                        };
                        let lender = if self.root_loan_access(at.root).is_some() {
                            Lender::Incoming
                        } else {
                            Lender::Owner
                        };
                        (
                            operation,
                            OperationKind::UpgradeMutability {
                                source: StructuralArgument {
                                    place: at.root,
                                    path,
                                    access: StructuralAccess::SharedBorrow,
                                },
                            },
                            Some((captured, lender)),
                        )
                    }
                };
                let before = self.here()?;
                let (root, place) = self.produce(operation, value_type, kind)?;
                let (captured, lender) = backing.unwrap_or((place, Lender::NativeAddress));
                let access = if *form == NativeBorrow::SharedAt {
                    language_core::ReferenceAccess::Shared
                } else {
                    language_core::ReferenceAccess::Mutable
                };
                self.obligation(
                    ObligationKind::Loan {
                        captured,
                        access,
                        lender,
                    },
                    before,
                    expression.source,
                );
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::Referent(_) => {
                let (root, path, place, _) = continuing!(self.capture_place(expression));
                Ok(Reached::Value(Located {
                    root,
                    path,
                    place,
                    record,
                    fresh: false,
                }))
            }
        }
    }

    /// Evaluates a record-typed expression to a root that holds its value
    /// and that nothing else names. A literal or call is its own fresh root;
    /// a slot or member path is copied only with declared copy permission.
    /// Owned transport vacates that region with `MoveStructuralValue`; an
    /// exclusive borrowed source uses `MoveStructuralField`, retaining its
    /// storage and restoration debt instead of consuming the incoming loan.
    pub(super) fn record(&mut self, expression: &Expression) -> Evaluation<PlaceId> {
        // A block's value is its final value, formed after its statements.
        if let ExpressionKind::Block { statements, value } = &expression.kind {
            for statement in statements {
                continuing!(self.statement(statement));
            }
            let Some(value) = value else {
                return Err(self.internal("a structural block value has no final value"));
            };
            return self.record(value);
        }
        let root = continuing!(self.owned_record(expression));
        if self.empty_owned_value(root) {
            // Keep the actual owned Empty expression as the completion. It
            // cannot initialize a receiver, form a call argument or become a
            // sibling value, so every consumer sees the same ended path.
            self.return_record(root, expression.source)?;
            Ok(Reached::Ended(expression.source))
        } else {
            Ok(Reached::Value(root))
        }
    }

    fn owned_record(&mut self, expression: &Expression) -> Evaluation<PlaceId> {
        let value_type = expression
            .result
            .ok_or_else(|| self.internal("a structural operand has no complete value type"))?;
        let at = continuing!(self.located(expression));
        if at.fresh && at.path.is_empty() {
            return Ok(Reached::Value(at.root));
        }
        self.copy_or_move_record(at, value_type, expression.source)
    }

    fn copy_or_move_record(
        &mut self,
        at: Located,
        value_type: ValueType,
        source: SourceOrigin,
    ) -> Evaluation<PlaceId> {
        self.readable_contents(at.root, &at.path, source)?;
        let moving = !self.record_type(at.record)?.is_copyable();
        let root_access = self.root_loan_access(at.root);
        let borrowed = root_access.is_some();
        let mut window = borrowed;
        let mut exclusive_path = !borrowed || root_access == Some(StructuralAccess::MutableBorrow);
        for step in &at.path {
            if let Step::Referent { owner } = step {
                window = true;
                exclusive_path &= matches!(
                    self.record_type(*owner)?.shape,
                    StorageShape::Reference {
                        access: StructuralAccess::MutableBorrow,
                        ..
                    }
                );
            }
        }
        let view = self.element_view_projection(at.root, &at.path)?;
        if let Some((descriptor, _, _)) = &view {
            window = true;
            exclusive_path &= match self.record_type(descriptor.record)?.shape {
                StorageShape::ElementView {
                    access: Some(StructuralAccess::MutableBorrow),
                    ..
                }
                | StorageShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(StructuralAccess::MutableBorrow),
                    }
                    | terminal_psi::ByteSequenceCarrier::BoundedView {
                        access: Some(StructuralAccess::MutableBorrow),
                        ..
                    },
                ) => true,
                StorageShape::ElementView { access: None, .. }
                | StorageShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { access: None }
                    | terminal_psi::ByteSequenceCarrier::BoundedView { access: None, .. },
                ) => root_access == Some(StructuralAccess::MutableBorrow),
                _ => false,
            };
        }
        // ownership.md, "Borrowed-storage invariant windows": "An owned move
        // out of a place reached through `@mutable` may temporarily leave that
        // place unestablished." The move below vacates exactly that place;
        // whether it holds a value again where the borrow returns to its
        // owner is the checker's judgment of the lowered machine, not a
        // claim made here. A shared formal lends no such window. The empty
        // path selects the whole referent's contents, retaining its loan and
        // storage just as a projected window does.
        if moving && window && !exclusive_path {
            return Err(refuse(
                self.id,
                Construct::Machine,
                Unserved::Expression("owned extraction from borrowed storage"),
            ));
        }
        // A hidden field has one declared storage type. Each extraction
        // produces the type belonging to the opening of this package value.
        let projection = match (self.records.field_openings.get(source), at.path.last()) {
            (Some(projection), Some(Step::Field { owner, field })) => {
                let stored = self
                    .record_type(*owner)?
                    .fields()
                    .get(*field)
                    .ok_or_else(|| self.internal("a projected field has no structural identity"))?;
                Some((projection.clone(), *owner, stored.id, stored.value_type))
            }
            _ => None,
        };
        self.name_contents(
            at.place,
            projection.as_ref().map_or(value_type, |row| row.3),
        )?;
        // Whole records still select an element. Retain this descriptor's
        // current length immediately before the indexed copy or move.
        if let Some((descriptor, _, _)) = &view {
            self.collection_length_at(descriptor, source)?;
        }
        let operation = self.operation_identity(source);
        let path = self.storage_path(&at.path, ExecutionSite::Operation(operation), source)?;
        if let Some((projection, owner, field, _)) = projection {
            let Some((StructuralPathSegment::Field(_), subject_path)) = path.split_last() else {
                return Err(
                    self.internal("a hidden field extraction has no final field projection")
                );
            };
            let subject = StructuralArgument {
                place: at.root,
                path: subject_path.to_vec(),
                access: StructuralAccess::SharedBorrow,
            };
            self.package_projection_site(projection, subject, owner, field, operation, None)?;
        }
        let (root, exact) = self.produce(
            operation,
            value_type,
            if moving && window {
                OperationKind::MoveStructuralField {
                    source: at.root,
                    path,
                    field: None,
                }
            } else if moving {
                OperationKind::MoveStructuralValue {
                    source: StructuralArgument {
                        place: at.root,
                        path,
                        access: StructuralAccess::Owned,
                    },
                }
            } else {
                OperationKind::StructuralLeafCopy {
                    source: at.root,
                    path,
                }
            },
        )?;
        // The copy's source is the operation's own `source` and `path`; the
        // row says only that the fresh root has new contents.
        self.write(
            exact,
            ProgramPoint::AfterOperation(operation),
            Content::Overwritten,
        )?;
        if moving {
            self.write(
                at.place,
                ProgramPoint::AfterOperation(operation),
                Content::Vacated,
            )?;
            if at.path.is_empty() && !borrowed {
                self.retire_homes(&[], source)?;
            }
        }
        Ok(Reached::Value(root))
    }

    /// A named affine local has its own home: the initializer transfers into
    /// it rather than becoming another name for a call result or parameter.
    /// Capture all operands before the continuation can dispose the previous
    /// binding. Only a `let` binds a record local: a later whole assignment
    /// stores into this home (`store`), so live loans see the write.
    pub(super) fn bind_record(&mut self, expression: &Expression) -> Evaluation<PlaceId> {
        let Some(value_type @ ValueType::Record(record, _, _)) = expression.result else {
            return Err(self.internal("a scalar initializer is used as a record"));
        };
        let value = continuing!(self.record(expression));
        if self.record_type(record)?.is_copyable() {
            return Ok(Reached::Value(value));
        }
        self.retire_homes(&[], expression.source)?;
        let reserve = self.operation_identity(expression.source);
        let (home, exact) = self.produce(
            reserve,
            value_type,
            OperationKind::EstablishStructuralLocal {},
        )?;
        self.write(
            exact,
            ProgramPoint::AfterOperation(reserve),
            Content::Vacated,
        )?;
        let store = self.operation_identity(expression.source);
        self.emit(
            store,
            None,
            OperationKind::StoreStructuralField {
                disposition: StructuralStoreDisposition::Vacant,
                destination: home,
                path: Vec::new(),
                field: None,
                value: StructuralArgument::whole(value, StructuralAccess::Owned),
            },
        )?;
        self.write(
            exact,
            ProgramPoint::AfterOperation(store),
            Content::Overwritten,
        )?;
        self.retire_homes(&[value], expression.source)?;
        Ok(Reached::Value(home))
    }

    /// The place a loan lends, as the call passes it: the lent place's root
    /// and storage path with the loan's access, the place's interned row,
    /// and where its authority comes from. loans.md: "Loan formation
    /// captures a place, not a live selector expression."
    ///
    /// Case and field steps stay on the loan, so checking still requires
    /// the selected case to be active. A scalar lender already has the
    /// home established at its binding.
    pub(super) fn lend(
        &mut self,
        place: &Expression,
        access: language_core::ReferenceAccess,
        has_later_argument: bool,
    ) -> Evaluation<Lent> {
        let value_type = place
            .result
            .ok_or_else(|| self.internal("a loan of a Unit value"))?;
        let lent_access = borrowed_access(access);
        if matches!(place.kind, ExpressionKind::OwnedTemporary { .. }) {
            // A returned reference or a folded call can keep borrowing
            // this backing. It belongs to ordinary owned-root cleanup.
            let captured = continuing!(self.capture_place(place));
            return self
                .captured_loan(place, lent_access, captured, None)
                .map(Reached::Value);
        }
        let shared_view = match value_type {
            ValueType::Record(record, _, _) => match &self.record_type(record)?.shape {
                StorageShape::ByteSequence(carrier) if carrier.is_shared_readable_view() => {
                    Some(record)
                }
                StorageShape::ElementView {
                    access: Some(StructuralAccess::SharedBorrow),
                    ..
                } => Some(record),
                _ => None,
            },
            _ => None,
        };
        let (root, steps, exact, actual, temporary) = if let Some(record) = shared_view
            && access == language_core::ReferenceAccess::Shared
        {
            // A view argument captures its descriptor now, before later
            // arguments can replace the source slot. The ordinary copy
            // retains the original backing and its exact source version;
            // the call borrows this value, not the carrier's old home.
            if !self.record_type(record)?.is_copyable() {
                return Err(refuse(
                    self.id,
                    Construct::Machine,
                    Unserved::Call("shared-view descriptor without copy permission"),
                ));
            }
            // The copy is the same view, in the same domains
            // (`@[u8] in Path` lent to a formal of that type).
            let root = continuing!(self.record(place));
            (
                root,
                Vec::new(),
                self.exact_root(root)?,
                value_type,
                Some(root),
            )
        } else if matches!(value_type, ValueType::Record(..)) {
            // Structural values already have a canonical location. Borrow
            // that location without copying affine permission; a fresh
            // operation result is temporary for this call.
            let at = continuing!(self.located(place));
            let temporary = at.fresh.then_some(at.root);
            (at.root, at.path, at.place, value_type, temporary)
        } else {
            let (root, steps, exact, actual) = continuing!(self.capture_place(place));
            (root, steps, exact, actual, None)
        };
        // An address used after another operand or restored after an exclusive
        // call needs its own captured home. An immediate shared observation
        // can use the evaluated path at the call itself.
        let (root, steps, exact) = if has_later_argument || access.is_exclusive() {
            self.capture_view_element(root, steps, exact, lent_access, place.source)?
        } else {
            (root, steps, exact)
        };
        self.captured_loan(place, lent_access, (root, steps, exact, actual), temporary)
            .map(Reached::Value)
    }

    fn captured_loan(
        &mut self,
        place: &Expression,
        lent_access: StructuralAccess,
        (root, steps, exact, actual): (PlaceId, Vec<Step>, ExactPlaceId, ValueType),
        temporary: Option<PlaceId>,
    ) -> Checked<Lent> {
        // A reference or view captures its single operand at formation. Keep
        // the measured descriptor and selector together for its bounds check.
        // A staged call operand already holds its captured address in a root.
        self.measure_indexed_views(root, &steps, place.source)?;
        let value_type = place
            .result
            .ok_or_else(|| self.internal("a loan of a Unit value"))?;
        if actual.erased() != value_type.erased() {
            return Err(self.internal("a loan has another type than its captured place"));
        }
        self.name_contents(exact, value_type)?;
        if lent_access != StructuralAccess::SharedBorrow {
            self.touch_selected(exact)?;
        }
        let lender = if self.root_loan_access(root).is_some() {
            Lender::Incoming
        } else {
            Lender::Owner
        };
        Ok(Lent {
            argument: (root, steps, lent_access),
            place: exact,
            lender,
            temporary,
        })
    }

    pub(super) fn atomic_access(
        &mut self,
        access: &crate::body::AtomicAccess,
        result: Option<ValueType>,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let (root, steps, exact, _) = continuing!(self.capture_place(&access.place));
        let (root, steps, exact) = if access.operands.is_empty() {
            (root, steps, exact)
        } else {
            self.capture_view_element(root, steps, exact, StructuralAccess::SharedBorrow, source)?
        };
        let mut values = Vec::with_capacity(access.operands.len());
        for operand in &access.operands {
            values.push(continuing!(self.scalar(operand)));
        }
        // A dynamic index is proved at the actual atomic access after the
        // arguments have been evaluated. Their operations can change the site.
        let operation = self.operation_identity(source);
        let path = self.storage_path(
            &steps,
            terminal_check_tables::obligations::ExecutionSite::Operation(operation),
            source,
        )?;
        let event = access.event.try_map(|position| {
            values.get(position).copied().ok_or_else(|| {
                self.internal("atomic event operand is outside its evaluation roster")
            })
        })?;
        let kind = OperationKind::AtomicAccess {
            place: root,
            path,
            event,
            resident_obligation: None,
        };
        if let (
            Some(ValueType::Record(record, _, _)),
            terminal_psi::AtomicAccessEvent::CompareExchange {
                expected,
                replacement,
                ..
            },
            language_core::atomic::AtomicExpressionResultCustody::Exchange(identity),
        ) = (result, event, access.result)
        {
            let scalar = self
                .tables
                .values
                .get(expected)
                .ok_or_else(|| self.internal("missing compared word"))?
                .scalar_type;
            let Value::Scalar(prior) = self.emit(operation, Some(scalar), kind)? else {
                return Err(self.internal("a decisive exchange did not produce its observation"));
            };
            self.write(
                exact,
                ProgramPoint::AfterOperation(operation),
                Content::Overwritten,
            )?;
            let Value::Scalar(exchanged) = self.strict(
                crate::body::Strict::Equal,
                scalar,
                prior,
                expected,
                Some(ScalarType::Boolean),
                source,
            )?
            else {
                return Err(self.internal("a compared word did not produce a Boolean"));
            };
            // The decisive primitive returns its actual observation. Construct
            // the two specified result cases without another load of the cell.
            let [mismatch, success] = identity.cases() else {
                return Err(self.internal("a decisive exchange must have two cases"));
            };
            let payload = |case: &language_core::atomic::AtomicCompareExchangeOutcomeCaseSchema| {
                use language_core::atomic::AtomicCompareExchangeOutcomePayload::*;
                case.payload.map(|field| match field {
                    Proposed => replacement,
                    Observed | Displaced => prior,
                })
            };
            return self.select_cases(
                exchanged,
                record,
                (1, payload(success).as_slice()),
                (0, payload(mismatch).as_slice()),
                source,
            );
        }
        let value = match result {
            Some(ty @ ValueType::Record(..)) => {
                let (root, stored) = self.produce(operation, ty, kind)?;
                self.unknown_contents(stored, operation)?;
                self.name_contents(stored, ty)?;
                Value::Record(root)
            }
            Some(ValueType::Scalar(scalar, _)) => self.emit(operation, Some(scalar), kind)?,
            None => self.emit(operation, None, kind)?,
            Some(ValueType::Rigid(_)) => {
                return Err(self.internal("atomic event has a rigid result"));
            }
        };
        if event.modifies_resident() {
            self.write(
                exact,
                ProgramPoint::AfterOperation(operation),
                Content::Overwritten,
            )?;
        }
        Ok(Reached::Value(value))
    }

    /// A fresh shared descriptor consumed by another loan has not escaped or
    /// been overwritten. Capture its original place once when its exact type
    /// is unchanged. This retains field codecs and dynamic selectors; stored
    /// descriptors and exclusive formations keep their ordinary loan chain.
    fn capture_loan_backing(
        &mut self,
        expression: &Expression,
        access: language_core::ReferenceAccess,
    ) -> Evaluation<(PlaceId, Vec<Step>, ExactPlaceId, ValueType)> {
        if access == language_core::ReferenceAccess::Shared
            && let ExpressionKind::Referent(descriptor) = &expression.kind
            && let ExpressionKind::Borrow {
                access: language_core::ReferenceAccess::Shared,
                place,
                ..
            } = &descriptor.kind
            && let Some(ValueType::Record(reference, qualification, _)) = descriptor.result
            && let StorageShape::Reference {
                referent,
                access: StructuralAccess::SharedBorrow,
            } = self.record_type(reference)?.shape
            && place.result.map(ValueType::erased)
                == Some(self.storage_value_type(referent, qualification)?.erased())
            && expression.result.map(ValueType::erased) == place.result.map(ValueType::erased)
        {
            return self.capture_place(place);
        }
        self.capture_place(expression)
    }

    /// Capture an existing place using the same expression and declared
    /// storage types for a loan or assignment. Only index operands evaluate;
    /// a saved subject already holds its captured selectors.
    fn capture_place(
        &mut self,
        expression: &Expression,
    ) -> Evaluation<(PlaceId, Vec<Step>, ExactPlaceId, ValueType)> {
        self.capture_place_as(expression, None)
    }

    fn capture_place_as(
        &mut self,
        expression: &Expression,
        opened_field: Option<ValueType>,
    ) -> Evaluation<(PlaceId, Vec<Step>, ExactPlaceId, ValueType)> {
        let captured = match &expression.kind {
            ExpressionKind::OwnedTemporary {
                value, scalar_home, ..
            } => {
                let actual = value
                    .result
                    .ok_or_else(|| self.internal("a borrowed temporary has no carrier"))?;
                if let Some(home) = scalar_home {
                    let scalar = continuing!(self.scalar(value));
                    let root = self.establish_home(scalar, *home, expression.source)?;
                    (root, Vec::new(), self.exact_root(root)?, actual)
                } else {
                    let at = continuing!(self.located(value));
                    if !at.fresh || !at.path.is_empty() {
                        return Err(
                            self.internal("a borrowed temporary did not produce its own storage")
                        );
                    }
                    (at.root, at.path, at.place, actual)
                }
            }
            ExpressionKind::Slot(slot) => {
                let value_type = self.slot_type(*slot)?;
                let bound = *self.slot_mut(*slot)?;
                if let Some(Bound::Observed(index)) = bound {
                    let at = &self.observed[index];
                    return Ok(Reached::Value((
                        at.root,
                        at.path.clone(),
                        at.place,
                        value_type,
                    )));
                }
                let root = match bound {
                    Some(Bound::Home(root) | Bound::Record(root)) => root,
                    _ => return Err(self.internal("a captured slot holds no storage")),
                };
                (root, Vec::new(), self.exact_root(root)?, value_type)
            }
            ExpressionKind::Referent(descriptor) => {
                let Some(ValueType::Record(_, qualification, _)) = descriptor.result else {
                    return Err(self.internal("a reference crossing has no descriptor value"));
                };
                let mut at = continuing!(self.located(descriptor));
                let StorageShape::Reference { referent, .. } = self.record_type(at.record)?.shape
                else {
                    return Err(self.internal("a reference crossing lost its descriptor type"));
                };
                let step = Step::Referent { owner: at.record };
                at.place = self.step(at.place, step)?;
                at.path.push(step);
                let actual = expression
                    .result
                    .ok_or_else(|| self.internal("a referent has no value type"))?;
                if actual.erased() != self.storage_value_type(referent, qualification)?.erased() {
                    return Err(self.internal("a reference crossing changed its referent type"));
                }
                (at.root, at.path, at.place, actual)
            }
            ExpressionKind::Field { base, field } => {
                let (root, mut steps, parent, ValueType::Record(owner, _, _)) =
                    continuing!(self.capture_place(base))
                else {
                    return Err(self.internal("a field place crosses scalar storage"));
                };
                let step = Step::Field {
                    owner,
                    field: *field,
                };
                let value_type = opened_field.unwrap_or(self.declared(step)?.value_type);
                let exact = self.step(parent, step)?;
                steps.push(step);
                (root, steps, exact, value_type)
            }
            ExpressionKind::ByteElement {
                base,
                index,
                element,
            } => {
                let (root, mut steps, parent, ValueType::Record(owner, _, _)) =
                    continuing!(self.capture_place(base))
                else {
                    return Err(self.internal("an indexed byte crosses scalar storage"));
                };
                if !matches!(
                    self.record_type(owner)?.shape,
                    StorageShape::ByteSequence(_)
                ) {
                    return Err(self.internal("an indexed byte has no byte storage"));
                }
                let value_type = self.storage_value_type(*element, Qualification::NONE)?;
                if !matches!(value_type, ValueType::Scalar(ScalarType::Integer(integer), Qualification::NONE)
                    if integer.sign() == semantic_vocabulary::IntegerSign::Unsigned && integer.bits() == Some(8) && !integer.is_address())
                {
                    return Err(self.internal("an indexed byte changed its actual scalar carrier"));
                }
                let step = continuing!(self.index_step(owner, *element, index));
                let exact = self.step(parent, step)?;
                steps.push(step);
                (root, steps, exact, value_type)
            }
            ExpressionKind::Index { base, index } => {
                let (root, mut steps, parent, ValueType::Record(owner, _, _)) =
                    continuing!(self.capture_place(base))
                else {
                    return Err(self.internal("an indexed place crosses scalar storage"));
                };
                let (element, qualification, _) = self.array_element(owner)?;
                let value_type = self.storage_value_type(element, qualification)?;
                let step = continuing!(self.index_step(owner, element, index));
                let exact = self.step(parent, step)?;
                steps.push(step);
                (root, steps, exact, value_type)
            }
            ExpressionKind::Payload { base, case, field } => {
                let (root, mut steps, parent, ValueType::Record(owner, _, _)) =
                    continuing!(self.capture_place(base))
                else {
                    return Err(self.internal("a payload place crosses scalar storage"));
                };
                let step = Step::Payload {
                    owner,
                    case: *case,
                    field: *field,
                };
                let value_type = self.declared(step)?.value_type;
                let exact = self.step(parent, step)?;
                steps.push(step);
                (root, steps, exact, value_type)
            }
            ExpressionKind::SavedSubject(_) => {
                let at = continuing!(self.located(expression));
                if at.fresh {
                    return Err(self.internal("a capture names newly produced storage"));
                }
                (at.root, at.path, at.place, ValueType::record(at.record))
            }
            _ => return Err(self.internal("a destination does not name existing storage")),
        };
        if expression
            .result
            .is_some_and(|declared| declared.erased() != captured.3.erased())
        {
            return Err(self.internal("a captured place has another declared type"));
        }
        Ok(Reached::Value(captured))
    }

    /// A home for an SSA scalar holding `value`: one `EstablishPrimitiveLocal`
    /// and the row that says the home holds that value.
    pub(super) fn establish_home(
        &mut self,
        value: ValueId,
        home: StructuralTypeId,
        source: SourceOrigin,
    ) -> Checked<PlaceId> {
        let operation = self.operation_identity(source);
        let (root, exact) = self.produce(
            operation,
            ValueType::record(home),
            OperationKind::EstablishPrimitiveLocal {
                value,
                range_obligation: None,
            },
        )?;
        self.write(
            exact,
            ProgramPoint::AfterOperation(operation),
            Content::Value(value),
        )?;
        Ok(root)
    }

    /// `R { a: x, b: y }`: the operands in authored order, then one
    /// `EstablishRecord` whose roster is in declaration order
    /// (structural_access.md: "a complete roster of declaration-identified
    /// field operands"), then one write per field of the fresh root.
    fn establish(
        &mut self,
        record: StructuralTypeId,
        fields: &[(usize, Expression)],
        erased: &[(semantic_vocabulary::StructuralFieldId, Expression)],
        package_witnesses: &[StructuralTypeId],
        source: SourceOrigin,
    ) -> Evaluation<(PlaceId, ExactPlaceId)> {
        let declared = self.record_type(record)?.fields();
        let mut operands: Vec<Option<Operand>> = vec![None; declared.len()];
        for (position, operand) in fields {
            let field = declared
                .get(*position)
                .ok_or_else(|| self.internal("a literal names a field past its record"))?;
            let evaluated = match field.value_type {
                ValueType::Rigid(_) => return Err(self.internal("a field of a rigid type")),
                ValueType::Scalar(..) => Operand::Scalar(continuing!(self.scalar(operand))),
                ValueType::Record(_, _, _) => Operand::Record(continuing!(self.record(operand))),
            };
            if operands[*position].replace(evaluated).is_some() {
                return Err(self.internal("a literal names a field twice"));
            }
        }
        let mut roster = Vec::with_capacity(declared.len());
        let mut initializers = Vec::with_capacity(declared.len());
        for (field, operand) in declared.iter().zip(operands) {
            let operand = operand.ok_or_else(|| self.internal("a literal misses a field"))?;
            roster.push((field, operand));
            initializers.push(RecordFieldInitializer {
                field: field.id,
                value: match operand {
                    // A plain scalar field has no declared range, so it
                    // carries no obligation (structural_access.md:
                    // "unbounded fields must not carry one").
                    Operand::Scalar(value) => RecordFieldValue::Scalar {
                        value,
                        range_obligation: None,
                    },
                    Operand::Record(root) => RecordFieldValue::Structural(
                        StructuralArgument::whole(root, StructuralAccess::Owned),
                    ),
                },
            });
        }
        if self.record_type(record)?.authored_layout {
            if !package_witnesses.is_empty() {
                return Err(
                    self.internal("package construction requires an ordinary record layout")
                );
            }
            return self.establish_laid_out(record, roster, source);
        }
        let operation = self.operation_identity(source);
        if !package_witnesses.is_empty() {
            self.packages.sites.push(terminal_psi::TerminalPackageSite {
                machine: self.id,
                operation,
                event: terminal_psi::TerminalPackageEvent::Construct {
                    witnesses: package_witnesses.to_vec(),
                },
            });
        }
        let mut captured_erased = Vec::with_capacity(erased.len());
        for (field, expression) in erased {
            let witness = self.witness(expression)?;
            let term = witness.term(&self.erased_applications);
            captured_erased.push((*field, term.clone()));
            self.tables
                .erased_field_terms
                .push(terminal_check_tables::ErasedFieldTerm {
                    operation,
                    field: *field,
                    term,
                });
        }

        let (root, exact) = self.produce(
            operation,
            ValueType::record(record),
            OperationKind::EstablishRecord {
                fields: initializers,
            },
        )?;
        for (field, term) in captured_erased {
            self.place_value_indices.insert((root, field), term);
        }
        let at = ProgramPoint::AfterOperation(operation);
        for (field, operand) in roster {
            let leaf = self.project(exact, Segment::Field(field.id))?;
            match operand {
                Operand::Scalar(value) => self.write(leaf, at, Content::Value(value))?,
                // The operand root is named by the establishment's own
                // roster; the row says only that the field has new contents.
                Operand::Record(_) => self.write(leaf, at, Content::Overwritten)?,
            }
        }
        Ok(Reached::Value((root, exact)))
    }

    /// A literal of `LayoutStorage<T, Policy>` storage. A byte view of
    /// that storage observes every byte of the selected plan, padding
    /// included, and padding has no zero promise of its own (layouts/plans.md,
    /// "Padding has no universal zero/sign-extension promise"). The literal
    /// is therefore the zero value followed by one store per field, the same
    /// operations as `let x: T;` and its field assignments: each byte then
    /// has contents, and each store owes the record's clauses as an
    /// assignment does.
    fn establish_laid_out(
        &mut self,
        record: StructuralTypeId,
        roster: Vec<(&RecordField, Operand)>,
        source: SourceOrigin,
    ) -> Evaluation<(PlaceId, ExactPlaceId)> {
        let (root, exact) = self.establish_zeroed(ValueType::record(record), source)?;
        let fields = roster
            .into_iter()
            .map(|(field, operand)| (field.id, operand))
            .collect::<Vec<_>>();
        for (position, (field, operand)) in fields.into_iter().enumerate() {
            let operation = self.operation_identity(source);

            let leaf = self.project(exact, Segment::Field(field))?;
            let at = ProgramPoint::AfterOperation(operation);
            match operand {
                Operand::Scalar(value) => {
                    let path =
                        self.storage_path(&[], ExecutionSite::Operation(operation), source)?;
                    self.emit(
                        operation,
                        None,
                        OperationKind::StructuralScalarFieldStore {
                            destination: root,
                            path,
                            field,
                            value,
                            range_obligation: None,
                        },
                    )?;
                    self.write(leaf, at, Content::Value(value))?;
                }
                Operand::Record(child) => {
                    let path = self.storage_path(
                        &[Step::Field {
                            owner: record,
                            field: position,
                        }],
                        ExecutionSite::Operation(operation),
                        source,
                    )?;
                    self.emit(
                        operation,
                        None,
                        OperationKind::StoreStructuralField {
                            disposition: StructuralStoreDisposition::ReplaceDiscardable,
                            destination: root,
                            path,
                            field: None,
                            value: StructuralArgument::whole(child, StructuralAccess::Owned),
                        },
                    )?;
                    self.write(leaf, at, Content::Overwritten)?;
                }
            }
        }
        Ok(Reached::Value((root, exact)))
    }

    fn establish_array(
        &mut self,
        array: StructuralTypeId,
        elements: &[Expression],
        source: SourceOrigin,
    ) -> Evaluation<(PlaceId, ExactPlaceId)> {
        let (element_type, qualification, length) = self.array_element(array)?;
        if let CollectionExtent::Fixed(length) = length
            && u64::try_from(elements.len()).ok() != Some(length)
        {
            return Err(self.internal("an array literal has another extent than its type"));
        }
        let value_type = self.storage_value_type(element_type, qualification)?;
        let mut operands = Vec::with_capacity(elements.len());
        for element in elements {
            if element.result.map(ValueType::erased) != Some(value_type.erased()) {
                return Err(self.internal("an array literal element has another type"));
            }
            operands.push(match value_type {
                ValueType::Scalar(..) => {
                    let value = continuing!(self.scalar(element));
                    if length == CollectionExtent::StoredLength {
                        let identity = self.record_type(element_type)?.identity.as_str();
                        let home = self
                            .records
                            .primitive(value_type, Some(identity), self.id)?;
                        Operand::Record(self.establish_home(value, home, source)?)
                    } else {
                        Operand::Scalar(value)
                    }
                }
                ValueType::Record(_, _, _) => Operand::Record(continuing!(self.record(element))),
                ValueType::Rigid(_) => return Err(self.internal("a rigid array element")),
            });
        }
        let kind =
            match value_type {
                _ if length == CollectionExtent::StoredLength => {
                    OperationKind::EstablishStructuralArray {
                        elements: operands
                            .iter()
                            .map(|operand| match operand {
                                Operand::Record(root) => {
                                    Ok(StructuralArgument::whole(*root, StructuralAccess::Owned))
                                }
                                _ => Err(self
                                    .internal("a sequence element lost its exact structural home")),
                            })
                            .collect::<Checked<_>>()?,
                    }
                }
                ValueType::Scalar(..) => OperationKind::EstablishScalarArray {
                    elements: operands
                        .iter()
                        .map(|operand| match operand {
                            Operand::Scalar(value) => Ok(*value),
                            _ => Err(self.internal("a non-scalar array element")),
                        })
                        .collect::<Checked<_>>()?,
                },
                ValueType::Record(_, _, _) => OperationKind::EstablishStructuralArray {
                    elements: operands
                        .iter()
                        .map(|operand| match operand {
                            Operand::Record(root) => {
                                Ok(StructuralArgument::whole(*root, StructuralAccess::Owned))
                            }
                            _ => Err(self.internal("a non-structural array element")),
                        })
                        .collect::<Checked<_>>()?,
                },
                ValueType::Rigid(_) => return Err(self.internal("a rigid array element")),
            };
        let operation = self.operation_identity(source);
        let (root, exact) = self.produce(operation, ValueType::record(array), kind)?;
        self.write(
            exact,
            ProgramPoint::AfterOperation(operation),
            Content::Overwritten,
        )?;
        // A stored-length collection establishes its descriptor, and an array
        // with a symbolic or target-dependent extent has no fixed-index child
        // places before closure. The element operands remain on the
        // constructor operation.
        if matches!(
            length,
            CollectionExtent::StoredLength
                | CollectionExtent::Parameter { .. }
                | CollectionExtent::Application(_)
        ) {
            return Ok(Reached::Value((root, exact)));
        }
        for (index, operand) in operands.into_iter().enumerate() {
            let index = u64::try_from(index)
                .map_err(|_| self.internal("an array element index exceeds u64"))?;
            let leaf = self.project(exact, Segment::FixedIndex(index))?;
            self.write(
                leaf,
                ProgramPoint::AfterOperation(operation),
                match operand {
                    Operand::Scalar(value) => Content::Value(value),
                    Operand::Record(_) => Content::Overwritten,
                },
            )?;
        }
        Ok(Reached::Value((root, exact)))
    }

    /// `S::C { p: x }`: the payload operands in authored order, then one
    /// establishment of the sum as that case (expressions.md: "Record or
    /// case literal | Authored field-expression order."). The operation is
    /// the one the current pipeline emits: `EstablishScalarCase` with no
    /// field for a case without payload, `EstablishStructuralCase` with the
    /// payload roster in declaration order otherwise. A plain payload field
    /// has no declared range, so it carries no obligation.
    ///
    /// The root gets one row for its new contents, then one per payload
    /// field. Which case it now holds is the operation's `result_case`.
    fn establish_case(
        &mut self,
        record: StructuralTypeId,
        case: usize,
        fields: &[(usize, Expression)],
        erased: &[(semantic_vocabulary::StructuralFieldId, Expression)],
        source: SourceOrigin,
    ) -> Evaluation<(PlaceId, ExactPlaceId)> {
        let selected = self.case_of(record, case)?;
        let declared = &selected.fields;
        let mut operands: Vec<Option<Operand>> = vec![None; declared.len()];
        for (position, operand) in fields {
            let field = declared
                .get(*position)
                .ok_or_else(|| self.internal("a literal names a field past its case"))?;
            let evaluated = match field.value_type {
                ValueType::Rigid(_) => return Err(self.internal("a field of a rigid type")),
                ValueType::Scalar(..) => Operand::Scalar(continuing!(self.scalar(operand))),
                ValueType::Record(_, _, _) => Operand::Record(continuing!(self.record(operand))),
            };
            if operands[*position].replace(evaluated).is_some() {
                return Err(self.internal("a literal names a field twice"));
            }
        }
        let established =
            self.establish_evaluated_case(record, selected, operands, erased, source)?;
        Ok(Reached::Value(established))
    }

    /// Build a closed case from already evaluated scalars. A machine primitive
    /// can therefore return ordinary data without evaluating its inputs twice.
    pub(super) fn scalar_case(
        &mut self,
        record: StructuralTypeId,
        case: usize,
        fields: &[ValueId],
        source: SourceOrigin,
    ) -> Checked<Value> {
        let selected = self.case_of(record, case)?;
        if fields.len() != selected.fields.len() {
            return Err(self.internal("wrong field count for a computed case"));
        }
        let operands = fields.iter().map(|id| Some(Operand::Scalar(*id))).collect();
        let (place, _) = self.establish_evaluated_case(record, selected, operands, &[], source)?;
        Ok(Value::Record(place))
    }

    fn establish_evaluated_case(
        &mut self,
        record: StructuralTypeId,
        selected: &'a crate::body::CaseType,
        operands: Vec<Option<Operand>>,
        erased: &[(semantic_vocabulary::StructuralFieldId, Expression)],
        source: SourceOrigin,
    ) -> Checked<(PlaceId, ExactPlaceId)> {
        let declared = &selected.fields;
        let mut roster = Vec::with_capacity(declared.len());
        let mut initializers = Vec::with_capacity(declared.len());
        for (field, operand) in declared.iter().zip(operands) {
            let operand = operand.ok_or_else(|| self.internal("a literal misses a field"))?;
            roster.push((field, operand));
            initializers.push(RecordFieldInitializer {
                field: field.id,
                value: match operand {
                    Operand::Scalar(value) => RecordFieldValue::Scalar {
                        value,
                        range_obligation: None,
                    },
                    Operand::Record(root) => RecordFieldValue::Structural(
                        StructuralArgument::whole(root, StructuralAccess::Owned),
                    ),
                },
            });
        }
        let kind = if initializers.is_empty() {
            OperationKind::EstablishScalarCase {
                result_case: selected.id,
                fields: Vec::new(),
            }
        } else {
            OperationKind::EstablishStructuralCase {
                result_case: selected.id,
                fields: initializers,
            }
        };
        let operation = self.operation_identity(source);
        for (field, expression) in erased {
            let witness = self.witness(expression)?;
            let term = witness.term(&self.erased_applications);
            self.tables
                .erased_field_terms
                .push(terminal_check_tables::ErasedFieldTerm {
                    operation,
                    field: *field,
                    term,
                });
        }
        let (root, exact) = self.produce(operation, ValueType::record(record), kind)?;
        let at = ProgramPoint::AfterOperation(operation);
        self.write(exact, at, Content::Overwritten)?;
        if !roster.is_empty() {
            let payload = self.project(exact, Segment::Case(selected.id))?;
            for (field, operand) in roster {
                let leaf = self.project(payload, Segment::Field(field.id))?;
                match operand {
                    Operand::Scalar(value) => self.write(leaf, at, Content::Value(value))?,
                    Operand::Record(_) => self.write(leaf, at, Content::Overwritten)?,
                }
            }
        }
        Ok((root, exact))
    }

    /// `subject in S::C`: one `StructuralCaseMembership` on the sum the
    /// subject names, in place. structural_access.md: "An empty path
    /// observes the whole root. Relevant record fields ... select the
    /// original backing without copying or borrowing a child."
    pub(super) fn case_membership(
        &mut self,
        subject: &Expression,
        case: usize,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let at = continuing!(self.located(subject));
        let case = self.case_of(at.record, case)?.id;
        let value = self.case_membership_at(&at, case, source)?;
        if at.fresh {
            self.retire_homes(&[at.root], source)?;
        }
        Ok(Reached::Value(value))
    }

    fn case_membership_at(
        &mut self,
        at: &Located,
        case: StructuralCaseId,
        source: SourceOrigin,
    ) -> Checked<Value> {
        self.name_contents(at.place, ValueType::record(at.record))?;
        self.measure_indexed_views(at.root, &at.path, source)?;
        let operation = self.operation_identity(source);
        let path = self.storage_path(&at.path, ExecutionSite::Operation(operation), source)?;
        self.emit(
            operation,
            Some(ScalarType::Boolean),
            OperationKind::StructuralCaseMembership {
                source: at.root,
                path,
                case,
            },
        )
    }

    /// Ends the open block in the `StructuralCase` that observes the sum
    /// `subject` names, and returns the block of each arm in `arms` order
    /// and of the wildcard arm. control_flow.md: "The complete declared case
    /// roster determines its successors independently of case count".
    ///
    /// The roster is built from the declaration's case table, one edge per
    /// declared case in declaration order: to the arm that names the case,
    /// else to the wildcard arm. A case with neither is a compile error of
    /// the program (patterns.md: "Every dispatch must cover the admitted
    /// subject. Missing runtime coverage is a compile error, not an
    /// implicit trap or fallthrough."), reported as `Unestablished` at the
    /// block.
    ///
    /// `wildcard` is the source of the `_` arm, when there is one. A `_` arm
    /// after arms that name every declared case is an authored branch no
    /// arrival takes. state_contracts.md, "Unreachable branches": "This is
    /// an advisory diagnostic, not an inherent language error", and patterns
    /// use "first-match order", so no tag edge enters that arm and no block
    /// is returned for it. `case_decisions` accounts for failed field tests
    /// before recording an unused authored wildcard; private selections do
    /// not produce source advisories. A wildcard reached by an unnamed tag
    /// receives a block like every other arm.
    ///
    /// Each scalar payload field of an arm's case is one parameter of the
    /// arm's block, in declaration order.
    pub(super) fn select(
        &mut self,
        subject: &Expression,
        arms: &[usize],
        wildcard: Option<SourceOrigin>,
        source: SourceOrigin,
        capture: Option<arena::Handle<crate::source_state::expression::CompletedValueCapture>>,
    ) -> Evaluation<CaseSelection> {
        let at = continuing!(self.located(subject));
        self.select_at(at, arms, wildcard, source, capture)
    }

    pub(super) fn capture_match_place(
        &mut self,
        operand: &crate::body::MatchOperand,
    ) -> Evaluation<Option<PlaceId>> {
        let at = continuing!(self.located(&operand.value));
        let temporary = at.fresh.then_some(at.root);
        let place = at.place;
        self.selected.push(Chosen {
            capture: Some((operand.capture, at)),
            place,
            case: None,
            parameters: Vec::new(),
        });
        Ok(Reached::Value(temporary))
    }

    fn select_at(
        &mut self,
        at: Located,
        arms: &[usize],
        wildcard: Option<SourceOrigin>,
        source: SourceOrigin,
        capture: Option<arena::Handle<crate::source_state::expression::CompletedValueCapture>>,
    ) -> Evaluation<CaseSelection> {
        let data = self.record_type(at.record)?;
        if data.cases().is_empty() {
            // A record has one shape, so its dispatch decides nothing and
            // has no case terminator. The one arm that takes every value
            // runs in its own block, with the subject saved for the reads
            // its pattern's bindings became.
            if !arms.is_empty() || wildcard.is_none() {
                return Err(self.internal("a dispatch on storage that is no sum"));
            }
            let block = self.block(source);
            self.jump(block, Vec::new(), source)?;
            return Ok(Reached::Value((
                Vec::new(),
                Some((
                    block,
                    Chosen {
                        capture: capture.map(|id| (id, at.clone())),
                        place: at.place,
                        case: None,
                        parameters: Vec::new(),
                    },
                )),
            )));
        }
        self.measure_indexed_views(at.root, &at.path, source)?;
        let path = self.storage_path(&at.path, ExecutionSite::Block(self.current()?), source)?;
        self.name_contents(at.place, ValueType::record(at.record))?;
        let mut blocks = Vec::with_capacity(arms.len());
        let mut payloads = Vec::with_capacity(arms.len());
        for case in arms {
            let selected = self.case_of(at.record, *case)?;
            let block = self.block(source);
            let mut parameters = Vec::with_capacity(selected.fields.len());
            let mut payload_fields = Vec::new();
            for field in &selected.fields {
                parameters.push(match field.value_type {
                    ValueType::Rigid(_) => return Err(self.internal("a field of a rigid type")),
                    ValueType::Scalar(scalar_type, _) => {
                        let value = self.value(
                            scalar_type,
                            ValueOrigin::BlockParameter {
                                block,
                                position: self.position(payload_fields.len())?,
                            },
                        );
                        self.parameter(block, value, scalar_type)?;
                        self.qualify(value, field.value_type.qualification())?;
                        payload_fields.push(field.id);
                        Some(value)
                    }
                    ValueType::Record(_, _, _) => None,
                });
            }
            blocks.push((
                block,
                Chosen {
                    capture: capture.map(|id| (id, at.clone())),
                    place: at.place,
                    case: Some(*case),
                    parameters,
                },
            ));
            payloads.push(payload_fields);
        }
        let mut rest: Option<(BlockId, Chosen)> = None;
        let mut excluded = Vec::new();
        // Case positions index the declared roster. Prepare the first arm
        // once rather than search all arms for each declared case.
        let mut arm_positions = vec![None; data.cases().len()];
        for (arm, case) in arms.iter().enumerate() {
            let Some(position) = arm_positions.get_mut(*case) else {
                return Err(self.internal("a dispatch arm is outside its sum's case roster"));
            };
            position.get_or_insert(arm);
        }
        let mut edges = Vec::with_capacity(data.cases().len());
        for (position, case) in data.cases().iter().enumerate() {
            let (target, payload_fields) = match arm_positions[position] {
                Some(arm) => (blocks[arm].0, payloads[arm].clone()),
                None if wildcard.is_some() => {
                    let block = match &rest {
                        Some((block, _)) => *block,
                        None => {
                            let block = self.block(source);
                            rest = Some((
                                block,
                                Chosen {
                                    capture: capture.map(|id| (id, at.clone())),
                                    place: at.place,
                                    case: None,
                                    parameters: Vec::new(),
                                },
                            ));
                            block
                        }
                    };
                    (block, Vec::new())
                }
                None if self.records.inhabitation.case_status(at.record, position)
                    == terminal_semantics::inhabitation::Status::ProvedEmpty =>
                {
                    // The complete case roster remains executable control.
                    // Its impossible alternative observes the real payload
                    // namespace; it neither fabricates a value nor acquires
                    // ownership of a payload reached through a loan.
                    let block = self.block(source);
                    let mut payload = path.clone();
                    payload.push(StructuralPathSegment::Case(case.id));
                    excluded.push((block, payload));
                    (block, Vec::new())
                }
                None => {
                    return Err(Refusal {
                        reason: RefusalReason::Unestablished,
                        site: terminal_check_tables::RefusalSite::Machine(
                            self.id,
                            self.current.map_or(Construct::Machine, Construct::Block),
                        ),
                        source_span: None,
                        detail: String::from("a dispatch selects no arm for a declared case"),
                        obligation: None,
                    });
                }
            };
            let edge = self.edge(Destination::Block(target), source)?;
            edges.push(StructuralCaseSuccessorEdge {
                edge,
                target,
                case: case.id,
                payload_fields,
                structural_arguments: Vec::new(),
                cleanup_actions: Vec::new(),
            });
        }
        self.terminate(Terminator::StructuralCase {
            source: at.root,
            path,
            cases: edges,
        })?;
        for (block, path) in excluded {
            self.enter(block);
            let edge = self.edge(Destination::NoNormal, source)?;
            self.terminate(Terminator::EliminateEmpty {
                edge,
                source: at.root,
                path,
            })?;
        }
        Ok(Reached::Value((blocks, rest)))
    }

    /// The scalar payload field `field` of case `case` of the sum `base`
    /// names. Inside the arm of a dispatch on that same place and case it
    /// is the arm block's parameter, until a write or exclusive loan touches
    /// the subject (`touch_selected`). Anywhere else it is a read whose
    /// carrier ends in the `Case` step (structural_access.md: "One `Case`
    /// step may end the carrier when the preceding carrier steps reach a
    /// sum. The final field is then a relevant scalar payload field of that
    /// exact declared case."), and whether the case is selected there is
    /// the checker's judgment.
    pub(super) fn read_payload(
        &mut self,
        base: &Expression,
        case: usize,
        field: usize,
        expression: &Expression,
    ) -> Evaluation<Value> {
        let at = continuing!(self.located(base));
        let bound = self
            .selected
            .iter()
            .rev()
            .find(|chosen| chosen.place == at.place && chosen.case == Some(case))
            .and_then(|chosen| chosen.parameters.get(field).copied().flatten());
        if let Some(value) = bound {
            return Ok(Reached::Value(Value::Scalar(value)));
        }
        // The one `Case` step a read's carrier may hold is its last.
        if at
            .path
            .iter()
            .any(|step| matches!(step, Step::Payload { .. }))
        {
            return Err(refuse(
                self.id,
                self.current.map_or(Construct::Machine, Construct::Block),
                Unserved::Expression("payload read beneath another case payload"),
            ));
        }
        let step = Step::Payload {
            owner: at.record,
            case,
            field,
        };
        let leaf = self.step(at.place, step)?;
        let mut steps = at.path;
        steps.push(step);
        self.read_projected_scalar(at.root, leaf, &steps, expression)
            .map(Reached::Value)
    }

    /// Split a collection path at its live view descriptor. Scalar reads and
    /// writes use the same descriptor prefix and static path inside the element.
    fn element_view_projection(
        &mut self,
        root: PlaceId,
        steps: &[Step],
    ) -> Checked<Option<(Located, ValueId, usize)>> {
        for (position, step) in steps.iter().enumerate() {
            if let Step::Index {
                owner, selector, ..
            } = *step
                && matches!(
                    self.record_type(owner)?.shape,
                    StorageShape::ElementView { .. }
                        | StorageShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                                | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                        )
                )
            {
                let descriptor = &steps[..position];
                let mut place = self.exact_root(root)?;
                for step in descriptor {
                    place = self.step(place, *step)?;
                }
                return Ok(Some((
                    Located {
                        root,
                        place,
                        path: descriptor.to_vec(),
                        record: owner,
                        fresh: false,
                    },
                    selector,
                    position,
                )));
            }
        }
        Ok(None)
    }

    fn read_projected_scalar(
        &mut self,
        root: PlaceId,
        leaf: ExactPlaceId,
        steps: &[Step],
        expression: &Expression,
    ) -> Checked<Value> {
        self.readable_contents(root, steps, expression.source)?;
        if let Some((view, index, position)) = self.element_view_projection(root, steps)? {
            let scalar = expression
                .result
                .and_then(ValueType::scalar)
                .ok_or_else(|| self.internal("a scalar place has no scalar result"))?;
            return self.read_element_view(
                &view,
                index,
                &steps[position + 1..],
                scalar,
                expression.source,
            );
        }
        self.name_passed_clauses(root, steps)?;
        self.read_primitive_leaf(root, leaf, steps, expression)
    }

    /// Read permission comes from each reference or view crossed on the way to
    /// the contents. Check it before substituting a value known from a store.
    fn readable_contents(
        &self,
        root: PlaceId,
        steps: &[Step],
        source: SourceOrigin,
    ) -> Checked<()> {
        let refuse = || {
            crate::reject(
                self.id,
                source,
                "cannot read stored contents through write-only access",
            )
        };
        if self.root_loan_access(root) == Some(StructuralAccess::WriteOnlyBorrow) {
            return Err(refuse());
        }
        for step in steps {
            let owner = match step {
                Step::Referent { owner } | Step::Index { owner, .. } => *owner,
                _ => continue,
            };
            if matches!(
                self.record_type(owner)?.shape,
                StorageShape::Reference {
                    access: StructuralAccess::WriteOnlyBorrow,
                    ..
                } | StorageShape::ElementView {
                    access: Some(StructuralAccess::WriteOnlyBorrow),
                    ..
                } | StorageShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(StructuralAccess::WriteOnlyBorrow)
                    } | terminal_psi::ByteSequenceCarrier::BoundedView {
                        access: Some(StructuralAccess::WriteOnlyBorrow),
                        ..
                    }
                )
            ) {
                return Err(refuse());
            }
        }
        Ok(())
    }

    fn read_primitive_leaf(
        &mut self,
        root: PlaceId,
        leaf: ExactPlaceId,
        steps: &[Step],
        expression: &Expression,
    ) -> Checked<Value> {
        let Some(ValueType::Scalar(carrier, qualification)) = expression.result else {
            return Err(self.internal("a scalar place has no scalar result"));
        };
        self.name_contents(leaf, ValueType::plain(carrier))?;
        let value = match self.incoming_read(
            root,
            leaf,
            steps,
            (carrier, qualification),
            expression.source,
        )? {
            Some(joined) => joined,
            None => self.primitive_read(root, steps, carrier, expression.source)?,
        };
        Ok(Value::Scalar(value))
    }

    pub(super) fn primitive_read(
        &mut self,
        root: PlaceId,
        steps: &[Step],
        scalar_type: ScalarType,
        source: SourceOrigin,
    ) -> Checked<ValueId> {
        let operation = self.operation_identity(source);
        let path = self.storage_path(steps, ExecutionSite::Operation(operation), source)?;
        let Value::Scalar(value) = self.emit(
            operation,
            Some(scalar_type),
            OperationKind::PrimitiveScalarRead { source: root, path },
        )?
        else {
            return Err(self.internal("a primitive read has no scalar result"));
        };
        Ok(value)
    }

    pub(super) fn read_referent(&mut self, expression: &Expression) -> Evaluation<Value> {
        let (root, steps, exact, _) = continuing!(self.capture_place(expression));
        self.read_projected_scalar(root, exact, &steps, expression)
            .map(Reached::Value)
    }

    pub(super) fn read_field(
        &mut self,
        base: &Expression,
        field: usize,
        expression: &Expression,
    ) -> Evaluation<Value> {
        let at = continuing!(self.located(base));
        let step = Step::Field {
            owner: at.record,
            field,
        };
        let leaf = self.step(at.place, step)?;
        let mut steps = at.path;
        steps.push(step);
        if let Some(projection) = self.records.field_openings.get(expression.source).cloned() {
            self.readable_contents(at.root, &steps, expression.source)?;
            if self.element_view_projection(at.root, &steps)?.is_some() {
                return Err(self.internal(
                    "a projected package in a dynamic element view has no checked value path",
                ));
            }
            let Some(ValueType::Scalar(carrier, _)) = expression.result else {
                return Err(
                    self.internal("a materialized package field is missing its scalar type")
                );
            };
            // The place keeps its declared schema even when later reads of
            // that same storage produce a different scoped callable type.
            let stored = self
                .record_type(at.record)?
                .fields()
                .get(field)
                .ok_or_else(|| self.internal("a projected field has no structural identity"))?;
            let field_id = stored.id;
            let stored_type = stored.value_type;
            self.name_passed_clauses(at.root, &steps)?;
            self.name_contents(leaf, stored_type)?;
            let operation = self.operation_identity(expression.source);
            let path = self.storage_path(
                &steps,
                ExecutionSite::Operation(operation),
                expression.source,
            )?;
            let Some((StructuralPathSegment::Field(_), subject_path)) = path.split_last() else {
                return Err(self.internal("a package field read has no final field projection"));
            };
            let subject = StructuralArgument {
                place: at.root,
                path: subject_path.to_vec(),
                access: StructuralAccess::SharedBorrow,
            };
            let result = self.emit(
                operation,
                Some(carrier),
                OperationKind::PrimitiveScalarRead {
                    source: at.root,
                    path,
                },
            )?;
            let descriptor = match (carrier, &result) {
                (ScalarType::Callable(_), Value::Scalar(value)) => Some(*value),
                _ => None,
            };
            self.package_projection_site(
                projection, subject, at.record, field_id, operation, descriptor,
            )?;
            return Ok(Reached::Value(result));
        }
        self.read_projected_scalar(at.root, leaf, &steps, expression)
            .map(Reached::Value)
    }

    pub(super) fn read_index(
        &mut self,
        base: &Expression,
        index: &Expression,
        expression: &Expression,
    ) -> Evaluation<Value> {
        let at = continuing!(self.located(base));
        let (element, _, _) = self.array_element(at.record)?;
        let step = continuing!(self.index_step(at.record, element, index));
        let leaf = self.step(at.place, step)?;
        let mut steps = at.path;
        steps.push(step);
        self.read_projected_scalar(at.root, leaf, &steps, expression)
            .map(Reached::Value)
    }

    fn read_element_view(
        &mut self,
        at: &Located,
        index: ValueId,
        steps: &[Step],
        scalar_type: ScalarType,
        source: SourceOrigin,
    ) -> Checked<Value> {
        if steps.iter().any(|step| {
            !matches!(
                step,
                Step::Field { .. } | Step::Index { fixed: Some(_), .. }
            )
        }) {
            return Err(refuse(
                self.id,
                Construct::Machine,
                Unserved::Expression("slice element read without a static scalar projection"),
            ));
        }
        let (_, _, length) = self.collection_length_at(at, source)?;
        let operation = self.operation_identity(source);
        let site = ExecutionSite::Operation(operation);
        let descriptor = self.storage_path(&at.path, site, source)?;
        let path = self.storage_path(steps, site, source)?;
        let obligation = self.obligation(
            ObligationKind::OperationSafety {
                site: ExecutionSite::Operation(operation),
            },
            self.here()?,
            source,
        );
        self.emit(
            operation,
            Some(scalar_type),
            OperationKind::ElementViewRead {
                source: StructuralArgument {
                    place: at.root,
                    path: descriptor,
                    access: StructuralAccess::SharedBorrow,
                },
                index,
                length,
                obligation,
                path,
            },
        )
    }

    /// A projected operation owes a bound for each runtime-sized view it crosses.
    /// Measure the outer descriptors first so each nested measurement has the
    /// bounds it needs for its own path. Fixed arrays carry their extent in the type.
    fn measure_indexed_views(
        &mut self,
        root: PlaceId,
        steps: &[Step],
        source: SourceOrigin,
    ) -> Checked<()> {
        for (offset, step) in steps.iter().enumerate() {
            if let Step::Index {
                owner, fixed: None, ..
            } = *step
                && self
                    .record_type(owner)?
                    .shape
                    .descriptor_length_operation()
                    .is_some()
            {
                let prefix = &steps[..offset];
                let mut place = self.exact_root(root)?;
                for &step in prefix {
                    place = self.step(place, step)?;
                }
                let descriptor = Located {
                    root,
                    place,
                    path: prefix.to_vec(),
                    record: owner,
                    fresh: false,
                };
                self.collection_length_at(&descriptor, source)?;
            }
        }
        Ok(())
    }

    /// Observe the selected collection without taking custody of its contents.
    /// Stored byte views retain their field operation. An inline array takes
    /// its count from the declaration reached by this exact projection.
    fn collection_length_at(
        &mut self,
        at: &Located,
        source: SourceOrigin,
    ) -> Checked<(
        StructuralArgument,
        Option<semantic_vocabulary::StructuralFieldId>,
        ValueId,
    )> {
        let read = self
            .record_type(at.record)?
            .shape
            .length_operation()
            .ok_or_else(|| self.internal("a length observation requires a readable collection"))?;
        self.name_contents(at.place, ValueType::record(at.record))?;
        let operation = self.operation_identity(source);
        let mut path = self.storage_path(&at.path, ExecutionSite::Operation(operation), source)?;
        let field = match at.path.last() {
            Some(step @ (Step::Field { .. } | Step::Payload { .. }))
                if self.is_stored_view(at.record)? =>
            {
                Some(self.declared(*step)?.id)
            }
            _ => None,
        };
        let kind = match field {
            Some(field) => {
                path.pop();
                OperationKind::StructuralByteSequenceFieldLength {
                    source: at.root,
                    path: path.clone(),
                    field,
                }
            }
            None => read(StructuralArgument {
                place: at.root,
                path: path.clone(),
                access: StructuralAccess::SharedBorrow,
            }),
        };
        let count = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is valid"),
        );
        let Value::Scalar(length) = self.emit(operation, Some(count), kind)? else {
            return Err(self.internal("a length observation produced no scalar"));
        };
        let source = StructuralArgument {
            place: at.root,
            path,
            access: StructuralAccess::SharedBorrow,
        };
        Ok((source, field, length))
    }

    fn measured_byte_view(
        &mut self,
        at: &Located,
        source: SourceOrigin,
    ) -> Checked<terminal_psi::control_flow::ByteSequenceOperand> {
        use terminal_psi::control_flow::ByteSequenceOperand;
        if !matches!(
            self.record_type(at.record)?.shape,
            StorageShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: None
                    | Some(StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow),
            })
        ) {
            return Err(self.internal("a byte observation has no byte descriptor"));
        }
        let (source, field, length) = self.collection_length_at(at, source)?;
        Ok(match field {
            Some(field) => ByteSequenceOperand::Field {
                source,
                field,
                length,
            },
            None => ByteSequenceOperand::Whole { source, length },
        })
    }

    /// A primitive observes the ordinary argument loan once. Its descriptor
    /// capture and access remain the same as at a call; measuring the exact
    /// view neither grants another loan nor substitutes its whole backing.
    pub(super) fn byte_sequence_predicate(
        &mut self,
        base: &Expression,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let ExpressionKind::Borrow { access, place, .. } = &base.kind else {
            return Err(self.internal("a byte observation has no formed argument loan"));
        };
        if *access != language_core::ReferenceAccess::Shared {
            return Err(self.internal("a byte observation changed its shared argument access"));
        }
        let Some(ValueType::Record(record, _, _)) = place.result else {
            return Err(self.internal("a byte observation has no structural argument"));
        };
        let lent = continuing!(self.lend(place, *access, false));
        // This primitive only reads the captured view. Any reference or
        // view formation in its argument already owns its real loan row;
        // a byte read is neither another call nor a loan-forming operation.
        let at = Located {
            root: lent.argument.0,
            place: lent.place,
            path: lent.argument.1,
            record,
            fresh: false,
        };
        let operand = self.measured_byte_view(&at, source)?;
        let operation = self.operation_identity(source);
        let result = self.emit(
            operation,
            Some(ScalarType::Boolean),
            OperationKind::ByteSequencePredicate { operand, predicate },
        )?;
        if let Some(home) = lent.temporary {
            self.retire_homes(&[home], source)?;
        }
        Ok(Reached::Value(result))
    }

    pub(super) fn storage_location(
        &mut self,
        query: terminal_psi::StorageLocationQuery,
        place: &Expression,
        first_element: Option<StructuralTypeId>,
        result: ScalarType,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let (root, steps) = if let Some(element) = first_element {
            let at = continuing!(self.located(place));
            let zero = Expression {
                call_context: None,
                source,
                result: Some(ValueType::plain(result)),
                kind: ExpressionKind::Integer(IntegerValue::Unsigned(0)),
            };
            let first = continuing!(self.index_step(at.record, element, &zero));
            let mut path = at.path;
            path.push(first);
            (at.root, path)
        } else {
            let (root, steps, _, _) = continuing!(self.capture_place(place));
            (root, steps)
        };
        // The bound belongs to the finished path, after evaluating its selectors.
        self.measure_indexed_views(root, &steps, source)?;
        let operation = self.operation_identity(source);
        let path = self.storage_path(&steps, ExecutionSite::Operation(operation), source)?;
        let argument = StructuralArgument {
            place: root,
            path,
            access: StructuralAccess::SharedBorrow,
        };
        self.emit(
            operation,
            Some(result),
            match query {
                terminal_psi::StorageLocationQuery::Address => {
                    OperationKind::StorageAddress { source: argument }
                }
                terminal_psi::StorageLocationQuery::Alignment => {
                    OperationKind::StorageAlignment { source: argument }
                }
            },
        )
        .map(Reached::Value)
    }

    pub(super) fn measure_collection(
        &mut self,
        base: &Expression,
        measure: crate::source_state::expression::CollectionMeasure,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        if measure != crate::source_state::expression::CollectionMeasure::Length {
            return Err(self.internal("a collection measure has no canonical operation"));
        }
        let at = continuing!(self.located(base));
        self.measure_indexed_views(at.root, &at.path, source)?;
        let (_, _, length) = self.collection_length_at(&at, source)?;
        if at.fresh {
            self.retire_homes(&[at.root], source)?;
        }
        Ok(Reached::Value(Value::Scalar(length)))
    }

    /// Storage equality uses the reader's selected intrinsic meaning.
    pub(super) fn structural_equal(
        &mut self,
        left: &Expression,
        right: &Expression,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let Some(ValueType::Record(record, _, _)) = left.result else {
            return Err(self.internal("storage equality has no structural operand"));
        };
        let data = self.record_type(record)?;
        if data.cases().is_empty() {
            return self.byte_equal(left, right, source);
        }
        // A payload-free case constructor evaluates nothing. Retain the
        // ordinary single-membership lowering for this constant operand.
        if let ExpressionKind::Case { case, fields, .. } = &right.kind
            && fields.is_empty()
            && data.is_copyable()
            && data.cleanup.is_none()
        {
            return self.case_membership(left, *case, source);
        }
        self.enum_equal(left, right, source)
    }

    /// Save the left value before evaluating the right. Each saved Boolean
    /// observes one retained case identity, rather than a representation tag.
    /// The right dispatch returns the saved Boolean of its selected case:
    /// both operands are evaluated once, with linear work in the case roster
    /// and no pairwise expansion (data_and_literals.md, "Value equality").
    fn enum_equal(
        &mut self,
        left: &Expression,
        right: &Expression,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let left = continuing!(self.located(left));
        let cases = self.record_type(left.record)?.cases();
        let mut observed = Vec::with_capacity(cases.len());
        for case in cases {
            let Value::Scalar(value) = self.case_membership_at(&left, case.id, source)? else {
                return Err(self.internal("a case membership has no Boolean value"));
            };
            observed.push(value);
        }
        let right = continuing!(self.located(right));
        let temporaries = [
            left.fresh.then_some(left.root),
            right.fresh.then_some(right.root),
        ]
        .into_iter()
        .flatten()
        .collect::<Vec<_>>();
        let roster = (0..cases.len()).collect::<Vec<_>>();
        let (blocks, _) = continuing!(self.select_at(right, &roster, None, source, None));
        let join = self.block(source);
        let result = self.value(
            ScalarType::Boolean,
            ValueOrigin::BlockParameter {
                block: join,
                position: 0,
            },
        );
        self.parameter(join, result, ScalarType::Boolean)?;
        for ((block, _), value) in blocks.into_iter().zip(observed) {
            self.enter(block);
            if !temporaries.is_empty() {
                self.retire_homes(&temporaries, source)?;
            }
            self.jump_with_structural(join, vec![value], Vec::new(), source)?;
        }
        self.enter(join);
        Ok(Reached::Value(Value::Scalar(result)))
    }

    /// `left == right` on two borrowed byte views. Each operand is located
    /// in source order, then each is measured, then the two are compared:
    /// the comparison names each measurement as the length of its operand
    /// (byte_views.md, "The operand retains its own dominating length
    /// observation, readable access, and establishment").
    fn byte_equal(
        &mut self,
        left: &Expression,
        right: &Expression,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let left = continuing!(self.located(left));
        let right = continuing!(self.located(right));
        let mut operands = Vec::with_capacity(2);
        for at in [left, right] {
            operands.push(self.measured_byte_view(&at, source)?);
        }
        let right = operands.pop().expect("two operands");
        let left = operands.pop().expect("two operands");
        let operation = self.operation_identity(source);
        self.emit(
            operation,
            Some(ScalarType::Boolean),
            OperationKind::ByteSequenceEqual { left, right },
        )
        .map(Reached::Value)
    }

    /// `view[index]` on a borrowed byte view. The view is measured and then
    /// read, in that order and with nothing between: the read names the
    /// measurement as its length and owes `index < length` against it
    /// (byte_views.md, `ByteSequenceRead`: "dominating length observation of
    /// the identical view; checked `index < length`"). The base is located
    /// before the index is evaluated, as source order has it.
    pub(super) fn read_byte_element(
        &mut self,
        base: &Expression,
        index: &Expression,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        use terminal_psi::control_flow::ByteSequenceOperand;
        let at = continuing!(self.located(base));
        let selector = continuing!(self.scalar(index));
        let measured = self.measured_byte_view(&at, source)?;
        let length = measured.length();
        let operation = self.operation_identity(source);
        let before = self.here()?;
        let obligation = self.obligation(
            ObligationKind::OperationSafety {
                site: ExecutionSite::Operation(operation),
            },
            before,
            source,
        );
        let read = match measured {
            ByteSequenceOperand::Field {
                source: view,
                field,
                ..
            } => {
                // Runtime selectors keep their SSA values, but this read owns
                // its own path obligations independently of the measurement.
                let mut path =
                    self.storage_path(&at.path, ExecutionSite::Operation(operation), source)?;
                path.pop();
                OperationKind::StructuralByteSequenceFieldRead {
                    source: view.place,
                    path,
                    field,
                    index: selector,
                    length,
                    obligation,
                }
            }
            ByteSequenceOperand::Whole { source: view, .. } => {
                if !view.path.is_empty() {
                    return Err(refuse(
                        self.id,
                        Construct::Machine,
                        Unserved::Expression(
                            "byte of a view outside a whole home or declared field",
                        ),
                    ));
                }
                OperationKind::ByteSequenceRead {
                    source: view.place,
                    index: selector,
                    length,
                    obligation,
                }
            }
        };
        let byte = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .expect("u8 is valid"),
        );
        self.emit(operation, Some(byte), read).map(Reached::Value)
    }

    /// `let x: T;`. The operations are the ones the current pipeline emits,
    /// so the module runs: a data home is `EstablishZeroedStructural` and a
    /// scalar home is `EstablishPrimitiveLocal` of a zero constant
    /// (structural_access.md: "`EstablishPrimitiveLocal` consumes an exactly
    /// typed SSA initializer and establishes the referent").
    ///
    /// A data local is logged as holding the zero value: one row for the
    /// root's new contents, then on each scalar leaf of the zero value a
    /// constant zero of the leaf's type. The zero value of a sum is its
    /// first declared case with a zeroed payload (data_and_literals.md:
    /// "The ordinary zero representation of a sum selects the first declared
    /// case and a recursively zeroed payload."), so only that case's payload
    /// leaves get a row. The current pipeline emits no constant for a data
    /// home; the constants here are what gives each leaf's content a value
    /// identity the module contains, as its own scalar home's constant does.
    /// The establishment owes every `requires` clause of the type and of
    /// each data-typed place of the zero value; whether they hold decides
    /// whether the storage is an established value (`terminal-psi-to-terminal-psi`).
    ///
    /// A scalar local is zero-constructed the same way
    /// (`local-without-initializer`): its home is logged as holding the
    /// zero constant it is established with. dependent_values.md: "If zero
    /// satisfies the default domain, the value is zero-constructible.
    /// Otherwise the type is gated: construction or checked qualification
    /// must establish the domain before observation." Every scalar type
    /// this route reads admits zero, including both IEEE float formats. A constrained
    /// scalar type is refused by the reader, so a scalar home owes no
    /// domain clause and is never gated.
    /// The zero value of `record` in a new root: the storage of `let x: T;`.
    /// The existing operation establishes the whole zero value. The checker
    /// derives queried scalar contents from this root; domain obligations
    /// still inspect the actual zero through the ordinary storage judgment.
    fn establish_zeroed(
        &mut self,
        value_type: ValueType,
        source: SourceOrigin,
    ) -> Checked<(PlaceId, ExactPlaceId)> {
        let ValueType::Record(record, _, _) = value_type else {
            return Err(self.internal("zero construction has no complete structural carrier"));
        };
        self.admit_zeroed(record)?;
        let operation = self.operation_identity(source);

        let (root, exact) = self.produce(
            operation,
            value_type,
            OperationKind::EstablishZeroedStructural {},
        )?;
        let at = ProgramPoint::AfterOperation(operation);
        self.write(exact, at, Content::Overwritten)?;
        Ok((root, exact))
    }

    pub(super) fn declare_local(
        &mut self,
        slot: usize,
        identity: Option<&str>,
        source: SourceOrigin,
    ) -> Checked<()> {
        let bound = match self.slot_type(slot)? {
            ValueType::Rigid(_) => {
                return Err(self.internal("a local of a rigid type is declared"));
            }
            value_type @ ValueType::Record(..) => {
                Bound::Record(self.establish_zeroed(value_type, source)?.0)
            }
            ValueType::Scalar(scalar_type, _) => {
                let home = self
                    .records
                    .primitive(self.slot_type(slot)?, identity, self.id)?;
                let value = self.zero(scalar_type, source)?;
                // A builtin scalar admits the zero it is established with.
                Bound::Home(self.establish_home(value, home, source)?)
            }
        };
        *self.slot_mut(slot)? = Some(bound);
        Ok(())
    }

    /// A fresh read of a scalar local's home. structural_access.md:
    /// "`PrimitiveScalarRead` produces a fresh scalar observation of an
    /// established local ... A read is not equality with the initializer or
    /// a previous read: intervening stores and calls can change storage."
    pub(super) fn read_home(&mut self, home: PlaceId, expression: &Expression) -> Checked<Value> {
        // A borrowed scalar formal's place holds the caller's value at entry.
        self.readable_contents(home, &[], expression.source)?;
        let place = self.exact_root(home)?;
        self.read_primitive_leaf(home, place, &[], expression)
    }

    /// `slot.path = value;`: the value, then one store into exactly the
    /// place the path selects, and one row saying what that place now holds.
    /// Sibling places get no row, so they keep their contents; no earlier
    /// row is edited, so what was known about the old value stays known.
    ///
    /// A scalar field is `StructuralScalarFieldStore`, whose path is the
    /// carrier and whose field is the leaf (structural_access.md: "An empty
    /// carrier path denotes a common field directly on the root"); a plain
    /// field has no declared range, so it carries no obligation ("unbounded
    /// fields must not carry one"). A record field is the ordinary
    /// structural replacement, `StoreStructuralField`, of a root that holds
    /// the already constructed value ("A whole record assignment constructs
    /// its operands before replacing the destination through the ordinary
    /// structural replacement operation ... Root, field, and indexed
    /// destinations do not change construction semantics or decompose the
    /// assignment into member stores"). A stored byte view is a byte field,
    /// replaced by `StructuralByteViewFieldStore` from the root that holds
    /// the source descriptor ("No length, capacity or bytes are retained:
    /// the slot takes the source's backing and extent"). A homed scalar
    /// local is `WriteOnlyPrimitiveStore` with an empty path.
    pub(super) fn store(
        &mut self,
        destination: &Expression,
        value: &Expression,
        source: SourceOrigin,
    ) -> Evaluation<()> {
        if let ExpressionKind::ByteElement { base, index, .. } = &destination.kind {
            return self.store_byte_element(base, index, value, source);
        }
        // Capturing visits the destination before the right-hand side and
        // retains each selector's exact SSA value in the existing Step roster.
        let projected = self.records.field_openings.get(destination.source).cloned();
        let opened_type = projected.as_ref().and(destination.result);
        let (root, steps, place, expected) =
            continuing!(self.capture_place_as(destination, opened_type));
        let (root, steps, place) =
            self.capture_view_element(root, steps, place, StructuralAccess::MutableBorrow, source)?;
        self.name_passed_clauses(root, &steps)?;
        if value.result.map(ValueType::erased) != Some(expected.erased()) {
            return Err(self.internal("a replacement has another type than its destination"));
        }
        match expected {
            ValueType::Rigid(_) => Err(self.internal("a store into rigid storage")),
            ValueType::Scalar(..) => {
                let stored = continuing!(self.scalar(value));
                let operation = self.operation_identity(source);

                let kind =
                    if let Some((step @ Step::Field { owner, .. }, parent)) = steps.split_last() {
                        let field = self.declared(*step)?.id;
                        let storage =
                            self.storage_path(parent, ExecutionSite::Operation(operation), source)?;
                        if let Some(projection) = projected {
                            let subject = StructuralArgument {
                                place: root,
                                path: storage.clone(),
                                access: StructuralAccess::SharedBorrow,
                            };
                            self.package_store_site(projection, subject, *owner, field, operation)?;
                        }
                        OperationKind::StructuralScalarFieldStore {
                            destination: root,
                            path: storage,
                            field,
                            value: stored,
                            range_obligation: None,
                        }
                    } else {
                        let storage =
                            self.storage_path(&steps, ExecutionSite::Operation(operation), source)?;
                        OperationKind::WriteOnlyPrimitiveStore {
                            destination: root,
                            path: storage,
                            value: stored,
                            range_obligation: None,
                        }
                    };
                self.emit(operation, None, kind)?;
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Value(stored),
                )
                .map(Reached::Value)
            }
            ValueType::Record(stored, _, _) => {
                let constructed = continuing!(self.record(value));
                let operation = self.operation_identity(source);

                let mut storage =
                    self.storage_path(&steps, ExecutionSite::Operation(operation), source)?;
                let view_field = match steps.last() {
                    Some(step @ (Step::Field { .. } | Step::Payload { .. }))
                        if self.is_stored_view(stored)? =>
                    {
                        Some(self.declared(*step)?.id)
                    }
                    _ => None,
                };
                if let Some(projection) = projected {
                    let (
                        Some(Step::Field { owner, field }),
                        Some((StructuralPathSegment::Field(_), parent)),
                    ) = (steps.last(), storage.split_last())
                    else {
                        return Err(
                            self.internal("a dependent field store has no destination field")
                        );
                    };
                    let field = self
                        .record_type(*owner)?
                        .fields()
                        .get(*field)
                        .ok_or_else(|| self.internal("a dependent field store has no declaration"))?
                        .id;
                    let subject = StructuralArgument {
                        place: root,
                        path: parent.to_vec(),
                        access: StructuralAccess::SharedBorrow,
                    };
                    self.package_store_site(projection, subject, *owner, field, operation)?;
                }
                let kind = match view_field {
                    Some(field) => {
                        // The carrier is the path without the field itself.
                        storage.pop();
                        OperationKind::StructuralByteViewFieldStore {
                            destination: root,
                            path: storage,
                            field: Some(field),
                            source: constructed,
                            predicate_obligation: None,
                        }
                    }
                    None => OperationKind::StoreStructuralField {
                        disposition: StructuralStoreDisposition::ReplaceDiscardable,
                        destination: root,
                        path: storage,
                        field: None,
                        value: StructuralArgument::whole(constructed, StructuralAccess::Owned),
                    },
                };
                self.emit(operation, None, kind)?;
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )
                .map(Reached::Value)
            }
        }
    }

    /// Capture an indexed backing element before later operands execute. Its
    /// borrowed block parameter retains the requested access, not a copy of the
    /// descriptor slot. Bounds belong to that edge, so a later descriptor or
    /// selector replacement cannot redirect the captured store or loan.
    fn capture_view_element(
        &mut self,
        root: PlaceId,
        steps: Vec<Step>,
        exact: ExactPlaceId,
        access: StructuralAccess,
        source: SourceOrigin,
    ) -> Checked<(PlaceId, Vec<Step>, ExactPlaceId)> {
        let Some((view, _, position)) = self.element_view_projection(root, &steps)? else {
            return Ok((root, steps, exact));
        };
        let Step::Index {
            element: record, ..
        } = steps[position]
        else {
            return Err(self.internal("a captured element has no retained storage type"));
        };
        let qualification = match self.record_type(view.record)?.shape {
            StorageShape::ByteSequence(_) => Qualification::NONE,
            _ => self.array_element(view.record)?.1,
        };
        let block = self.block(source);
        let site = ExecutionSite::Block(self.current()?);
        // The length observation and the selected edge use the identical
        // descriptor prefix and evaluated selector, with no intervening effect.
        self.collection_length_at(&view, source)?;
        let path = self.storage_path(&steps[..=position], site, source)?;
        let memberships = self.memberships(record, qualification)?;
        let (captured, mut exact) = self.forward_borrow(
            block,
            StructuralArgument {
                place: root,
                path,
                access,
            },
            record,
            memberships,
            source,
        )?;
        let suffix = steps[position + 1..].to_vec();
        for step in &suffix {
            exact = self.step(exact, *step)?;
        }
        Ok((captured, suffix, exact))
    }

    /// The jump reborrows the same storage with the permission of the actual
    /// operand. The destination cannot claim ownership of a borrowed root.
    fn forward_borrow(
        &mut self,
        block: BlockId,
        argument: StructuralArgument,
        record: StructuralTypeId,
        (qualifications, projected_qualifications): Memberships,
        source: SourceOrigin,
    ) -> Checked<(PlaceId, ExactPlaceId)> {
        let access = argument.access;
        let (captured, exact) = self.root(
            StructuralPlaceKind::BlockParameter { block, position: 0 },
            record,
        )?;
        let missing = self.internal("a destination block is absent");
        self.blocks
            .get_mut(block)
            .ok_or(missing)?
            .structural_parameters
            .push(terminal_psi::StructuralParameterDeclaration {
                place: captured,
                position: 0,
                structural_type: record,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                qualifications,
                projected_qualifications,
                additional_input_qualifications: Vec::new(),
            });
        self.jump_with_structural(block, Vec::new(), vec![argument], source)?;
        self.enter(block);
        self.borrowed_roots.push((captured, access));
        Ok((captured, exact))
    }

    /// Capture the destination before evaluating its index and replacement.
    /// The view lends backing storage; writing a byte never replaces its descriptor.
    fn store_byte_element(
        &mut self,
        base: &Expression,
        index: &Expression,
        value: &Expression,
        source: SourceOrigin,
    ) -> Evaluation<()> {
        let (root, path, exact, actual) = continuing!(self.capture_place(base));
        let ValueType::Record(record, _, _) = actual else {
            return Err(self.internal("a byte store has no descriptor type"));
        };
        if !path.is_empty() {
            return Err(refuse(
                self.id,
                Construct::Machine,
                Unserved::Statement("byte store through a descriptor stored in a field"),
            ));
        }
        let writable = match self.record_type(record)?.shape {
            StorageShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            }) => true,
            StorageShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: None,
            }) => self
                .root_loan_access(root)
                .is_some_and(|access| StructuralAccess::WriteOnlyBorrow.admits(access)),
            _ => false,
        };
        if !writable {
            return Err(self.internal("a byte store lost mutable descriptor access"));
        }
        self.name_contents(exact, actual)?;
        let selector = continuing!(self.scalar(index));
        let replacement = continuing!(self.scalar(value));
        let count = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is valid"),
        );
        let measurement = self.operation_identity(source);
        let Value::Scalar(length) = self.emit(
            measurement,
            Some(count),
            OperationKind::ByteSequenceLength {
                source: StructuralArgument::whole(root, StructuralAccess::SharedBorrow),
            },
        )?
        else {
            return Err(self.internal("a byte extent produced no scalar"));
        };
        let operation = self.operation_identity(source);
        let before = self.here()?;
        let obligation = self.obligation(
            ObligationKind::OperationSafety {
                site: ExecutionSite::Operation(operation),
            },
            before,
            source,
        );
        self.emit(
            operation,
            None,
            OperationKind::ByteSequenceWrite {
                destination: root,
                index: selector,
                value: replacement,
                length,
                obligation,
            },
        )?;
        // The payload changed; the descriptor and its extent did not. There
        // is no structural descriptor-store row to publish for this operation.
        Ok(Reached::Value(()))
    }

    /// A constant zero of a scalar type.
    pub(super) fn zero(
        &mut self,
        scalar_type: ScalarType,
        source: SourceOrigin,
    ) -> Checked<ValueId> {
        let kind = match scalar_type {
            ScalarType::Boolean => OperationKind::BooleanConstant { value: false },
            ScalarType::Integer(integer) => OperationKind::IntegerConstant {
                value: IntegerValue::for_sign(integer.sign(), 0)
                    .map_err(|_| self.internal("zero is not an integer value"))?,
            },
            ScalarType::IeeeFloat(format) => OperationKind::IeeeFloatConstant {
                // Both IEEE formats represent positive zero with all bits clear.
                // Keep the leaf's permanent format, just as literal lowering does.
                value: match format {
                    semantic_vocabulary::IeeeFloatFormat::Binary32 => {
                        semantic_vocabulary::IeeeFloatValue::Binary32(0)
                    }
                    semantic_vocabulary::IeeeFloatFormat::Binary64 => {
                        semantic_vocabulary::IeeeFloatValue::Binary64(0)
                    }
                },
            },
            ScalarType::Callable(_) => {
                return Err(refuse(
                    self.id,
                    Construct::Machine,
                    Unserved::Expression("zero-initialized callable"),
                ));
            }
        };
        let operation = self.operation_identity(source);
        match self.emit(operation, Some(scalar_type), kind)? {
            Value::Scalar(value) => Ok(value),
            Value::Record(_) | Value::Unit => Err(self.internal("a constant produced no value")),
        }
    }

    /// Preserve zero-construction eligibility without emitting a value and
    /// write for every array element. The existing whole-root operation owns
    /// runtime zeroing; declared predicates still owe their ordinary questions.
    fn admit_zeroed(&self, record: StructuralTypeId) -> Checked<()> {
        self.record_type(record)?;
        match self
            .records
            .zero_eligibility
            .get(record)
            .expect("declared carrier has an eligibility decision")
        {
            Ok(()) => Ok(()),
            Err(ZeroEligibilityError::Invalid(detail)) => Err(self.internal(detail)),
            Err(ZeroEligibilityError::Callable) => Err(refuse(
                self.id,
                Construct::Machine,
                Unserved::Expression("zero-initialized callable"),
            )),
        }
    }

    /// Retains a normal continuation after record argument staging. Copy
    /// temporaries still need explicit retirement; the ownership plan replaces
    /// affine actions, omitting a second retirement when whole transport has
    /// already consumed the source home. ownership.md:
    /// "A dying temporary's normal continuation owns its remaining cleanup.
    /// ... a continuing body uses an explicit continuation edge." and "The
    /// checked dying-owner partition publishes `RetireHome` after its
    /// complete ordered region actions, including an empty complement".
    pub(super) fn retire_homes(&mut self, homes: &[PlaceId], source: SourceOrigin) -> Checked<()> {
        let continuation = self.block(SourceOrigin::Unpositioned(Unpositioned::ArgumentRetirement));
        let edge = self.edge(Destination::Block(continuation), source)?;
        self.terminate(Terminator::Jump {
            edge,
            target: continuation,
            arguments: Vec::new(),
            erased_arguments: Vec::new(),
            erased_proof_arguments: Vec::new(),
            structural_arguments: Vec::new(),
            cleanup_actions: homes
                .iter()
                .copied()
                .map(TerminalAffineCleanupAction::RetireHome)
                .collect(),
        })?;
        self.enter(continuation);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::body::{ArmGuard, CallTarget};
    use crate::{Borrowed, CrashCeiling, Policy, Signature, Termination};
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

    #[test]
    fn zero_eligibility_checks_only_the_constructed_storage_shape() {
        let mut types = IdTable::default();
        let mut add = |name: &str, shape| {
            types.push(RecordType {
                authored_layout: false,
                erased: Vec::new(),
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: name.into(),
                shape,
                requires: Vec::new(),
            })
        };
        let empty = add("Empty", StorageShape::Record(Vec::new()));
        let reference = add(
            "Ref",
            StorageShape::Reference {
                referent: empty,
                access: StructuralAccess::SharedBorrow,
            },
        );
        let absent = add(
            "Absent",
            StorageShape::FixedArray {
                element: reference,
                qualification: Qualification::NONE,
                length: terminal_psi::ArrayExtent::Literal(0),
            },
        );
        let present = add(
            "Present",
            StorageShape::FixedArray {
                element: reference,
                qualification: Qualification::NONE,
                length: terminal_psi::ArrayExtent::Literal(1),
            },
        );
        let sum = add(
            "Sum",
            StorageShape::Sum(vec![
                crate::CaseType {
                    id: StructuralCaseId::new(1).unwrap(),
                    identity: "First".into(),
                    fields: Vec::new(),
                },
                crate::CaseType {
                    id: StructuralCaseId::new(2).unwrap(),
                    identity: "Other".into(),
                    fields: vec![crate::RecordField {
                        id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                        identity: "ref".into(),
                        value_type: ValueType::record(reference),
                        byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
                    }],
                },
            ]),
        );
        let decisions = zero_eligibility(&types);
        for carrier in [empty, absent, sum] {
            assert!(decisions.get(carrier).unwrap().is_ok());
        }
        for carrier in [reference, present] {
            assert!(decisions.get(carrier).unwrap().is_err());
        }
    }

    #[test]
    fn declared_multiplicity_keeps_intrinsic_and_active_component_claims_independent() {
        fn record(
            identity: &str,
            multiplicity: terminal_psi::StructuralMultiplicity,
            shape: crate::StorageShape,
        ) -> RecordType {
            RecordType {
                multiplicity,
                cleanup: None,
                identity: identity.into(),
                shape,
                requires: Vec::new(),
                authored_layout: false,
                erased: Vec::new(),
            }
        }
        let field = |raw, identity: &str, child| RecordField {
            id: semantic_vocabulary::StructuralFieldId::new(raw).unwrap(),
            identity: identity.into(),
            value_type: ValueType::record(child),
            byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
        };
        let mut types = IdTable::default();
        let marker = types.push(record(
            "Marker",
            StructuralMultiplicity::Linear,
            StorageShape::Record(Vec::new()),
        ));
        let token = types.push(record(
            "OpaqueToken",
            StructuralMultiplicity::Linear,
            StorageShape::Opaque,
        ));
        let wrapper = types.push(record(
            "LinearWrapper",
            StructuralMultiplicity::Linear,
            StorageShape::Record(vec![field(1, "storage", token)]),
        ));
        let parts = types.push(record(
            "LinearParts",
            StructuralMultiplicity::Linear,
            StorageShape::Record(vec![
                field(2, "first", wrapper),
                field(3, "second", wrapper),
            ]),
        ));
        let pair = types.push(record(
            "AffinePair",
            StructuralMultiplicity::Affine,
            StorageShape::Record(vec![field(4, "left", token), field(5, "right", token)]),
        ));
        let empty = StructuralCaseId::new(1).unwrap();
        let live = StructuralCaseId::new(2).unwrap();
        let conditional = types.push(record(
            "Conditional",
            StructuralMultiplicity::Affine,
            StorageShape::Sum(vec![
                crate::body::CaseType {
                    id: empty,
                    identity: "Empty".into(),
                    fields: Vec::new(),
                },
                crate::body::CaseType {
                    id: live,
                    identity: "Live".into(),
                    fields: vec![field(6, "token", token)],
                },
            ]),
        ));
        let reference = types.push(record(
            "SharedTokenReference",
            StructuralMultiplicity::Unrestricted,
            StorageShape::Reference {
                referent: token,
                access: StructuralAccess::SharedBorrow,
            },
        ));
        let declared = declare(
            MachineId::new(1).unwrap(),
            &types,
            &IdTable::default(),
            std::iter::empty::<&Signature>(),
            &[],
            None,
            TerminalIdentityTableBuilder::default(),
        )
        .unwrap();
        let lookup = |id: StructuralTypeId| declared.structural_types.get((id.get() - 1) as usize);
        for id in [marker, token] {
            let row = lookup(id).unwrap();
            assert_eq!(row.multiplicity, StructuralMultiplicity::Linear);
            assert!(row.owns_linear_claim);
            assert!(!row.no_code_affine_cleanup);
        }
        for id in [wrapper, parts] {
            let row = lookup(id).unwrap();
            assert_eq!(row.multiplicity, StructuralMultiplicity::Linear);
            assert!(!row.owns_linear_claim);
            assert!(!row.no_code_affine_cleanup);
        }
        for id in [pair, conditional] {
            let row = lookup(id).unwrap();
            assert_eq!(row.multiplicity, StructuralMultiplicity::Affine);
            assert!(!row.owns_linear_claim);
            assert!(!row.no_code_affine_cleanup);
        }
        assert!(lookup(reference).unwrap().is_copyable());
        assert!(!lookup(reference).unwrap().owns_linear_claim);
        assert!(lookup(reference).unwrap().no_code_affine_cleanup);
        let pair_fields = lookup(pair).unwrap().shape.direct_fields().unwrap();
        let claims = pair_fields
            .iter()
            .map(|field| vec![StructuralPathSegment::Field(field.identity)])
            .collect::<Vec<_>>();
        let claim_types =
            terminal_semantics::owned_structure::ClaimTypes::new(&declared.structural_types)
                .unwrap();
        terminal_semantics::owned_structure::validate_complete_claim_frontier(
            &claim_types,
            pair,
            &[],
            claims.iter().map(Vec::as_slice),
            &|_, _| false,
        )
        .unwrap();
        assert!(
            terminal_semantics::owned_structure::validate_complete_claim_frontier(
                &claim_types,
                pair,
                &[],
                claims[..1].iter().map(Vec::as_slice),
                &|_, _| false
            )
            .is_err()
        );
        terminal_semantics::owned_structure::validate_complete_claim_frontier(
            &claim_types,
            conditional,
            &[],
            std::iter::empty::<&[StructuralPathSegment]>(),
            &|prefix, case| prefix.is_empty() && case == empty,
        )
        .unwrap();
        let cases = lookup(conditional).unwrap().shape.sum_cases().unwrap();
        let active = vec![
            StructuralPathSegment::Case(live),
            StructuralPathSegment::Field(cases[1].fields[0].identity),
        ];
        terminal_semantics::owned_structure::validate_complete_claim_frontier(
            &claim_types,
            conditional,
            &[],
            [active.as_slice()],
            &|prefix, case| prefix.is_empty() && case == live,
        )
        .unwrap();
        assert!(
            terminal_semantics::owned_structure::validate_complete_claim_frontier(
                &claim_types,
                conditional,
                &[],
                [active.as_slice()],
                &|prefix, case| prefix.is_empty() && case == empty
            )
            .is_err()
        );
    }

    #[test]
    fn scalar_homes_keep_their_identity_beside_qualified_array_elements() {
        let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let plain = ValueType::Scalar(scalar, Qualification::NONE);
        let wrapping = ValueType::Scalar(scalar, Qualification::of_policy(Policy::Wrapping));
        let machine = MachineId::new(1).unwrap();
        let mut types = IdTable::default();
        let wrapping_id = types.push(RecordType {
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: "wrapping-u32".into(),
            shape: StorageShape::PrimitiveScalar {
                scalar_type: scalar,
                qualification: Qualification::of_policy(Policy::Wrapping),
            },
            requires: Vec::new(),
            authored_layout: false,
            erased: Vec::new(),
        });
        types.push(RecordType {
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: "wrapping-elements".into(),
            shape: StorageShape::FixedArray {
                element: wrapping_id,
                qualification: Qualification::NONE,
                length: terminal_psi::ArrayExtent::Literal(2),
            },
            requires: Vec::new(),
            authored_layout: false,
            erased: Vec::new(),
        });
        let source = SourceOrigin::Unpositioned(Unpositioned::SpanAbsent);
        let mut signatures = IdTable::default();
        signatures.push(Signature {
            operational: Default::default(),
            parameters: vec![plain],
            erased: Vec::new(),
            borrowed: vec![Borrowed {
                position: 0,
                access: language_core::ReferenceAccess::Shared,
                referent: crate::body::BorrowedReferent::Value,
                regions: crate::body::Regions::NONE,
                home: Some("plain-u32".into()),
            }],
            result: Some(plain),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            content_ensures: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            reaches: crate::Ceiling::Inferred,
            invokes: crate::Ceiling::Inferred,
            crashes: CrashCeiling::Authored(Vec::new()),
            termination: Termination::Silent,
            ranking: None,
        });
        let mut bodies = IdTable::default();
        bodies.push(Body {
            assembly_target_requirement: Default::default(),
            slots: vec![plain, wrapping, plain, plain],
            statements: vec![
                Statement::Declare {
                    slot: 1,
                    home: Some("wrapping-u32".into()),
                    source,
                },
                Statement::Declare {
                    slot: 2,
                    home: Some("plain-alias".into()),
                    source,
                },
                Statement::Bind {
                    slot: 3,
                    value: Expression {
                        call_context: None,
                        kind: ExpressionKind::Integer(IntegerValue::Unsigned(0)),
                        result: Some(plain),
                        source,
                    },
                },
                Statement::discard(Expression {
                    call_context: None,
                    kind: ExpressionKind::Call {
                        callee: CallTarget::Machine(MachineId::new(2).unwrap()),
                        arguments: vec![Expression {
                            call_context: None,
                            kind: ExpressionKind::Borrow {
                                access: language_core::ReferenceAccess::Shared,
                                place: Box::new(Expression {
                                    call_context: None,
                                    kind: ExpressionKind::Slot(3),
                                    result: Some(plain),
                                    source,
                                }),
                                home: Some("plain-u32".into()),
                            },
                            result: Some(plain),
                            source,
                        }],
                        designated: None,
                        required_contract: None,
                        static_reach_binding: None,
                        static_reach_arguments: Vec::new(),
                        forwarded_binders: Vec::new(),
                        proof_arguments: Vec::new(),
                    },
                    result: Some(plain),
                    source,
                }),
                Statement::Arm {
                    guard: ArmGuard::Always,
                    target: Target::Value(Expression {
                        call_context: None,
                        kind: ExpressionKind::Slot(0),
                        result: Some(plain),
                        source,
                    }),
                    source,
                },
            ],
        });
        signatures.push(signatures.get(machine).unwrap().clone());
        bodies.push(Body {
            assembly_target_requirement: Default::default(),
            slots: vec![plain],
            statements: vec![Statement::Arm {
                guard: ArmGuard::Always,
                target: Target::Value(Expression {
                    call_context: None,
                    kind: ExpressionKind::Slot(0),
                    result: Some(plain),
                    source,
                }),
                source,
            }],
        });
        let declared = declare(
            machine,
            &types,
            &bodies,
            signatures.values(),
            &[],
            None,
            TerminalIdentityTableBuilder::default(),
        )
        .unwrap();
        let records = &declared.records;
        let plain_id = records
            .primitive(plain, Some("plain-u32"), machine)
            .unwrap();
        let alias_id = records
            .primitive(plain, Some("plain-alias"), machine)
            .unwrap();
        assert_eq!(
            records.slot_homes(machine, machine).unwrap(),
            &[None, None, None, Some(plain_id)]
        );
        assert_ne!(plain_id, wrapping_id);
        assert_ne!(plain_id, alias_id);
        assert_eq!(
            records
                .primitive(wrapping, Some("wrapping-u32"), machine)
                .unwrap(),
            wrapping_id
        );
        assert!(
            records
                .primitive(plain, Some("wrapping-u32"), machine)
                .is_err()
        );
        assert!(records.primitive(plain, None, machine).is_err());
        for (id, identity) in [
            (plain_id, "plain-u32"),
            (alias_id, "plain-alias"),
            (wrapping_id, "wrapping-u32"),
        ] {
            let row = declared
                .structural_types
                .iter()
                .find(|row| row.id == id)
                .unwrap();
            assert_eq!(declared.identities.text(row.identity), Some(identity));
            assert_eq!(row.shape, StructuralTypeShape::PrimitiveScalar(scalar));
        }
        let elaboration = crate::lower_bodies(machine, &bodies, &signatures, &types).unwrap();
        let lowered = &elaboration.module.machines[0];
        assert_eq!(lowered.structural_parameters[0].structural_type, plain_id);
        let homes: Vec<_> = lowered
            .operations()
            .filter(|operation| {
                matches!(
                    operation.kind,
                    OperationKind::EstablishPrimitiveLocal { .. }
                )
            })
            .map(|operation| operation.result.as_structural().unwrap().structural_type)
            .collect();
        assert_eq!(homes, [wrapping_id, alias_id, plain_id]);
    }
}
