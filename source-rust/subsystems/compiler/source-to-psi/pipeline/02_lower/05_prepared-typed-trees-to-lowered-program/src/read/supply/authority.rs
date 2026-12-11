#![deny(clippy::wildcard_enum_match_arm)]

use crate::read::refuse_at;
/*
What a declared domain on a value lets the machine being read do with that
value's contents. Every site of the reader that looks inside a data value or
changes one asks here, so a domain's protection has one owner.

`wiki/spec/language/domains.md`, "Governed subjects and operations": "A
qualified field protects that field; a qualified whole record protects its
contained fields", "Reading stored contents, including discriminants,
comparisons, codecs, and runtime reflection, requires read authority.
Changing contents, including projected writes, whole-value replacement of a
governed place, and atomic stores, requires write authority."

Moving, lending and passing a whole value on is none of these ("Moving an
intact governed value transports its policy and custody"), so those sites
keep the value's complete type and ask nothing.

The record lookups that look inside a value (`member_of`, `case_position`,
`field_type`, `payload_type`, `case_pattern`, `array_element`) take an
`Opened` rather than a bare record, and an `Opened` comes only from here: from
`opened`, which asks, or from `constructing`, which names a fresh carrier
that owes nothing. A new site that projects, tests a case or indexes cannot
skip the question by matching the record out of a qualified type with `_`.
Shape metadata (`data_type`) stays open: "Type/field metadata and already
established proof facts are not new runtime reads".

The Build evaluates the policy's plan before this reader forms an operation
(`wiki/spec/resources/access.md`). An unevaluated plan cannot justify the
operation, so its use is refused. A complete plan stays with the value through
lowering; the canonical judgment checks its rules against the actual memory and
invocation. A domain with no policy restricts neither axis ("Omitting a policy, or omitting the reader or writer axis in a policy,
adds no restriction on that axis").
*/

use semantic_vocabulary::{MachineId, ScalarType, StructuralTypeId};
use terminal_check_tables::Checked;

use crate::Unserved;
use crate::body::{Expression, Qualification, Regions, StorageShape, ValueType};
use crate::qualifications::explain_policy_refusal;
use crate::read::Program;

/// Kind of access a site performs on a value's contents.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum Access {
    /// Reads inside a value: field, element, payload, or case tag.
    Read,
    /// Selects storage for a shared borrow without copying contents.
    Borrow,
    /// Overwrites the whole value with another of the same type.
    Replace,
    /// Modifies part of a value: field/element store or exclusive borrow.
    Write,
}

/// A record opened for content access or construction. Only this module
/// constructs it; any access policy stays attached for checking before execution.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::read) struct Opened {
    record: StructuralTypeId,
    regions: Regions,
}

impl Opened {
    /// Opens a fresh record being constructed before any domain governs it
    /// (domains.md).
    pub(in crate::read) fn constructing(record: StructuralTypeId) -> Self {
        Self {
            record,
            regions: Regions::NONE,
        }
    }

    pub(in crate::read) fn record(self) -> StructuralTypeId {
        self.record
    }

    /// Returns the underlying record type with its lifetime arguments.
    pub(in crate::read) fn carrier(self) -> ValueType {
        ValueType::Record(self.record, Qualification::NONE, self.regions)
    }
}

impl Program<'_> {
    /// Checks whether the current machine may perform `access` on `value_type`;
    /// every domain on the type must allow it.
    pub(in crate::read) fn authorized(
        &self,
        id: MachineId,
        value_type: ValueType,
        access: Access,
    ) -> Checked<()> {
        self.authorized_domains(id, value_type.qualification().domains, access)
    }

    fn authorized_domains(
        &self,
        id: MachineId,
        domains: crate::body::DomainSet,
        access: Access,
    ) -> Checked<()> {
        if domains.is_empty() {
            return Ok(());
        }
        let no_span = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        for domain in domains.members() {
            let definition = self.domain_theory(id, domain)?;
            // Reject unevaluated policy plans; complete plans stay attached
            // and are checked against actual storage before execution.
            if let crate::source_state::domain::DomainIssuance::Planned(policy) =
                definition.issuance()
            {
                let operation = match access {
                    Access::Read | Access::Borrow => {
                        "read inside a value governed by an access policy"
                    }
                    Access::Replace => "replacement of a value governed by an access policy",
                    Access::Write => "write inside a value governed by an access policy",
                };
                return Err(explain_policy_refusal(
                    policy,
                    crate::reject(id, no_span, operation),
                ));
            }
            // Pure predicates restrict validity, not access; default invariants
            // keep their restoration windows on storage, including standalone roots.
        }
        Ok(())
    }

    /// Returns the opened record for a data value after checking `access`, or
    /// `None` for non-data values.
    pub(in crate::read) fn opened(
        &self,
        id: MachineId,
        value_type: Option<ValueType>,
        access: Access,
    ) -> Checked<Option<Opened>> {
        let Some(value_type @ ValueType::Record(record, _, regions)) = value_type else {
            return Ok(None);
        };
        self.authorized(id, value_type, access)?;
        Ok(Some(Opened { record, regions }))
    }

    /// Checks `access` on the base expression of a place projection.
    pub(in crate::read) fn opened_place(
        &self,
        id: MachineId,
        base: &Expression,
        access: Access,
    ) -> Checked<Option<Opened>> {
        self.opened(id, base.result, access)
    }

    /// Checks write access through `place` (a slot or projection path). Follows
    /// saved match subjects back to the captured place.
    pub(in crate::read) fn written_through(
        &self,
        id: MachineId,
        place: &Expression,
    ) -> Checked<()> {
        let mut captures = crate::read::storage_path::Captures::new(id, &self.captures);
        crate::read::storage_path::walk(
            place,
            |capture| captures.resolve(capture),
            |_, base| {
                if let Some(value_type) = base.result {
                    self.authorized(id, value_type, Access::Write)?;
                }
                Ok(())
            },
        )?;
        Ok(())
    }

    pub(in crate::read) fn representation_read_authorized(
        &self,
        id: MachineId,
        place: &Expression,
    ) -> Checked<()> {
        let mut captures = crate::read::storage_path::Captures::new(id, &self.captures);
        crate::read::storage_path::walk(
            place,
            |capture| captures.resolve(capture),
            |_, base| {
                if let Some(value_type) = base.result {
                    self.authorized(id, value_type, Access::Read)?;
                }
                Ok(())
            },
        )?;
        let Some(root_value) = place.result else {
            return Ok(());
        };
        if !matches!(root_value, ValueType::Record(..)) {
            return self.authorized(id, root_value, Access::Read);
        }
        let mut pending = vec![root_value];
        let mut visited = Vec::new();
        while let Some(value_type) = pending.pop() {
            self.authorized(id, value_type, Access::Read)?;
            let ValueType::Record(record, _, _) = value_type else {
                continue;
            };
            if visited.contains(&record) {
                continue;
            }
            visited.push(record);
            match &self.data_type(id, record)?.shape {
                StorageShape::Record(fields) => {
                    pending.extend(fields.iter().map(|field| field.value_type))
                }
                StorageShape::Sum(cases) => {
                    pending.extend(
                        cases
                            .iter()
                            .flat_map(|case| case.fields.iter().map(|field| field.value_type)),
                    );
                }
                StorageShape::FixedArray {
                    element,
                    qualification,
                    ..
                }
                | StorageShape::ElementView {
                    element,
                    qualification,
                    ..
                } => pending.push(self.storage_value_type(id, *element, *qualification)?),
                StorageShape::AtomicCell(_, qualification) => {
                    self.authorized_domains(id, qualification.domains, Access::Read)?;
                }
                StorageShape::ByteSequence(_) | StorageShape::PrimitiveScalar { .. } => {}
                StorageShape::Opaque | StorageShape::BorrowingOpaque { .. } => {
                    return Err(crate::reject(
                        id,
                        place.source,
                        "cannot read the raw representation of opaque storage",
                    ));
                }
                StorageShape::TypeParameter(_) | StorageShape::Reference { .. } => {
                    return Err(refuse_at(
                        id,
                        Unserved::Expression("representation read without ordinary closed storage"),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Rejects zero-initialization of `value_type` if zeroed storage would
    /// fabricate a value in an unestablished domain or an unzeroable type.
    ///
    /// Default domains require their predicates and issuance routes before
    /// observation; gating propagates through fields, though a zero-valid first
    /// sum case avoids gating later payloads (dependent_values.md).
    ///
    /// When `omitted` is `Some(field)`, reports a `..` literal error because
    /// omitted fields cannot fabricate permissions, references, callables, or
    /// proof values (data_and_literals.md).
    pub(in crate::read) fn zero_established(
        &mut self,
        id: MachineId,
        value_type: ValueType,
        omitted: Option<&str>,
        source: crate::SourceOrigin,
    ) -> Checked<()> {
        let Some((held, reason)) = self.missing_zero(id, value_type, Some(source))? else {
            return Ok(());
        };
        Err(match omitted {
            Some(field) => crate::reject(
                id,
                source,
                format!(
                    "`..` cannot supply the field `{field}`: its value holds {held}; write the field's value"
                ),
            ),
            None => crate::reject(id, source, reason),
        })
    }

    /// Returns true if `value_type` has a valid zero representation.
    pub(in crate::read) fn has_zero_representation(
        &mut self,
        id: MachineId,
        value_type: ValueType,
    ) -> Checked<bool> {
        Ok(self.missing_zero(id, value_type, None)?.is_none())
    }

    fn missing_zero_domains(
        &mut self,
        id: MachineId,
        domains: crate::body::DomainSet,
        contained: bool,
        establishment: Option<crate::SourceOrigin>,
    ) -> Checked<Option<(&'static str, &'static str)>> {
        for domain in domains.members() {
            if let Some(source) = establishment {
                // Field predicates belong to the enclosing data type's
                // invariants; a standalone zeroed scalar has no such owner.
                if !contained && has_predicates(self.domain_theory(id, domain)?) {
                    return Err(crate::reject(
                        id,
                        source,
                        "zero-established value in a domain that must be established",
                    ));
                }
                self.issue(id, domain, source)?;
            } else {
                use crate::source_state::domain::DomainIssuance;
                let can_issue = match self.domain_theory(id, domain)?.issuance() {
                    DomainIssuance::Unrestricted => true,
                    DomainIssuance::Only(routes) => self.is_issuance_route(id, routes)?,
                    DomainIssuance::Planned(_) => false,
                };
                if !can_issue {
                    return Ok(Some((
                        "issuer-controlled evidence",
                        "zero cannot supply authority",
                    )));
                }
            }
        }
        Ok(None)
    }

    fn missing_zero(
        &mut self,
        id: MachineId,
        value_type: ValueType,
        establishment: Option<crate::SourceOrigin>,
    ) -> Checked<Option<(&'static str, &'static str)>> {
        if !matches!(value_type, ValueType::Record(..)) {
            if let Some(missing) = self.missing_zero_domains(
                id,
                value_type.qualification().domains,
                false,
                establishment,
            )? {
                return Ok(Some(missing));
            }
            if matches!(value_type.scalar(), Some(ScalarType::Callable(_))) {
                return Ok(Some(("a callable", "zero-initialized callable")));
            }
            return Ok(None);
        }
        // Track each type with whether it appears inside a record field.
        let mut pending = vec![(value_type, false)];
        while let Some((value_type, contained)) = pending.pop() {
            if let Some(missing) = self.missing_zero_domains(
                id,
                value_type.qualification().domains,
                contained,
                establishment,
            )? {
                return Ok(Some(missing));
            }
            if matches!(value_type.scalar(), Some(ScalarType::Callable(_))) {
                return Ok(Some(("a callable", "zero-initialized callable")));
            }
            let ValueType::Record(record, _, _) = value_type else {
                continue;
            };
            let data = self.data_type(id, record)?;
            // Zeroed storage supplies no erased proof terms (contracts.md);
            // check record erased fields or the first case of a sum.
            let zero_case = (!data.cases().is_empty()).then_some(0);
            if data.erased.iter().any(|erased| erased.case == zero_case) {
                return Ok(Some((
                    "an erased witness",
                    "zero supplies no erased witness",
                )));
            }
            match &data.shape {
                StorageShape::TypeParameter(_) => {
                    return Ok(Some((
                        "an unspecialized type parameter",
                        "zero initialization requires a specialized storage type",
                    )));
                }
                StorageShape::Opaque | StorageShape::BorrowingOpaque { .. } => {
                    return Ok(Some((
                        "boundary-supplied contents",
                        "opaque initialization requires boundary-supplied contents",
                    )));
                }
                StorageShape::Record(fields) => {
                    if fields
                        .iter()
                        .any(|field| !field.byte_predicates.holds_for(&[]))
                    {
                        return Ok(Some((
                            "a non-empty byte view",
                            "zero supplies no non-empty byte view",
                        )));
                    }
                    pending.extend(fields.iter().map(|field| (field.value_type, true)));
                }
                // Zero-initializing a sum selects its first case with a zeroed payload.
                StorageShape::Sum(cases) => {
                    if let Some(first) = cases.first() {
                        if first
                            .fields
                            .iter()
                            .any(|field| !field.byte_predicates.holds_for(&[]))
                        {
                            return Ok(Some((
                                "a non-empty byte view",
                                "zero supplies no non-empty byte view",
                            )));
                        }
                        pending.extend(first.fields.iter().map(|field| (field.value_type, true)));
                    }
                }
                StorageShape::FixedArray {
                    element,
                    qualification,
                    length,
                } => {
                    if *length != terminal_psi::ArrayExtent::Literal(0) {
                        pending.push((
                            self.storage_value_type(id, *element, *qualification)?,
                            false,
                        ));
                    }
                }
                // Zero produces an empty immutable view without borrowing elements.
                StorageShape::ElementView {
                    access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                    ..
                } => {}
                StorageShape::ElementView { .. } => {
                    return Ok(Some((
                        "a mutable view",
                        "zero-established mutable sequence",
                    )));
                }
                StorageShape::Reference { .. } => {
                    return Ok(Some((
                        "a borrowed reference, and zeroed storage supplies no borrowed reference",
                        "zero-established reference without backing",
                    )));
                }
                StorageShape::PrimitiveScalar {
                    scalar_type: ScalarType::Callable(_),
                    ..
                } => return Ok(Some(("a callable", "zero-initialized callable"))),
                StorageShape::ByteSequence(carrier) => {
                    if carrier.is_borrowed() && !carrier.is_shared_readable_view() {
                        return Ok(Some((
                            "a borrowed byte view",
                            "zero supplies no byte-view backing",
                        )));
                    }
                    for domain in value_type.qualification().domains.members() {
                        let theory = self.domain_theory(id, domain)?;
                        if let Some((_, predicate)) =
                            crate::source_state::byte_predicates::byte_slice_domain_predicate(
                                self.typed, theory,
                            )
                            && !predicate.holds_for(&[])
                        {
                            return Ok(Some((
                                "a non-empty byte view",
                                "zero supplies no non-empty byte view",
                            )));
                        }
                    }
                }
                StorageShape::AtomicCell(..) | StorageShape::PrimitiveScalar { .. } => {}
            }
        }
        Ok(None)
    }

    fn zero_domains_need_field_construction(
        &self,
        id: MachineId,
        value_type: ValueType,
        contained: bool,
    ) -> Checked<bool> {
        use crate::source_state::domain::DomainIssuance;
        let domains = value_type.qualification().domains;
        if domains.is_empty() {
            return Ok(false);
        }
        let plain = value_type
            .qualified(Qualification::NONE)
            .unwrap_or(value_type);
        let plain_erased = plain.erased();
        for domain in domains.members() {
            let definition = self.domain_theory(id, domain)?;
            let restricted_issuance =
                !matches!(definition.issuance(), DomainIssuance::Unrestricted);
            let has_prerequisites = self.declared_domains.iter().any(|row| {
                row.instance == domain
                    && row.carrier.erased() == plain_erased
                    && !row.required_memberships.is_empty()
            });
            if restricted_issuance || has_prerequisites {
                return Ok(true);
            }
            if !contained && (has_predicates(definition) || value_type.scalar().is_some()) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Returns true if zero-initializing `value_type` must construct fields
    /// explicitly to check domain issuance and predicates instead of emitting
    /// `EstablishZeroedStructural`.
    pub(in crate::read) fn zero_needs_field_construction(
        &self,
        id: MachineId,
        value_type: ValueType,
    ) -> Checked<bool> {
        if !matches!(value_type, ValueType::Record(..)) {
            return self.zero_domains_need_field_construction(id, value_type, false);
        }
        let mut pending = vec![(value_type, false)];
        let mut visited: Vec<(StructuralTypeId, bool)> = Vec::new();
        while let Some((value_type, contained)) = pending.pop() {
            if self.zero_domains_need_field_construction(id, value_type, contained)? {
                return Ok(true);
            }
            let ValueType::Record(record, _, _) = value_type else {
                continue;
            };
            if visited.contains(&(record, contained)) {
                continue;
            }
            visited.push((record, contained));
            let data = self.data_type(id, record)?;
            match &data.shape {
                StorageShape::Record(fields) => {
                    pending.extend(fields.iter().map(|field| (field.value_type, true)));
                }
                StorageShape::Sum(cases) => pending.extend(
                    cases
                        .iter()
                        .flat_map(|case| case.fields.iter().map(|field| (field.value_type, true))),
                ),
                StorageShape::FixedArray {
                    element,
                    qualification,
                    ..
                } => {
                    pending.push((
                        self.storage_value_type(id, *element, *qualification)?,
                        false,
                    ));
                }
                StorageShape::TypeParameter(_)
                | StorageShape::Opaque
                | StorageShape::BorrowingOpaque { .. }
                | StorageShape::ElementView { .. }
                | StorageShape::Reference { .. }
                | StorageShape::AtomicCell(..)
                | StorageShape::ByteSequence(_)
                | StorageShape::PrimitiveScalar { .. } => {}
            }
        }
        Ok(false)
    }
}

/// Returns true if the domain defines predicates beyond its name.
pub(crate) fn has_predicates(definition: &crate::source_state::domain::DomainDefinition) -> bool {
    definition.predicate_presence != language_core::DomainPredicatePresence::Absent
        || !definition.facts.is_empty()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::body::RecordType;
    use crate::read::places::RecordSource;
    use crate::source_state::TypedTrees;
    use terminal_check_tables::RefusalReason::Violation;

    #[test]
    fn zero_established_classifies_unzeroable_types_as_violation() {
        let typed = TypedTrees::default();
        let id = MachineId::new(1).expect("1 is nonzero");
        let source = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let mut program = Program::new(&typed, false);

        let empty = program.push_record_row(
            RecordType {
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "Empty".into(),
                shape: StorageShape::Record(Vec::new()),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            RecordSource::default(),
        );
        assert!(
            program
                .zero_established(id, ValueType::record(empty), None, source)
                .is_ok()
        );

        for shape in [
            StorageShape::Opaque,
            StorageShape::Reference {
                referent: empty,
                access: terminal_psi::StructuralAccess::SharedBorrow,
            },
            StorageShape::ElementView {
                element: empty,
                qualification: Qualification::NONE,
                access: Some(terminal_psi::StructuralAccess::MutableBorrow),
            },
        ] {
            let row = program.push_record_row(
                RecordType {
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    cleanup: None,
                    identity: "Unzeroable".into(),
                    shape,
                    requires: Vec::new(),
                    authored_layout: None,
                    has_erased_lifetimes: false,
                    erased: Vec::new(),
                },
                RecordSource::default(),
            );
            assert_eq!(
                program
                    .zero_established(id, ValueType::record(row), None, source)
                    .unwrap_err()
                    .reason,
                Violation
            );
            assert_eq!(
                program
                    .zero_established(id, ValueType::record(row), Some("field"), source)
                    .unwrap_err()
                    .reason,
                Violation
            );
        }

        // Rigid type parameter and erased-field records reject as Violation and report no zero.
        let rigid_row = program.push_record_row(
            RecordType {
                multiplicity: terminal_psi::StructuralMultiplicity::Affine,
                cleanup: None,
                identity: "T".into(),
                shape: StorageShape::TypeParameter(terminal_check_tables::values::RigidType(1)),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            RecordSource::default(),
        );
        let erased_row = program.push_record_row(
            RecordType {
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "WithErased".into(),
                shape: StorageShape::Record(Vec::new()),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: vec![crate::body::ErasedField {
                    id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                    identity: "tag".into(),
                    type_identity: "bool".into(),
                    value_type: ValueType::plain(ScalarType::Boolean),
                    evidence: false,
                    mathematical_type: None,
                    value_index: false,
                    case: None,
                    position: 0,
                }],
            },
            RecordSource::default(),
        );
        for row in [rigid_row, erased_row] {
            assert_eq!(
                program.has_zero_representation(id, ValueType::record(row)),
                Ok(false)
            );
            assert_eq!(
                program
                    .zero_established(id, ValueType::record(row), None, source)
                    .unwrap_err()
                    .reason,
                Violation
            );
        }
    }

    #[test]
    fn authorized_and_representation_reads_classify_planned_policies_and_shapes() {
        use crate::body::{DomainInstance, DomainSet, ExpressionKind, RecordType};
        use crate::read::places::RecordSource;
        use crate::source_state::domain::{
            AccessPlanJudgment, DomainAccessPolicy, DomainDefinition,
        };
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};
        use terminal_check_tables::RefusalReason::{Unsupported, Violation};

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            [
                (SymbolKind::Domain, SymbolNameRef::Static("Open")),
                (SymbolKind::Domain, SymbolNameRef::Static("Planned")),
            ],
        );
        let open_sym = children.handle_at(0);
        let planned_sym = children.handle_at(1);
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let open_id = typed.semantic_domains.intern("Open");
        let planned_id = typed.semantic_domains.intern("Planned");
        typed.push_domain_definition(DomainDefinition {
            symbol: open_sym,
            name: "Open".into(),
            semantic_id: open_id,
            ..Default::default()
        });
        typed.push_domain_definition(DomainDefinition {
            symbol: planned_sym,
            name: "Planned".into(),
            semantic_id: planned_id,
            access_policy: Some(DomainAccessPolicy {
                selection: Default::default(),
                source_span: Default::default(),
                plan: AccessPlanJudgment::Unevaluated,
            }),
            ..Default::default()
        });

        let id = MachineId::new(1).expect("1 is nonzero");
        let source = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let mut program = Program::new(&typed, false);

        let open_qual = Qualification {
            policy: None,
            domains: DomainSet::EMPTY
                .with(DomainInstance {
                    declaration: open_sym,
                    identity: open_id,
                })
                .unwrap(),
        };
        let planned_qual = Qualification {
            policy: None,
            domains: DomainSet::EMPTY
                .with(DomainInstance {
                    declaration: planned_sym,
                    identity: planned_id,
                })
                .unwrap(),
        };

        // Positive twin: unrestricted domain allows access; unevaluated plan rejects as Violation.
        assert!(
            program
                .authorized(
                    id,
                    ValueType::Scalar(ScalarType::Boolean, open_qual),
                    Access::Read
                )
                .is_ok()
        );
        assert_eq!(
            program
                .authorized(
                    id,
                    ValueType::Scalar(ScalarType::Boolean, planned_qual),
                    Access::Read
                )
                .unwrap_err()
                .reason,
            Violation
        );

        let place_for = |program: &mut Program<'_>, shape: StorageShape| {
            let row = program.push_record_row(
                RecordType {
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    cleanup: None,
                    identity: "Item".into(),
                    shape,
                    requires: Vec::new(),
                    authored_layout: None,
                    has_erased_lifetimes: false,
                    erased: Vec::new(),
                },
                RecordSource::default(),
            );
            Expression {
                call_context: None,
                kind: ExpressionKind::Slot(0),
                result: Some(ValueType::record(row)),
                source,
            }
        };

        // Positive twins: unrestricted AtomicCell and ByteSequence are allowed.
        let atomic_ok = place_for(
            &mut program,
            StorageShape::AtomicCell(semantic_vocabulary::AtomicCellType::Boolean, open_qual),
        );
        assert!(
            program
                .representation_read_authorized(id, &atomic_ok)
                .is_ok()
        );

        let bytes_ok = place_for(
            &mut program,
            StorageShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BoundedOwned {
                capacity: 4,
            }),
        );
        assert!(
            program
                .representation_read_authorized(id, &bytes_ok)
                .is_ok()
        );

        // Negative twins: AtomicCell with unevaluated plan and Opaque reject as Violation.
        let atomic_planned = place_for(
            &mut program,
            StorageShape::AtomicCell(semantic_vocabulary::AtomicCellType::Boolean, planned_qual),
        );
        assert_eq!(
            program
                .representation_read_authorized(id, &atomic_planned)
                .unwrap_err()
                .reason,
            Violation
        );
        let opaque = place_for(&mut program, StorageShape::Opaque);
        assert_eq!(
            program
                .representation_read_authorized(id, &opaque)
                .unwrap_err()
                .reason,
            Violation
        );

        // Rigid type parameter remains Unsupported.
        let rigid = place_for(
            &mut program,
            StorageShape::TypeParameter(terminal_check_tables::values::RigidType(1)),
        );
        assert_eq!(
            program
                .representation_read_authorized(id, &rigid)
                .unwrap_err()
                .reason,
            Unsupported
        );
    }
}
