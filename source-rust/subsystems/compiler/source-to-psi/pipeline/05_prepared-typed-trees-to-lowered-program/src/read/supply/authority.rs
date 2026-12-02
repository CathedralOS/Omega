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

/// What a site does to the contents of a value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum Access {
    /// Reads inside it: a field, an element, a payload, its case.
    Read,
    /// Selects storage for a shared loan without copying its contents.
    Borrow,
    /// Stores a complete value of the same type over it.
    Replace,
    /// Changes part of it: a store into a field or an element, or an
    /// exclusive loan of one.
    Write,
}

/// A record whose operation can reach canonical access checking, or a fresh
/// carrier being constructed. Only this module makes one; the complete plan
/// remains attached for the storage/caller judgment before execution.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::read) struct Opened {
    record: StructuralTypeId,
    regions: Regions,
}

impl Opened {
    /// The record of a carrier being constructed, which no domain governs
    /// yet: "Constructing a fresh valid carrier precedes establishing its
    /// qualification" (domains.md), and "it does not retroactively require
    /// a constructor to read or write an already-protected value".
    pub(in crate::read) fn constructing(record: StructuralTypeId) -> Self {
        Self {
            record,
            regions: Regions::NONE,
        }
    }

    pub(in crate::read) fn record(self) -> StructuralTypeId {
        self.record
    }

    /// The underlying record type retains this value's actual lifetime arguments.
    pub(in crate::read) fn carrier(self) -> ValueType {
        ValueType::Record(self.record, Qualification::NONE, self.regions)
    }
}

impl Program<'_> {
    /// Whether the machine being read may do `access` to the contents of a
    /// value of type `value_type`: every declared domain the type carries
    /// must permit it.
    pub(in crate::read) fn authorized(
        &self,
        id: MachineId,
        value_type: ValueType,
        access: Access,
    ) -> Checked<()> {
        for domain in value_type.qualification().domains.members() {
            let definition = self.domain_theory(id, domain)?;
            // Only a complete selected plan can reach operation checking.
            // Its canonical field/caller rules remain attached to the value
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
                    refuse_at(id, Unserved::Expression(operation)),
                ));
            }
            // Pure predicates restrict validity, independently of access.
            // Canonical default requirements keep their restoration windows
            // on the actual storage, including standalone qualified roots.
        }
        Ok(())
    }

    /// The record a data value is, once `access` to its contents is
    /// authorized: `None` for a value that is not data. This is how a site
    /// takes a data value apart.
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

    /// Authorize the actual value a place expression projects through.
    pub(in crate::read) fn opened_place(
        &self,
        id: MachineId,
        base: &Expression,
        access: Access,
    ) -> Checked<Option<Opened>> {
        self.opened(id, base.result, access)
    }

    /// Authorizes a partial write through `place`, a slot or a path of
    /// fields, elements and case payloads beneath one: each value the path
    /// goes through is changed in part. A subject a match saved is the
    /// place the match captured, so the path continues through it.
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
        let mut pending: Vec<_> = place.result.into_iter().collect();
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
                StorageShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                    ..
                })
                | StorageShape::PrimitiveScalar { .. } => {}
                _ => {
                    return Err(refuse_at(
                        id,
                        Unserved::Expression("representation read without ordinary closed storage"),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Refuses a zero-established value of `value_type` when the zero
    /// representation would hold a value in a domain nobody established.
    ///
    /// dependent_values.md, "Default domains and zero initialization": "A
    /// zeroed storage representation can be accessed as an established
    /// value only after its default-domain obligations hold", and "Gating
    /// propagates through containment; a zero-valid first sum case can
    /// represent emptiness without constructing a gated payload." A domain
    /// declared on a constructed field owes its predicates through the owning
    /// data type. Issuance is separate: zero construction must be authorized by
    /// the same exact route as an explicit domain addition.
    ///
    /// `omitted` names the field a literal's `..` zeroes. data_and_literals.md,
    /// "Explicit field omission": "The marker supplies no authority, borrowed
    /// reference, callable or proof witness merely because storage can be
    /// zeroed", so a zero that would have to hold a reference or a mutable
    /// view is the program's error at that literal.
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
            None => refuse_at(id, Unserved::Statement(reason)),
        })
    }

    /// A missing representation can become a hole. A missing declaration or
    /// issuer permission still rejects at its original obligation.
    pub(in crate::read) fn has_zero_representation(
        &mut self,
        id: MachineId,
        value_type: ValueType,
    ) -> Checked<bool> {
        Ok(self.missing_zero(id, value_type, None)?.is_none())
    }

    fn missing_zero(
        &mut self,
        id: MachineId,
        value_type: ValueType,
        establishment: Option<crate::SourceOrigin>,
    ) -> Checked<Option<(&'static str, &'static str)>> {
        let unserved = |what| Err(refuse_at(id, Unserved::Statement(what)));
        // Each type with whether it is a field of a record in the value.
        let mut pending = vec![(value_type, false)];
        while let Some((value_type, contained)) = pending.pop() {
            for domain in value_type.qualification().domains.members() {
                if let Some(source) = establishment {
                    // A field's predicates are clauses of the data type that
                    // declares it (`predicates`), so the checker judges whether
                    // zero satisfies them and keeps the window when it does not.
                    // A zeroed local that is itself the qualified scalar has no
                    // such owner.
                    if !contained && has_predicates(self.domain_theory(id, domain)?) {
                        return unserved(
                            "zero-established value in a domain that must be established",
                        );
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
            if matches!(value_type.scalar(), Some(ScalarType::Callable(_))) {
                return Ok(Some(("a callable", "zero-initialized callable")));
            }
            let ValueType::Record(record, _, _) = value_type else {
                continue;
            };
            let data = self.data_type(id, record)?;
            // Zeroed storage supplies no erased term: "Construction supplies
            // the erased term ...; there is no general implicit inhabitance
            // or default-value search" (contracts.md). Only a record's own
            // erased fields, or those of the first case a zero sum selects,
            // would need one.
            let zero_case = (!data.cases().is_empty()).then_some(0);
            if data.erased.iter().any(|erased| erased.case == zero_case) {
                if establishment.is_none() {
                    return Ok(Some((
                        "an erased witness",
                        "zero supplies no erased witness",
                    )));
                }
                return unserved("zero value of data with an erased field");
            }
            match &data.shape {
                StorageShape::TypeParameter(_) => {
                    return unserved("zero initialization requires a specialized storage type");
                }
                StorageShape::Opaque | StorageShape::BorrowingOpaque { .. } => {
                    return Ok(Some((
                        "boundary-supplied contents",
                        "opaque initialization requires boundary-supplied contents",
                    )));
                }
                StorageShape::Record(fields) => {
                    pending.extend(fields.iter().map(|field| (field.value_type, true)));
                }
                // "The ordinary zero representation of a sum selects the
                // first declared case and a recursively zeroed payload."
                StorageShape::Sum(cases) => pending.extend(
                    cases
                        .first()
                        .into_iter()
                        .flat_map(|case| case.fields.iter().map(|field| (field.value_type, true))),
                ),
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
                // The canonical zero producer establishes an actual empty
                // immutable sequence; no element is constructed or borrowed.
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
                StorageShape::ByteSequence(carrier)
                    if carrier.is_borrowed() && !carrier.is_shared_readable_view() =>
                {
                    return Ok(Some((
                        "a borrowed byte view",
                        "zero supplies no byte-view backing",
                    )));
                }
                StorageShape::AtomicCell(_)
                | StorageShape::ByteSequence(_)
                | StorageShape::PrimitiveScalar { .. } => {}
            }
        }
        Ok(None)
    }

    /// Whether zero-initializing `value_type` must construct fields/elements
    /// explicitly so each qualified value carries checked issuer evidence and
    /// domain predicate arrival obligations instead of using an opaque
    /// `EstablishZeroedStructural` operation.
    pub(in crate::read) fn zero_needs_field_construction(
        &self,
        id: MachineId,
        value_type: ValueType,
    ) -> Checked<bool> {
        use crate::source_state::domain::DomainIssuance;
        let mut pending = vec![(value_type, false)];
        let mut visited: Vec<(StructuralTypeId, bool)> = Vec::new();
        while let Some((value_type, contained)) = pending.pop() {
            let plain = value_type
                .qualified(Qualification::NONE)
                .unwrap_or(value_type);
            for domain in value_type.qualification().domains.members() {
                let definition = self.domain_theory(id, domain)?;
                let restricted_issuance =
                    !matches!(definition.issuance(), DomainIssuance::Unrestricted);
                let has_prerequisites = self.declared_domains.iter().any(|row| {
                    row.instance == domain
                        && row.carrier.erased() == plain.erased()
                        && !row.required_memberships.is_empty()
                });
                if restricted_issuance || has_prerequisites {
                    return Ok(true);
                }
                if !contained && (has_predicates(definition) || value_type.scalar().is_some()) {
                    return Ok(true);
                }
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
                | StorageShape::AtomicCell(_)
                | StorageShape::ByteSequence(_)
                | StorageShape::PrimitiveScalar { .. } => {}
            }
        }
        Ok(false)
    }
}

/// Whether membership in the domain is more than its name: it states
/// predicates of its own.
pub(crate) fn has_predicates(definition: &crate::source_state::domain::DomainDefinition) -> bool {
    definition.predicate_presence != language_core::DomainPredicatePresence::Absent
        || !definition.facts.is_empty()
}
