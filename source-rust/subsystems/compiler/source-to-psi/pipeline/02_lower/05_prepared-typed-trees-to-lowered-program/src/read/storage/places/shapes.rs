#![deny(clippy::wildcard_enum_match_arm)]

use super::members::{foreign, reject_unpositioned};
use super::*;

/// Whether the rows of a record pattern name each declared field at most
/// once, and all of them unless the pattern ends in `..` (`waives_rest`).
/// Coverage is read from the rows' field symbols and the record's own; no
/// spelling is compared.
pub(super) fn record_roster_coverage(
    id: MachineId,
    fields: &[SymbolHandle],
    roster: &[crate::source_state::expression::TableMatchField],
    waives_rest: bool,
) -> Checked<()> {
    if fields.is_empty() && roster.is_empty() {
        return Ok(());
    }
    let mut declared = fields.to_vec();
    if declared.len() > 1 {
        declared.sort_unstable_by_key(|field| (field.generation(), field.arena_index()));
        if declared.windows(2).any(|fields| fields[0] == fields[1]) {
            return Err(foreign(
                id,
                "record pattern over ambiguous field declarations",
            ));
        }
    }
    if roster.is_empty() {
        if !waives_rest && !declared.is_empty() {
            return Err(reject_unpositioned(id, "record pattern that omits a field"));
        }
        return Ok(());
    }
    let mut used = vec![false; declared.len()];
    for row in roster {
        let field = row.field_symbol;
        let position = field
            .is_valid()
            .then(|| {
                declared
                    .binary_search_by_key(&(field.generation(), field.arena_index()), |candidate| {
                        (candidate.generation(), candidate.arena_index())
                    })
                    .ok()
            })
            .flatten()
            .ok_or_else(|| foreign(id, "record pattern field without a symbol"))?;
        if std::mem::replace(&mut used[position], true) {
            return Err(reject_unpositioned(id, "record pattern repeats a field"));
        }
    }
    if !waives_rest && used.iter().any(|used| !used) {
        return Err(reject_unpositioned(id, "record pattern that omits a field"));
    }
    Ok(())
}

/// Whether a field or payload field is `[erased]`.
pub(super) fn is_erased(field: &DataField) -> bool {
    field.relevance == language_core::BindingRelevance::Erased
}

/// Whether a data declaration is a plain record or a plain sum this slice
/// serves. Each feature outside it is refused by name, never ignored.
#[cfg(test)]
pub(super) fn record_shape(
    id: MachineId,
    data: &DataDefinition,
    application: Option<&crate::source_state::SourceTypeApplication>,
    members: &[DataMember],
) -> Checked<()> {
    record_shape_for(
        id,
        data,
        application,
        crate::read::storage_metadata::TypePurpose::Value,
        members.into(),
    )
}

pub(super) fn record_shape_for(
    id: MachineId,
    data: &DataDefinition,
    application: Option<&crate::source_state::SourceTypeApplication>,
    _purpose: crate::read::storage_metadata::TypePurpose,
    members: arena::RootRows<'_, DataMember>,
) -> Checked<()> {
    let unserved = |what| Err(refuse_at(id, Unserved::Type(what)));
    if data.supply_mode == language_core::DataSupplyMode::BoundaryOpaque {
        if !members.is_empty() {
            return Err(reject_unpositioned(id, "opaque data with declared members"));
        }
        if !data.requires_facts.is_empty() {
            return Err(reject_unpositioned(
                id,
                "opaque boundary data cannot declare default-domain requires predicates",
            ));
        }
    }
    // Lifetime parameters are not generic data: they are erased regions that
    // select no type, field or layout (`lifetime_binders`).
    if !data.type_parameters.is_empty()
        || (data.generic_instance.is_some() || !data.conformance_bounds.is_empty())
            && application.is_none()
    {
        return unserved("generic data");
    }
    if data.quotient.is_some() {
        return unserved("quotient data");
    }
    // Multiplicity describes the carrier. The ordinary ownership walk emits
    // claim transport; Psi 06 independently reconstructs whether it is valid.
    // `zero_gated` is not read: whether the zero value satisfies the
    // declaration's `requires` is this route's own proof question, asked
    // where a local of the type is declared without an initializer.
    // Retired identities (`retired #N`) reserve schema numbers without
    // occupying runtime storage or introducing fields.
    //
    // Data with no member is a record whose roster is empty (`data Token
    // {}`): a value of it is established, copied or moved, passed and
    // dropped like any other record, and holds nothing to read.
    // An `[erased]` field is a member with no storage (`declared_erased`).
    let mut fields = false;
    let mut cases = false;
    for member in members {
        match member {
            DataMember::Variant(variant) => {
                cases = true;
                if !variant.requires_facts.is_empty() {
                    return Err(reject_unpositioned(
                        id,
                        "individual cases cannot declare a requires clause",
                    ));
                }
            }
            DataMember::Field(_) => fields = true,
        }
    }
    // `data_and_literals.md`: "The compiler rejects any data body that mixes
    // fields and cases."
    if fields && cases {
        return Err(reject_unpositioned(
            id,
            "data body cannot mix fields and cases",
        ));
    }
    Ok(())
}

/// A fresh literal takes its destination's regions when its carrier and
/// qualification agree. Its fields still have to form at those regions.
/// Without a matching destination, use the literal's own type.
pub(in crate::read) fn literal_value_type(
    written: ValueType,
    expected: Option<ValueType>,
) -> ValueType {
    expected
        .filter(|destination| destination.erased() == written.erased())
        .unwrap_or(written)
}

/// `value_type` at `regions`, when it is a record type; a record row is the
/// same whatever regions a value of it holds (`regions`).
pub(in crate::read) fn with_regions(
    value_type: ValueType,
    regions: crate::body::Regions,
) -> ValueType {
    match value_type {
        ValueType::Record(record, qualification, _) => {
            ValueType::Record(record, qualification, regions)
        }
        other @ (ValueType::Scalar(..) | ValueType::Rigid(_)) => other,
    }
}

/// The lifetime binders of a data declaration, `data Message<'buffer>`.
///
/// A lifetime parameter selects nothing a value is made of.
/// `wiki/spec/language/lifetimes.md`: "Lifetime arguments are erased regions,
/// separate from runtime generic arity, layout and monomorphization." So a
/// declaration with lifetime parameters is one record row, whatever
/// lifetimes a use applies it at, and is read like plain data. The same
/// sentence goes on: "Erasure does not remove semantic lifetime relations or
/// loan obligations." Those are kept in the value type instead: the regions
/// a value is at (`regions`), which its stored views' types are read at.
///
/// What is checked is the declaration itself: "Duplicate binders and
/// undeclared tags reject." The typed trees name a lifetime parameter by its
/// declaration and position, found from its tag
/// (`crate::source_state::type_identity::lifetime_parameter_identity`), so two
/// binders with one tag would be one parameter to every lookup. A use that
/// names an undeclared tag is rejected where its type is read
/// (`lifetime_application`, `reference_lifetime_declared`).
pub(in crate::read) fn lifetime_binders(
    id: MachineId,
    binders: &[Identifier],
    at: SourceOrigin,
) -> Checked<()> {
    for (position, binder) in binders.iter().enumerate() {
        if binder.as_str().is_empty() {
            return Err(foreign(id, "lifetime parameter without a tag"));
        }
        // Wrong in every program, not a form left unread: a rejection.
        if binders[..position]
            .iter()
            .any(|earlier| earlier.as_str() == binder.as_str())
        {
            return Err(crate::reject(
                id,
                at,
                format!(
                    "this declaration states the lifetime `'{}` twice: duplicate lifetime \
                     binders reject",
                    binder.as_str().trim_start_matches('\'')
                ),
            ));
        }
    }
    Ok(())
}

/// What the typed trees retained for one lifetime argument of a type
/// occurrence (`TypeReferenceTable::operand_lifetimes`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum RetainedLifetime<'t> {
    /// Nothing resolved: the argument is looked up in its owner.
    Open,
    /// The lifetime parameter this argument was resolved to, by the tag
    /// that parameter is declared with; `None` when the declaration it
    /// names no longer states such a parameter.
    Resolved(Option<&'t str>),
}

/// `Inner<'a>` where a type is read: the lifetime arguments a named data
/// application supplies, against the number of binders that data declares
/// and the owner of the lifetimes the application names. lifetimes.md:
/// "Named data applications supply lifetime arguments before
/// type/const/machine arguments. They must match the declaration's lifetime
/// arity and use binders declared in the lexical owner."
///
/// The owner is the typed trees' answer, not a scope rebuilt here:
/// `retained` is what they resolved for each argument of this occurrence,
/// empty when they resolved none, and `declares` is whether the occurrence's
/// owner (the declaration the typed trees retained for it, else the data
/// declaration whose member is being read) declares a tag. A literal's type
/// is such a retained occurrence: stage 03 gives `Inner { .. }` inside
/// `Outer { inner: .. }` the field's declared type `Inner<'a>` and retains
/// `Outer` as the owner of `'a`. The judgment is the one the current
/// checker makes in validation (`contains_operand_lifetime`), which is
/// being removed, so it is made here.
pub(in crate::read) fn lifetime_application(
    id: MachineId,
    declared: usize,
    arguments: &[Identifier],
    retained: &[RetainedLifetime<'_>],
    declares: impl Fn(&str) -> bool,
) -> Checked<()> {
    if arguments.len() != declared {
        return Err(reject_unpositioned(
            id,
            "lifetime argument count differs from the data declaration's",
        ));
    }
    if !retained.is_empty() && retained.len() != arguments.len() {
        return Err(foreign(id, "lifetime argument its owner does not declare"));
    }
    for (slot, argument) in arguments.iter().enumerate() {
        let tag = argument.as_str();
        if tag.is_empty() {
            return Err(foreign(id, "lifetime argument its owner does not declare"));
        }
        match retained.get(slot) {
            Some(RetainedLifetime::Resolved(parameter)) => {
                if *parameter != Some(tag) {
                    return Err(foreign(id, "lifetime argument its owner does not declare"));
                }
            }
            // An authored tag the owner has no binder for: the program is
            // wrong, as for a reference (`reference_lifetime_declared`).
            Some(RetainedLifetime::Open) | None => {
                if !declares(tag) {
                    return Err(crate::reject(
                        id,
                        SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                        undeclared_lifetime_rule(tag),
                    ));
                }
            }
        }
    }
    Ok(())
}

/// `@'a T` where a type is read: the tag a reference writes must be a binder
/// its owner declares. lifetimes.md: "Duplicate binders and undeclared tags
/// reject." A tag no binder of the owner answers is the author's error in
/// every program, so it is rejected here rather than left to the identity
/// reader beneath, which would only find the region unresolved and call the
/// reference's type unsupported.
///
/// `owner` is the occurrence's lifetime owner, as the readers pass it to the
/// type identity they compute next. A lifetime the typed trees resolved for
/// this occurrence (`operand_lifetimes`) is declared by construction; an
/// elided lifetime or an empty tag is judged by the readers as before.
pub(in crate::read) fn reference_lifetime_declared(
    typed: &crate::source_state::TypedTrees,
    id: MachineId,
    reference: crate::source_state::types::TypeReferenceHandle,
    owner: SymbolHandle,
) -> Checked<()> {
    let table = &typed.type_reference_table;
    let TypeReferenceNode::Reference {
        lifetime: Some(tag),
        ..
    } = table.type_reference(reference)
    else {
        return Ok(());
    };
    let resolved = table
        .operand_lifetimes(reference)
        .first()
        .is_some_and(|region| region.declaration.is_valid());
    if resolved
        || tag.as_str().is_empty()
        || !owner.is_valid()
        || crate::source_state::type_identity::lifetime_parameter_identity(
            typed,
            owner,
            tag.as_str(),
        )
        .is_some()
    {
        return Ok(());
    }
    Err(crate::reject(
        id,
        SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
        undeclared_lifetime_rule(tag.as_str()),
    ))
}

/// The rule an undeclared lifetime tag breaks, as a rejection states it.
pub(in crate::read) fn undeclared_lifetime_rule(tag: &str) -> String {
    format!(
        "this type names the lifetime `'{}`, which its declaration does not declare: \
         undeclared lifetime tags reject",
        tag.trim_start_matches('\'')
    )
}

// Copy permission must reach every nested value. Scalar fields alone do not
// grant it to their affine owner, and a missing record identity grants nothing.
pub(super) fn copy_field_is_unrestricted(
    field: ValueType,
    records: &arena::IdTable<StructuralTypeId, RecordType>,
) -> bool {
    match field {
        // A policy changes no payload: the integer copies as its carrier does.
        ValueType::Scalar(..) => true,
        ValueType::Record(record, _, _) => records
            .get(record)
            .is_some_and(|record| record.is_copyable()),
        ValueType::Rigid(_) => false,
    }
}
