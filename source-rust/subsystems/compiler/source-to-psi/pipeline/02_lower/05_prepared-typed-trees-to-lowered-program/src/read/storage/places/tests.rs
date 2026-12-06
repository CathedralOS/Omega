use super::*;
use crate::source_state::data::{DataField, DataProperties, DataVariant};
use arena::{Handle, HandleSpan};

fn machine() -> MachineId {
    MachineId::new(1).unwrap()
}

#[test]
fn copy_permission_does_not_hide_an_owned_nested_record() {
    let mut records = arena::IdTable::default();
    let owned = records.push(RecordType {
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        cleanup: None,
        identity: "Owned".into(),
        shape: crate::StorageShape::Record(Vec::new()),
        requires: Vec::new(),
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
    });
    assert!(!copy_field_is_unrestricted(
        ValueType::record(owned),
        &records
    ));
    records.get_mut(owned).unwrap().multiplicity =
        terminal_psi::StructuralMultiplicity::Unrestricted;
    assert!(copy_field_is_unrestricted(
        ValueType::record(owned),
        &records
    ));
    assert!(!copy_field_is_unrestricted(
        ValueType::record(StructuralTypeId::new(2).unwrap()),
        &records,
    ));
}

/// `data P [copy] { x: ...; }` as the typed trees hold a plain record.
fn plain() -> (DataDefinition, Vec<DataMember>) {
    let data = DataDefinition {
        properties: DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
        },
        ..DataDefinition::default()
    };
    (data, vec![DataMember::Field(DataField::default())])
}

fn detail(data: &DataDefinition, members: &[DataMember]) -> String {
    let refusal = record_shape(machine(), data, None, members).unwrap_err();
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Unsupported
    );
    refusal.detail
}

/// A plain `[copy]` record is served; each declaration feature outside
/// this slice is refused under its own name.
#[test]
fn each_data_declaration_outside_the_slice_is_refused_by_name() {
    let (data, members) = plain();
    assert_eq!(record_shape(machine(), &data, None, &members), Ok(()));
    let mut affine = data.clone();
    affine.properties.multiplicity = language_core::Multiplicity::Affine;
    assert_eq!(record_shape(machine(), &affine, None, &members), Ok(()));
    // Lifetime parameters select nothing a value is made of, so the
    // shape is served with them; a type parameter beside them is not.
    let mut borrowing = data.clone();
    borrowing.lifetime_parameters = vec![Identifier::generated("buffer")];
    assert_eq!(record_shape(machine(), &borrowing, None, &members), Ok(()));
    borrowing.type_parameters = HandleSpan::from_parts(Handle::from_parts(1, 1), 1);
    assert_eq!(detail(&borrowing, &members), "type generic data");
    // A declaration-level `requires` is no longer refused here: its
    // clauses are read by the clause reader. Unspecialized generic data stays
    // unsupported, while spec-forbidden shapes reject as violations.
    let (mut generic, generic_members) = plain();
    generic.type_parameters = HandleSpan::from_parts(Handle::from_parts(1, 1), 1);
    assert_eq!(detail(&generic, &generic_members), "type generic data");

    let violations: [(&str, fn(&mut DataDefinition, &mut Vec<DataMember>)); 3] = [
        ("data body cannot mix fields and cases", |_, members| {
            members.push(DataMember::Variant(DataVariant::default()));
        }),
        (
            "individual cases cannot declare a requires clause",
            |_, members| {
                *members = vec![DataMember::Variant(DataVariant {
                    requires_facts: HandleSpan::from_parts(Handle::from_parts(1, 1), 1),
                    ..DataVariant::default()
                })];
            },
        ),
        (
            "opaque boundary data cannot declare default-domain requires predicates",
            |data, members| {
                data.supply_mode = language_core::DataSupplyMode::BoundaryOpaque;
                data.requires_facts = HandleSpan::from_parts(Handle::from_parts(1, 1), 1);
                members.clear();
            },
        ),
    ];
    for (expected, change) in violations {
        let (mut data, mut members) = plain();
        change(&mut data, &mut members);
        let refusal = record_shape(machine(), &data, None, &members).unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Violation
        );
        assert_eq!(refusal.detail, expected);
    }
    let (mut opaque_with_members, members) = plain();
    opaque_with_members.supply_mode = language_core::DataSupplyMode::BoundaryOpaque;
    let opaque_refusal = record_shape(machine(), &opaque_with_members, None, &members).unwrap_err();
    assert_eq!(
        opaque_refusal.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(opaque_refusal.detail, "opaque data with declared members");
    // Retired identities reserve schema numbers without runtime storage.
    let (mut retired_record, members) = plain();
    retired_record.retired_identities = vec![2];
    assert_eq!(
        record_shape(machine(), &retired_record, None, &members),
        Ok(())
    );
    let retired_sum = vec![DataMember::Variant(DataVariant {
        retired_payload_identities: vec![2],
        ..DataVariant::default()
    })];
    assert_eq!(record_shape(machine(), &data, None, &retired_sum), Ok(()));
    // Data with no member at all is a record with an empty roster.
    let (data, _) = plain();
    assert_eq!(record_shape(machine(), &data, None, &[]), Ok(()));
    let mut opaque = data.clone();
    opaque.supply_mode = language_core::DataSupplyMode::BoundaryOpaque;
    assert_eq!(record_shape(machine(), &opaque, None, &[]), Ok(()));
    // A sum alone, with or without payload, is served.
    let sum = vec![
        DataMember::Variant(DataVariant::default()),
        DataMember::Variant(DataVariant::default()),
    ];
    assert_eq!(record_shape(machine(), &data, None, &sum), Ok(()));
    // An erased field is a member with no storage, so its shape is
    // served; `declared_erased` reads what it holds.
    let (data, mut members) = plain();
    members.push(DataMember::Field(DataField {
        relevance: language_core::BindingRelevance::Erased,
        ..DataField::default()
    }));
    assert_eq!(record_shape(machine(), &data, None, &members), Ok(()));
}

fn tags(tags: &[&str]) -> Vec<Identifier> {
    tags.iter().copied().map(Identifier::generated).collect()
}

/// `data Pair<'a, 'b>` is served; a binder repeated is rejected
/// (lifetimes.md: "Duplicate binders and undeclared tags reject"), and
/// one the typed trees hold without a tag is refused.
#[test]
fn a_data_declaration_states_each_lifetime_binder_once() {
    let nowhere = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
    assert_eq!(lifetime_binders(machine(), &[], nowhere), Ok(()));
    assert_eq!(
        lifetime_binders(machine(), &tags(&["a", "b"]), nowhere),
        Ok(())
    );
    let repeated = lifetime_binders(machine(), &tags(&["a", "b", "a"]), nowhere).unwrap_err();
    assert_eq!(
        repeated.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(repeated.source_span, None);
    assert_eq!(
        repeated.detail,
        "this declaration states the lifetime `'a` twice: duplicate lifetime binders reject"
    );
    let untagged = lifetime_binders(machine(), &[Identifier::default()], nowhere).unwrap_err();
    assert_eq!(
        untagged.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(untagged.detail, "lifetime parameter without a tag");
}

/// `Inner<'a>` is served where the owner of its occurrence declares
/// `'a` and `Inner` declares one lifetime. Too few or too many
/// arguments are refused, and an argument the owner does not declare is
/// rejected; a machine is read under no owner, so there a lifetime the
/// typed trees did not resolve is undeclared. A lifetime they did resolve must be
/// the parameter the argument names, whatever the owner declares.
#[test]
fn a_lifetime_application_matches_its_declaration_and_its_owner() {
    use RetainedLifetime::{Open, Resolved};
    let refusal =
        |declared: usize, arguments: &[&str], retained: &[RetainedLifetime<'_>], owner: &[&str]| {
            lifetime_application(machine(), declared, &tags(arguments), retained, |tag| {
                owner.contains(&tag)
            })
            .map_err(|refusal| (refusal.reason, refusal.detail))
        };
    assert_eq!(refusal(1, &["a"], &[], &["a"]), Ok(()));
    assert_eq!(refusal(1, &["b"], &[], &["a", "b"]), Ok(()));
    assert_eq!(refusal(2, &["a", "a"], &[Open, Open], &["a"]), Ok(()));
    assert_eq!(refusal(0, &[], &[], &[]), Ok(()));
    let arity = Err((
        terminal_check_tables::RefusalReason::Violation,
        "lifetime argument count differs from the data declaration's".into(),
    ));
    assert_eq!(refusal(1, &[], &[], &["a"]), arity);
    assert_eq!(refusal(1, &["a", "a"], &[], &["a"]), arity);
    assert_eq!(refusal(0, &["a"], &[], &["a"]), arity);
    let foreign_lifetime = Err((
        terminal_check_tables::RefusalReason::ForeignIdentity,
        "lifetime argument its owner does not declare".into(),
    ));
    // An authored tag the owner does not declare is the program's error.
    assert_eq!(
        refusal(1, &["b"], &[], &["a"]),
        Err((
            terminal_check_tables::RefusalReason::Violation,
            undeclared_lifetime_rule("b"),
        ))
    );
    assert_eq!(
        refusal(1, &["a"], &[], &[]),
        Err((
            terminal_check_tables::RefusalReason::Violation,
            undeclared_lifetime_rule("a"),
        ))
    );
    assert_eq!(refusal(1, &[""], &[], &[""]), foreign_lifetime);
    // What the typed trees resolved decides, not the owner's tags.
    assert_eq!(refusal(1, &["a"], &[Resolved(Some("a"))], &[]), Ok(()));
    assert_eq!(
        refusal(1, &["a"], &[Resolved(Some("b"))], &["a"]),
        foreign_lifetime
    );
    assert_eq!(
        refusal(1, &["a"], &[Resolved(None)], &["a"]),
        foreign_lifetime
    );
    assert_eq!(refusal(2, &["a", "a"], &[Open], &["a"]), foreign_lifetime);
}

#[test]
fn non_case_patterns_reject_outcome_proof_selectors_as_violations() {
    use crate::source_state::TypedTrees;
    use crate::source_state::statement::OutcomeProofSelector;
    use terminal_check_tables::RefusalReason;

    let mut typed = TypedTrees::default();
    let selectors = typed
        .expression_table
        .insert_match_proof_selectors([OutcomeProofSelector {
            output_field: Identifier::generated("selected"),
            binding: Identifier::generated("local"),
        }]);
    let pattern = TableDestructurePattern {
        proof_selectors: selectors,
        ..TableDestructurePattern::default()
    };
    let origin = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
    let mut program = Program::new(&typed, false);
    let row = program.push_record_row(
        RecordType {
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: "Plain".into(),
            shape: StorageShape::Record(Vec::new()),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        },
        RecordSource::default(),
    );
    let opened = program
        .opened(machine(), Some(ValueType::record(row)), Access::Read)
        .unwrap()
        .unwrap();
    let record_refusal = program
        .check_record_pattern(machine(), opened, &pattern, origin)
        .unwrap_err();
    assert_eq!(record_refusal.reason, RefusalReason::Violation);
    assert!(record_refusal.detail.contains("outcome proof selectors"));

    let scalar_refusal = program
        .scalar_domain_arm(
            machine(),
            &[],
            Some(ValueType::plain(ScalarType::Boolean)),
            &pattern,
            origin,
        )
        .unwrap_err();
    assert_eq!(scalar_refusal.reason, RefusalReason::Violation);
    assert!(scalar_refusal.detail.contains("outcome proof selectors"));
}
