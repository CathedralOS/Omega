// Unit tests for word-policy arithmetic identities, `schema_referent`, `schema_carrier_region_count`, and schema-region gating.

use super::*;

#[test]
fn word_policy_identity_checks_operand_carriers_and_operation() {
    fn accepts(identity: &str) -> bool {
        let mut reader = framing::Reader::new(identity);
        index::expression(&mut reader, &mut DeclarationIdentitySyntax::default()).is_ok()
            && reader.finish().is_ok()
    }
    let addition = "add(domain(Wrapping),type(i8),type(i8),integer(127),integer(1))";
    assert!(accepts(addition));
    assert!(accepts(&addition.replace("Wrapping", "Trapping")));
    assert!(accepts(&addition.replace("Wrapping", "Saturating")));
    assert!(accepts(
        "shift-left(domain(Wrapping),type(i8),type(u16),integer(1),integer(2))"
    ));
    for invalid in [
        addition.replace("Wrapping", "Exact"),
        addition.replace("Wrapping", "unknown"),
        addition.replacen("type(i8)", "type(u8)", 1),
        addition.replacen("type(i8)", "type(i16)", 1),
        addition.replace("i8", "i08"),
        addition.replacen("type(i8),", "", 1),
        addition.replace("add(", "equal("),
        addition.replace("add(", "bitwise-and("),
    ] {
        assert!(!accepts(&invalid), "{invalid}");
    }
}

#[test]
fn selected_carrier_reopens_only_the_declared_region_nodes() {
    use encoding::{atom, bare, compound};
    use vocabulary::{Label, NameForm, OwnerForm, TypeForm};
    let name = |nominal_path| {
        atom(
            Label::Name,
            &compound(
                NameForm::Nominal,
                [bare(OwnerForm::Toolchain), atom(Label::Path, nominal_path)],
            ),
        )
    };
    let packet = compound(TypeForm::Generic, [name("Packet"), schema_region(2)]);
    let bare_packet = compound(TypeForm::Named, [name("Packet")]);
    let declared = compound(
        TypeForm::MutableReference,
        [packet.clone(), schema_region(1)],
    );
    assert_eq!(
        schema_referent(&declared, TypeForm::MutableReference, 1),
        Some(packet.as_str())
    );
    assert_eq!(schema_referent(&declared, TypeForm::Reference, 1), None);
    assert_eq!(
        schema_referent(&declared, TypeForm::MutableReference, 2),
        None
    );
    assert_eq!(
        schema_referent(&format!("{declared})"), TypeForm::MutableReference, 1),
        None
    );
    assert!(!is_runtime_value_carrier("runtime-value-carrier("));
    let carrier = compound(TypeForm::MutableReference, [bare_packet.clone()]);
    assert_eq!(
        schema_carrier_region_count(&declared, &carrier, Some(1)),
        Some(2)
    );
    assert_eq!(
        schema_carrier_region_count(&declared, &carrier, Some(2)),
        None
    );
    for changed in [
        declared.replace("ordinal(2)", "ordinal(1)"),
        declared.replace("owner(schema)", "owner(local)"),
        declared.replace("Packet", "Other"),
        declared.replace("ref-mut", "ref"),
    ] {
        assert_eq!(
            schema_carrier_region_count(&changed, &carrier, Some(1)),
            None
        );
    }
    let with_type = compound(
        TypeForm::Generic,
        [name("View"), schema_region(4), bare_packet.clone()],
    );
    let erased = compound(TypeForm::Generic, [name("View"), bare_packet]);
    assert_eq!(
        schema_carrier_region_count(&with_type, &erased, None),
        Some(1)
    );
    assert_eq!(
        schema_carrier_region_count(&with_type, &erased.replace("Packet", "Other"), None),
        None
    );
}

#[test]
fn schema_regions_describe_binders_without_admitting_value_regions() {
    #[derive(Default)]
    struct Schema(Vec<u32>);
    impl TypeIdentityPackageOwnerVisitor for Schema {
        fn enter(&mut self) -> Result {
            Ok(())
        }
        fn leave(&mut self) {}
        fn reserve(&mut self, _: usize) -> Result {
            Ok(())
        }
        fn package_owner(&mut self, _: [u8; 32]) -> Result {
            Ok(())
        }
        fn embedded_name(&mut self, _: &str) -> Result {
            Ok(())
        }
        fn schema_region(&mut self, ordinal: u32) -> Result {
            self.0.push(ordinal);
            Ok(())
        }
    }
    let identity = "ref-mut(ref(compiler-type(atom(i64)),region(owner(schema),ordinal(1))),region(owner(schema),ordinal(0)))";
    assert!(
        malformed_identity_offset(identity).is_some(),
        "ordinary portable identities still refuse signature regions"
    );
    let mut schema = Schema::default();
    visit_type_identity_package_owners(identity, &mut schema).unwrap();
    assert_eq!(schema.0, vec![1, 0]);
    for invalid in [
        identity.replace("ordinal(1)", "ordinal(01)"),
        identity.replace("owner(schema)", "owner(42:1)"),
        identity.replace("ordinal(1)", "ordinal(4294967296)"),
    ] {
        assert!(visit_type_identity_package_owners(&invalid, &mut Schema::default()).is_err());
    }
}
