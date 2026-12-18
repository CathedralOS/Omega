// Crate-level unit tests for `application_identity` type-application and
// compiler-type identity round trips, plus submodule test harnesses.
#[test]
fn related_carriers_compare_the_whole_application_not_their_outer_name() {
    use crate::type_identity::{
        encoding::{atom, compound},
        named_application_arguments,
        vocabulary::{Label, TypeForm},
    };
    let application = |family: &str, args: &[&str]| {
        compound(
            TypeForm::Generic,
            std::iter::once(atom(Label::Name, family))
                .chain(args.iter().map(|argument| argument.to_string())),
        )
    };
    let fixed = application(
        "Ready",
        &["compiler-type(atom(u8))", "compiler-type(atom(u16))"],
    );
    let stopped = application(
        "Parked",
        &["compiler-type(atom(u8))", "compiler-type(atom(u16))"],
    );
    let other = application(
        "Parked",
        &["compiler-type(atom(u8))", "compiler-type(atom(u32))"],
    );
    let arguments = named_application_arguments(&fixed, "Ready")
        .unwrap()
        .unwrap();
    assert_eq!(
        named_application_arguments(&stopped, "Parked"),
        Ok(Some(arguments))
    );
    assert_ne!(
        named_application_arguments(&other, "Parked"),
        Ok(Some(arguments))
    );
    assert_eq!(named_application_arguments(&fixed, "Parked"), Ok(None));
    assert!(
        named_application_arguments(
            "generic(name(Ready),compiler-type(atom(u8)),broken)",
            "Ready"
        )
        .is_err()
    );
}

#[test]
fn compiler_type_identity_round_trips_plain_and_escaped_atoms() {
    use crate::type_identity::{
        compiler_type_atom, compiler_type_identity, compiler_type_name,
        encoding::{atom, compound},
        vocabulary::{Label, NameForm, TypeForm},
    };
    for sample in ["u64", "bool", "a(b),c\\d", "((,))\\\\"] {
        let expected_name = compound(NameForm::CompilerType, [atom(Label::Atom, sample)]);
        assert_eq!(compiler_type_name(sample), expected_name);
        let expected_identity = compound(TypeForm::Named, [atom(Label::Name, &expected_name)]);
        let actual_identity = compiler_type_identity(sample);
        assert_eq!(actual_identity, expected_identity);
        assert_eq!(
            compiler_type_atom(&actual_identity).as_deref(),
            Some(sample)
        );
    }
}

mod array_extent_identity;

mod type_identity;

mod type_identity_vocabulary;
