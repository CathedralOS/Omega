// Unit tests for `exact_type_describes` toolchain-source owner projection.

use super::*;
use encoding::{atom, bare, byte_atom, compound};
use vocabulary::{Label, NameForm, OwnerForm, TypeForm};

#[test]
fn exact_source_owners_preserve_the_complete_declared_type() {
    let nominal = |owner, path| compound(NameForm::Nominal, [owner, atom(Label::Path, path)]);
    let named = |owner, path| compound(TypeForm::Named, [atom(Label::Name, &nominal(owner, path))]);
    let declared = named(bare(OwnerForm::Toolchain), "Decision");
    let actual = named(byte_atom(OwnerForm::ToolchainSource, &[1; 32]), "Decision");
    assert!(exact_type_describes(&declared, &actual));
    assert!(exact_type_describes(&actual, &actual));
    assert!(!exact_type_describes(&declared, &declared));
    assert!(!exact_type_describes(
        &declared.replace("Decision", "Other"),
        &actual
    ));
    assert!(!exact_type_describes(
        &compiler_type_identity("u8"),
        &actual
    ));

    let record = |key, ty| {
        compound(
            TypeForm::Generic,
            [
                atom(
                    Label::Name,
                    &nominal(byte_atom(OwnerForm::Package, &[key; 32]), "ReplyBatch"),
                ),
                compound(TypeForm::Slice, [ty]),
            ],
        )
    };
    assert!(exact_type_describes(
        &record(2, declared.clone()),
        &record(2, actual.clone())
    ));
    assert!(!exact_type_describes(
        &record(3, declared),
        &record(2, actual)
    ));
}
