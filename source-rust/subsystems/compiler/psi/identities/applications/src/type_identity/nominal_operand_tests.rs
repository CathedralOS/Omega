// Unit tests for `named_application_operands` and `declared_application_operands` boundary and region handling.

use super::*;

#[test]
fn declared_operands_preserve_the_region_and_the_whole_worker_selection() {
    use encoding::{CoordinateTag, atom, bare, compound};
    use vocabulary::{IndexForm, Label, NameForm, OwnerForm, TypeForm};
    let nominal = |path: &str| {
        compound(
            NameForm::Nominal,
            [bare(OwnerForm::Toolchain), atom(Label::Path, path)],
        )
    };
    let callable = compound(
        CoordinateTag::NamedCallable,
        [
            atom(CoordinateTag::Path, &nominal("worker")),
            atom(CoordinateTag::Parameters, ""),
            atom(CoordinateTag::ResultDispatch, ""),
        ],
    );
    let worker = compound(
        IndexForm::StaticApplication,
        [
            atom(IndexForm::ConstName, &nominal("worker")),
            atom(IndexForm::ConstName, &nominal("worker::entry")),
            atom(IndexForm::ConstName, &callable),
        ],
    );
    let family = nominal("ReadyActivation");
    let region = schema_region(0);
    let signature = compound(
        TypeForm::Generic,
        [atom(Label::Name, &family), region.clone(), worker.clone()],
    );
    assert_eq!(
        declared_application_operands(&signature, &family),
        Ok(Some(vec![region.as_str(), worker.as_str()]))
    );
    assert!(named_application_operands(&signature, &family).is_err());
    assert!(
        declared_application_operands(&signature.replace("owner(schema)", "owner(local)"), &family)
            .is_err()
    );
}

#[test]
fn nested_operands_keep_their_boundaries_and_order() {
    let family = compiler_type_name("Family");
    let generic = |args: &[String]| {
        encoding::compound(
            vocabulary::TypeForm::Generic,
            std::iter::once(encoding::atom(vocabulary::Label::Name, &family))
                .chain(args.iter().cloned()),
        )
    };
    let byte = compiler_type_identity("u8");
    let word = compiler_type_identity("u32");
    let inside = generic(&[byte.clone(), word.clone()]);
    let outer = generic(&[inside.clone(), word.clone(), byte.clone()]);
    assert_eq!(
        named_application_operands(&outer, &family),
        Ok(Some(vec![inside.as_str(), word.as_str(), byte.as_str()]))
    );
    assert_eq!(
        named_application_operands(&outer, &compiler_type_name("Other")),
        Ok(None)
    );
    assert!(named_application_operands(&outer[..outer.len() - 1], &family).is_err());
}
