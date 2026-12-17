use super::project;

const BUILD: &str = include_str!("../../fixtures/build_boundaries/run/declaration_scope/build.omg");
const PRODUCT: &str =
    include_str!("../../fixtures/build_boundaries/run/declaration_scope/main.omg");

#[test]
fn declaration_product_enforces_its_own_boundary_contracts() {
    let (before, after) = PRODUCT
        .split_once("Meter::read(1u64)")
        .expect("fixture call");
    // The same methods in Build have the opposite precondition.
    for call in ["Meter::read(1u64)", "Meter::read_typed::<u64>(1u64, 7u64)"] {
        for valid in [true, false] {
            let actual = if valid {
                call.to_owned()
            } else {
                call.replace("1u64", "0u64")
            };
            let source = format!("{before}{actual}{after}");
            let (accepted, report) = project::check(
                "declaration-boundaries",
                &[("build.omg", BUILD), ("main.omg", &source)],
                &[
                    "--emit-psi",
                    "checked.psi",
                    "--target",
                    "macos_arm64",
                    "build.omg",
                ],
            );
            assert_eq!(accepted, valid, "{actual}: {report}");
            if !valid {
                assert!(report.contains("cannot prove requires clause"), "{report}");
            }
        }
    }
}
