// Splices the shared `Optimization` catalog and `Optimizations::enable`
// machine into the toolchain Build prelude.

use optimization_selections::Optimization;

pub(super) fn module_source() -> String {
    let mut text = enable_machine();
    text.push_str(include_str!("modules/optimizations.omg"));
    text
}

// @Volatile: Case names and `Optimization::ALL` slot order must stay in sync
// with `bootstrap/omega/compiler/packages/build/optimizations.epsilon`
// (verified by `tests::seed_build_selection_tags_and_issuer_match_the_installed_prelude`).
// Storing `selected` as one array indexed by `Optimization::ALL` avoids
// checking one struct field and one nested writer machine per optimization on
// every compile.
pub(super) fn declarations() -> String {
    let mut text = String::from("public data Optimization {\n");
    for optimization in Optimization::ALL {
        text.push_str(&format!("    case {};\n", optimization.build_case_name()));
    }
    text.push_str(&format!(
        "}}\npublic data Optimizations {{\n    human_report: u8;\n    selected: [u8; {}];\n}}\n",
        Optimization::ALL.len()
    ));
    text
}

// `enable` writes `1u8` (explicitly enabled) and `disable` / `disable_all`
// write `2u8` (explicitly disabled); zero-initialized slots (`0u8`) inherit
// each rule's default (`Optimization::is_default_enabled`).
fn enable_machine() -> String {
    let count = Optimization::ALL.len();
    let mut text = format!(
        "machine optimization_selection_slot(optimization: Optimization) -> u64\nensures result < {count}u64\n{{\n    transition optimization {{\n"
    );
    for (slot, optimization) in Optimization::ALL.into_iter().enumerate() {
        text.push_str(&format!(
            "        Optimization::{} -> {slot}u64,\n",
            optimization.build_case_name()
        ));
    }
    let disabled = vec!["2u8"; count].join(", ");
    text.push_str(&format!(
        "    }}\n}}\npublic machine enable(optimizations: @mutable Optimizations, optimization: Optimization) {{\n    let slot: u64 = optimization_selection_slot(optimization);\n    optimizations.selected[slot] = 1u8;\n}}\npublic machine disable(optimizations: @mutable Optimizations, optimization: Optimization) {{\n    let slot: u64 = optimization_selection_slot(optimization);\n    optimizations.selected[slot] = 2u8;\n}}\npublic machine disable_all(optimizations: @mutable Optimizations) {{\n    optimizations.selected = [{disabled}];\n}}\n"
    ));
    text
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn seed_build_selection_tags_and_issuer_match_the_installed_prelude() {
        let implementation = include_str!(
            "../../../../../../../bootstrap/omega/compiler/packages/build/optimizations.epsilon"
        );
        let catalog: Vec<_> = implementation
            .lines()
            .filter_map(|line| {
                let (tag, case) = line.trim().split_once(" -> candidate(tag, \"")?;
                Some((
                    tag.parse::<u8>().unwrap(),
                    case.strip_suffix("\")").unwrap(),
                ))
            })
            .collect();
        assert_eq!(catalog.len(), Optimization::ALL.len());
        for ((tag, case), optimization) in catalog.iter().zip(Optimization::ALL) {
            assert_eq!(*case, optimization.build_case_name());
            assert_eq!(*tag, optimization as u8);
        }

        let installed = super::super::build_prelude();
        let modules: Vec<_> = installed
            .modules
            .iter()
            .filter(|(namespace, _)| *namespace == "Optimizations")
            .collect();
        let [(_, module)] = modules.as_slice() else {
            panic!("expected one toolchain Optimizations module");
        };
        let enable = "public machine enable(optimizations: @mutable Optimizations, optimization: Optimization) {\n    let slot: u64 = optimization_selection_slot(optimization);\n    optimizations.selected[slot] = 1u8;\n}\n";
        let disable = "public machine disable(optimizations: @mutable Optimizations, optimization: Optimization) {\n    let slot: u64 = optimization_selection_slot(optimization);\n    optimizations.selected[slot] = 2u8;\n}\n";
        assert_eq!(module.matches(enable).count(), 1);
        assert_eq!(module.matches(disable).count(), 1);
        assert_eq!(
            module
                .matches("public machine disable_all(optimizations: @mutable Optimizations) {\n")
                .count(),
            1
        );
        for (slot, (_, case)) in catalog.iter().enumerate() {
            assert_eq!(
                module
                    .matches(&format!("        Optimization::{case} -> {slot}u64,\n"))
                    .count(),
                1
            );
        }
    }
}
