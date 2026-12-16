// Splices the shared `Optimization` catalog into the toolchain Build prelude.
//
// Optimization counters increment with `+|` so synthesized increments are
// obligation-free, clamp at `u8::MAX` instead of wrapping a report count back
// to zero, and emit no `crashes Trap` bucket. Storing `selected` as a single
// array indexed in `Optimization::ALL` order avoids checking one field and one
// nested writer machine per optimization on every compile.

use optimization_selections::Optimization;

pub(super) fn module_source() -> String {
    let mut text = enable_machine();
    text.push_str(include_str!("modules/optimizations.omg"));
    text
}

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

fn enable_machine() -> String {
    let count = Optimization::ALL.len();
    let mut text = format!(
        "machine optimization_selection_slot(optimization: Optimization) -> u64\nensures result < {count}u64\n{{\n    match optimization {{\n"
    );
    for (slot, optimization) in Optimization::ALL.into_iter().enumerate() {
        text.push_str(&format!(
            "        Optimization::{} -> {slot}u64,\n",
            optimization.build_case_name()
        ));
    }
    text.push_str(
        "    }\n}\npublic machine enable(optimizations: @mutable Optimizations, optimization: Optimization) {\n    let slot: u64 = optimization_selection_slot(optimization);\n    optimizations.selected[slot] = optimizations.selected[slot] +| 1u8;\n}\n",
    );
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
        let enable = "public machine enable(optimizations: @mutable Optimizations, optimization: Optimization) {\n    let slot: u64 = optimization_selection_slot(optimization);\n    optimizations.selected[slot] = optimizations.selected[slot] +| 1u8;\n}\n";
        assert_eq!(module.matches(enable).count(), 1);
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
