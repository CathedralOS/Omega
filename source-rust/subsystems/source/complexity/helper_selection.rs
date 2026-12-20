//! Resolve `--helper` against machines already present in the published Psi module.
//! Only a retained report needs to own its display path.

use semantic_vocabulary::MachineId;
use std::borrow::Cow;
use terminal_psi::{TerminalMachine, TerminalModule};

fn machine_path<'module>(
    module: &'module TerminalModule,
    machine: &TerminalMachine,
) -> Cow<'module, str> {
    machine
        .declaration
        .as_ref()
        .and_then(|declaration| module.identities.text(declaration.callable))
        .map(display_identity)
        .unwrap_or_default()
}

// A partial identity can look like another machine. Apply the inspection
// limit to the whole string before the display path is decoded.
fn display_identity(identity: &str) -> Cow<'_, str> {
    if identity.len() >= 4096 {
        return Cow::Borrowed("");
    }
    application_identity::type_identity::callable_display_path(identity)
}

/// Qualified callable path from the published Psi declaration, when present.
pub fn display_path(module: &TerminalModule, id: MachineId) -> String {
    module
        .machine(id)
        .map(|machine| machine_path(module, machine).into_owned())
        .unwrap_or_default()
}

pub(super) fn select(module: &TerminalModule, name: &str) -> Result<MachineId, String> {
    let candidates = module
        .machines
        .iter()
        .map(|machine| (machine.id, machine_path(module, machine)));
    select_path(candidates, name)
}

fn select_path<'path>(
    candidates: impl Iterator<Item = (MachineId, Cow<'path, str>)>,
    name: &str,
) -> Result<MachineId, String> {
    if name.is_empty() {
        return Err(format!("no published helper named {name}"));
    }
    let mut matches = candidates.filter_map(|(identity, path)| {
        let matches_path =
            path == name || path.rsplit_once("::").is_some_and(|(_, leaf)| leaf == name);
        matches_path.then_some(identity)
    });
    match (matches.next(), matches.next()) {
        (None, _) => Err(format!("no published helper named {name}")),
        (Some(_), Some(_)) => Err(format!(
            "ambiguous published helper {name}, specify its qualified path"
        )),
        (Some(identity), None) => Ok(identity),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn oversized_identities_never_select_a_shorter_helper() {
        let short = "a".repeat(4095);
        let long = format!("{short}s");
        let first = MachineId::new(1).unwrap();
        let second = MachineId::new(2).unwrap();
        let names = [
            (first, display_identity(&short)),
            (second, display_identity(&long)),
        ];
        assert_eq!(select_path(names.into_iter(), &short), Ok(first));
        assert!(display_identity(&long).is_empty());
    }

    #[test]
    fn only_a_full_path_or_unique_leaf_selects_a_published_helper() {
        let first = MachineId::new(10).unwrap();
        let second = MachineId::new(20).unwrap();
        let third = MachineId::new(30).unwrap();
        let select = |name| {
            let published = [
                (first, Cow::Borrowed("pkg::alpha::work")),
                (second, Cow::Borrowed("pkg::beta::work")),
                (third, Cow::Borrowed("pkg::gamma::unique")),
            ];
            select_path(published.into_iter(), name)
        };
        assert_eq!(select("pkg::beta::work"), Ok(second));
        assert_eq!(select("unique"), Ok(third));
        assert_eq!(
            select("work").unwrap_err(),
            "ambiguous published helper work, specify its qualified path"
        );
        for missing in ["", "beta::work", "absent"] {
            assert_eq!(
                select(missing).unwrap_err(),
                format!("no published helper named {missing}")
            );
        }
    }
}
