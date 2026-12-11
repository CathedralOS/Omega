//! Advisory unused-declaration tracking merged across the Build and Product stages of one build.

use crate::compile_time_invocations::from_supplied_roots;
use crate::source_state::TypedTrees;
use crate::source_state::machine::MachinePurpose;
use crate::source_state::references::{ComputationDependencyRows, collect_program_declarations};
use crate::source_state::source_subjects;
use crate::source_state::trait_definition::Supply;
use crate::source_state::visibility::declaration_visibility;
use diagnostics::{Diagnostic, ResolvedSourceLocation};
use semantic_vocabulary::PackageKeyIdentity;
use source_provenance::DependencyScope;
use std::cmp::Ordering;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use symbols::{SymbolHandle, SymbolKind};

type AdvisoryIdentity = (PathBuf, usize, Arc<str>);

fn compare_identity(
    existing: &AdvisoryIdentity,
    path: &Path,
    offset: usize,
    source: &str,
) -> Ordering {
    existing
        .0
        .as_path()
        .cmp(path)
        .then_with(|| existing.1.cmp(&offset))
        .then_with(|| existing.2.as_ref().cmp(source))
}

fn upsert_sorted_ref<'a, V>(
    entries: &'a mut Vec<(AdvisoryIdentity, V)>,
    path: &Path,
    offset: usize,
    source: &Arc<str>,
    default: impl FnOnce() -> V,
) -> &'a mut V {
    match entries
        .binary_search_by(|(existing, _)| compare_identity(existing, path, offset, source.as_ref()))
    {
        Ok(index) => &mut entries[index].1,
        Err(index) => {
            entries.insert(
                index,
                ((path.to_path_buf(), offset, Arc::clone(source)), default()),
            );
            &mut entries[index].1
        }
    }
}

/// The same captured file may be checked under Build and Product scopes or across
/// multiple targets. Its path, start byte and source contents identify the authored
/// declaration across those stages, matching `FileImportAdvisories`.
#[derive(Clone, Default)]
pub struct DeclarationUsageAdvisories(
    Vec<(AdvisoryIdentity, (&'static str, String, bool))>,
    /// Each own-package admission claim, by the same identity, and whether a
    /// root grant of some stage accepts it.
    Vec<(AdvisoryIdentity, (String, bool))>,
);

impl DeclarationUsageAdvisories {
    /// Observe every package-private top-level declaration (`machine`, `const`, `data`,
    /// `domain`) in `subjects` for `purpose`, marking each one used if it is reachable
    /// from `roots`, `supplies`, any `public` declaration in `subjects`, or any
    /// conformance in `subjects`.
    pub(crate) fn observe(
        &mut self,
        program: &TypedTrees,
        subjects: &[Option<PackageKeyIdentity>],
        purpose: DependencyScope,
        roots: &[SymbolHandle],
        supplies: &[Supply],
    ) -> Result<(), String> {
        if subjects.is_empty() {
            return Ok(());
        }
        let declarations = collect_program_declarations(program);
        let mut candidates = Vec::new();
        let mut all_roots = roots.to_vec();
        for &symbol in &declarations {
            if !program.symbols.symbols().nodes().is_valid(symbol)
                || program.symbols.authored_origin(symbol) != symbol
            {
                continue;
            }
            if !source_subjects::contains(program, symbol, subjects, purpose)
                .map_err(str::to_owned)?
            {
                continue;
            }
            let symbol_node = program.symbols.get(symbol);
            let visibility = declaration_visibility(program, symbol);
            let is_public = visibility.is_some_and(|level| level.is_public());
            if is_public || symbol_node.kind == SymbolKind::Conformance {
                all_roots.push(symbol);
                continue;
            }
            if !visibility.is_some_and(|level| !level.is_public()) {
                continue;
            }
            let parent = symbol_node.parent;
            let is_top_level = !parent.is_valid()
                || matches!(
                    program.symbols.get(parent).kind,
                    SymbolKind::Root | SymbolKind::Module
                );
            if !is_top_level {
                continue;
            }
            let kind_label = match symbol_node.kind {
                SymbolKind::Machine => {
                    if program
                        .machine_by_symbol(symbol)
                        .is_some_and(|machine| machine.purpose == MachinePurpose::ProviderDefaults)
                    {
                        continue;
                    }
                    "machine"
                }
                SymbolKind::Const => "const",
                SymbolKind::Data => "data",
                SymbolKind::Domain => "domain",
                _ => continue,
            };
            let Some(span) = program.symbols.symbol_provenance_source_span(symbol) else {
                continue;
            };
            let Some(file) = program.symbols.source_file(span) else {
                continue;
            };
            candidates.push((symbol, kind_label, file, span.span.start));
        }
        if candidates.is_empty() {
            return Ok(());
        }
        let dependencies = ComputationDependencyRows::of(program);
        let used = from_supplied_roots(program, &dependencies, all_roots, supplies.iter().copied())
            .map_err(str::to_owned)?;
        for (symbol, kind_label, file, byte_offset) in candidates {
            let seen = used.contains(symbol);
            upsert_sorted_ref(&mut self.0, &file.path, byte_offset, &file.source, || {
                (kind_label, program.symbols.name(symbol).to_owned(), false)
            })
            .2 |= seen;
        }
        Ok(())
    }

    /// Observe every admission claim in `subjects` for `purpose`: a bodyless
    /// boundary machine whose `ensures` is an axiom claim until admitted
    /// (contracts.md, "Axioms and receiving policy"). An own-package claim
    /// works during development with a standing warning until granted.
    pub(crate) fn observe_claims(
        &mut self,
        program: &TypedTrees,
        subjects: &[Option<PackageKeyIdentity>],
        purpose: DependencyScope,
        grants: &[symbols::root_grants::AuthoredRootGrant],
    ) -> Result<(), String> {
        if subjects.is_empty() {
            return Ok(());
        }
        for machine in program.machines() {
            if machine.supply_mode != source_declarations::MachineSupplyMode::AdmissionClaim
                || machine.body_is_present
                || program.symbols.authored_origin(machine.symbol) != machine.symbol
                || !source_subjects::contains(program, machine.symbol, subjects, purpose)
                    .map_err(str::to_owned)?
            {
                continue;
            }
            let Some(span) = program
                .symbols
                .symbol_provenance_source_span(machine.symbol)
            else {
                continue;
            };
            let Some(file) = program.symbols.source_file(span) else {
                continue;
            };
            let granted = grants.iter().any(|grant| {
                matches!(
                    grant.subject,
                    symbols::root_grants::RootGrantSubject::AcceptedMachine { machine: granted, .. }
                        if granted == machine.symbol
                )
            });
            upsert_sorted_ref(
                &mut self.1,
                &file.path,
                span.span.start,
                &file.source,
                || (machine.name.as_str().to_owned(), false),
            )
            .1 |= granted;
        }
        Ok(())
    }

    pub fn extend(&mut self, other: &Self) {
        for (key, (kind, name, used)) in &other.0 {
            upsert_sorted_ref(&mut self.0, &key.0, key.1, &key.2, || {
                (*kind, name.clone(), false)
            })
            .2 |= used;
        }
        for (key, (name, granted)) in &other.1 {
            upsert_sorted_ref(&mut self.1, &key.0, key.1, &key.2, || (name.clone(), false)).1 |=
                granted;
        }
    }

    pub fn warnings(&self) -> Vec<Diagnostic> {
        let located = |(path, at, source): &AdvisoryIdentity, text: String| {
            let position = source_text::SourcePosition::of(source, *at);
            let mut warning = Diagnostic::warning(text);
            warning.resolved_location = Some(ResolvedSourceLocation {
                path: path.clone(),
                package: None,
                line: position.line as u32,
                column: position.column as u32,
            });
            warning
        };
        let unused = self
            .0
            .iter()
            .filter(|(_, (_, _, used))| !used)
            .map(|(key, (kind, name, _))| located(key, format!("unused {kind} `{name}`")));
        let claims = self
            .1
            .iter()
            .filter(|(_, (_, granted))| !granted)
            .map(|(key, (name, _))| {
                located(
                    key,
                    format!(
                        "boundary claim `{name}` is an unproved axiom until Build grants it \
                         with `Build::accept_boundary`"
                    ),
                )
            });
        unused.chain(claims).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sorted_advisory_upsert_and_extend_or_merge_usage_and_claim_flags() {
        let path_a = PathBuf::from("alpha.omg");
        let path_b = PathBuf::from("beta.omg");
        let src_a: Arc<str> = Arc::from("machine a() {}");
        let src_b: Arc<str> = Arc::from("machine b() {}");

        let mut first = DeclarationUsageAdvisories::default();
        upsert_sorted_ref(&mut first.0, &path_b, 20, &src_b, || {
            ("machine", "b".to_owned(), false)
        })
        .2 |= false;
        upsert_sorted_ref(&mut first.0, &path_a, 10, &src_a, || {
            ("machine", "a".to_owned(), false)
        })
        .2 |= false;
        upsert_sorted_ref(&mut first.1, &path_a, 10, &src_a, || {
            ("claim_a".to_owned(), false)
        })
        .1 |= false;

        let mut second = DeclarationUsageAdvisories::default();
        upsert_sorted_ref(&mut second.0, &path_a, 10, &src_a, || {
            ("machine", "a".to_owned(), false)
        })
        .2 |= true;
        upsert_sorted_ref(&mut second.1, &path_a, 10, &src_a, || {
            ("claim_a".to_owned(), false)
        })
        .1 |= true;

        first.extend(&second);
        assert_eq!(first.0.len(), 2);
        assert_eq!(first.0[0].0.0, path_a);
        assert!(first.0[0].1.2);
        assert!(!first.0[1].1.2);
        assert!(first.1[0].1.1);
        let warnings = first.warnings();
        assert_eq!(warnings.len(), 1);
        assert!(warnings[0].message.contains("unused machine `b`"));
    }
}
