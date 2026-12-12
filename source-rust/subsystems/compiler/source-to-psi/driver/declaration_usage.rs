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

fn merge_sorted_advisories<V: Clone>(
    target: &mut Vec<(AdvisoryIdentity, V)>,
    incoming: &[(AdvisoryIdentity, V)],
    mut combine: impl FnMut(&mut V, &V),
) {
    if incoming.is_empty() {
        return;
    }
    if target.is_empty() {
        target.extend_from_slice(incoming);
        return;
    }
    let existing = std::mem::take(target);
    target.reserve(existing.len().saturating_add(incoming.len()));
    let mut existing_iter = existing.into_iter().peekable();
    let mut incoming_index = 0usize;
    while incoming_index < incoming.len() {
        let Some(existing_front) = existing_iter.peek() else {
            target.extend_from_slice(&incoming[incoming_index..]);
            break;
        };
        let (incoming_key, incoming_value) = &incoming[incoming_index];
        match compare_identity(
            &existing_front.0,
            incoming_key.0.as_path(),
            incoming_key.1,
            incoming_key.2.as_ref(),
        ) {
            Ordering::Less => {
                target.push(existing_iter.next().expect("peeked existing entry"));
            }
            Ordering::Greater => {
                target.push((incoming_key.clone(), incoming_value.clone()));
                incoming_index += 1;
            }
            Ordering::Equal => {
                let mut merged = existing_iter.next().expect("peeked existing entry");
                combine(&mut merged.1, incoming_value);
                target.push(merged);
                incoming_index += 1;
            }
        }
    }
    target.extend(existing_iter);
}

fn merge_owned_advisories<V>(
    target: &mut Vec<(AdvisoryIdentity, V)>,
    mut incoming: Vec<(AdvisoryIdentity, V)>,
    mut combine: impl FnMut(&mut V, V),
) {
    if incoming.is_empty() {
        return;
    }
    incoming.sort_by(|(left, _), (right, _)| {
        compare_identity(left, right.0.as_path(), right.1, right.2.as_ref())
    });
    let mut coalesced: Vec<(AdvisoryIdentity, V)> = Vec::with_capacity(incoming.len());
    for (key, value) in incoming {
        if let Some((prev_key, prev_value)) = coalesced.last_mut()
            && compare_identity(prev_key, key.0.as_path(), key.1, key.2.as_ref()) == Ordering::Equal
        {
            combine(prev_value, value);
        } else {
            coalesced.push((key, value));
        }
    }
    if target.is_empty() {
        *target = coalesced;
        return;
    }
    let existing = std::mem::take(target);
    target.reserve(existing.len().saturating_add(coalesced.len()));
    let mut existing_iter = existing.into_iter().peekable();
    let mut incoming_iter = coalesced.into_iter().peekable();
    while let Some(incoming_front) = incoming_iter.peek() {
        let Some(existing_front) = existing_iter.peek() else {
            target.extend(incoming_iter);
            break;
        };
        match compare_identity(
            &existing_front.0,
            incoming_front.0.0.as_path(),
            incoming_front.0.1,
            incoming_front.0.2.as_ref(),
        ) {
            Ordering::Less => {
                target.push(existing_iter.next().expect("peeked existing entry"));
            }
            Ordering::Greater => {
                target.push(incoming_iter.next().expect("peeked incoming entry"));
            }
            Ordering::Equal => {
                let mut merged = existing_iter.next().expect("peeked existing entry");
                let (_, incoming_value) = incoming_iter.next().expect("peeked incoming entry");
                combine(&mut merged.1, incoming_value);
                target.push(merged);
            }
        }
    }
    target.extend(existing_iter);
}

#[cfg(test)]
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
            // Other selectable entries and the helpers they call are live for
            // advisory purposes only. Never add them to the execution roots.
            if purpose == DependencyScope::Build
                && symbol_node.kind == SymbolKind::Machine
                && program
                    .build_invocation_entry
                    .is_some_and(|entry| entry.source_id == span.source_id)
                && program.machine_by_symbol(symbol).is_some_and(|machine| {
                    machine.attached_data.is_none()
                        && (machine.name.as_str() == "build"
                            || machine
                                .name
                                .as_str()
                                .starts_with(crate::BuildStageSource::PROFILE_PREFIX))
                })
            {
                all_roots.push(symbol);
                continue;
            }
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
        let mut observed = Vec::with_capacity(candidates.len());
        for (symbol, kind_label, file, byte_offset) in candidates {
            let seen = used.contains(symbol);
            observed.push((
                (file.path.clone(), byte_offset, Arc::clone(&file.source)),
                (kind_label, program.symbols.name(symbol).to_owned(), seen),
            ));
        }
        merge_owned_advisories(&mut self.0, observed, |existing, incoming| {
            existing.2 |= incoming.2;
        });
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
        let mut granted_machines: Vec<(u32, u32)> = grants
            .iter()
            .filter_map(|grant| match grant.subject {
                symbols::root_grants::RootGrantSubject::AcceptedMachine { machine, .. } => {
                    Some((machine.arena_index(), machine.generation()))
                }
                _ => None,
            })
            .collect();
        granted_machines.sort_unstable();
        granted_machines.dedup();
        let mut observed = Vec::new();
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
            let machine_key = (machine.symbol.arena_index(), machine.symbol.generation());
            let granted = granted_machines.binary_search(&machine_key).is_ok();
            observed.push((
                (file.path.clone(), span.span.start, Arc::clone(&file.source)),
                (machine.name.as_str().to_owned(), granted),
            ));
        }
        merge_owned_advisories(&mut self.1, observed, |existing, incoming| {
            existing.1 |= incoming.1;
        });
        Ok(())
    }

    pub fn extend(&mut self, other: &Self) {
        merge_sorted_advisories(&mut self.0, &other.0, |existing, incoming| {
            existing.2 |= incoming.2;
        });
        merge_sorted_advisories(&mut self.1, &other.1, |existing, incoming| {
            existing.1 |= incoming.1;
        });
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

    #[test]
    fn extend_linear_merge_preserves_order_across_empty_and_interleaved_sets() {
        let path_a = PathBuf::from("a.omg");
        let path_b = PathBuf::from("b.omg");
        let path_c = PathBuf::from("c.omg");
        let path_d = PathBuf::from("d.omg");
        let src: Arc<str> = Arc::from("machine x() {}");

        let mut left = DeclarationUsageAdvisories::default();
        upsert_sorted_ref(&mut left.0, &path_a, 1, &src, || {
            ("machine", "a".to_owned(), false)
        });
        upsert_sorted_ref(&mut left.0, &path_c, 3, &src, || {
            ("const", "c".to_owned(), true)
        });

        let mut right = DeclarationUsageAdvisories::default();
        upsert_sorted_ref(&mut right.0, &path_b, 2, &src, || {
            ("data", "b".to_owned(), false)
        });
        upsert_sorted_ref(&mut right.0, &path_c, 3, &src, || {
            ("const", "c".to_owned(), false)
        });
        upsert_sorted_ref(&mut right.0, &path_d, 4, &src, || {
            ("domain", "d".to_owned(), true)
        });

        let mut empty = DeclarationUsageAdvisories::default();
        empty.extend(&right);
        assert_eq!(empty.0.len(), 3);

        left.extend(&right);
        assert_eq!(left.0.len(), 4);
        assert_eq!(left.0[0].0.0, path_a);
        assert_eq!(left.0[1].0.0, path_b);
        assert_eq!(left.0[2].0.0, path_c);
        assert_eq!(left.0[3].0.0, path_d);
        assert!(!left.0[0].1.2);
        assert!(!left.0[1].1.2);
        assert!(left.0[2].1.2);
        assert!(left.0[3].1.2);
    }

    #[test]
    fn merge_owned_advisories_sorts_coalesces_duplicates_and_merges_with_existing() {
        let path_a = PathBuf::from("a.omg");
        let path_b = PathBuf::from("b.omg");
        let src: Arc<str> = Arc::from("machine x() {}");
        let mut target = vec![(
            (path_a.clone(), 1, Arc::clone(&src)),
            ("machine", "a".to_owned(), false),
        )];
        let incoming = vec![
            (
                (path_b.clone(), 2, Arc::clone(&src)),
                ("const", "b".to_owned(), false),
            ),
            (
                (path_a.clone(), 1, Arc::clone(&src)),
                ("machine", "a".to_owned(), true),
            ),
            (
                (path_b.clone(), 2, Arc::clone(&src)),
                ("const", "b".to_owned(), true),
            ),
        ];
        merge_owned_advisories(&mut target, incoming, |existing, next| {
            existing.2 |= next.2;
        });
        assert_eq!(target.len(), 2);
        assert_eq!(target[0].0.0, path_a);
        assert!(target[0].1.2);
        assert_eq!(target[1].0.0, path_b);
        assert!(target[1].1.2);
    }
}
