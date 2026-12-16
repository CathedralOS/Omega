//! Advisory unused-declaration tracking merged across the Build and Product stages of one build.

use super::advisories::{AdvisoryKey, merge_sorted_advisories};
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
use symbols::{SymbolHandle, SymbolKind};

fn merge_owned_advisories<V>(
    target: &mut Vec<(AdvisoryKey, V)>,
    mut incoming: Vec<(AdvisoryKey, V)>,
    mut combine: impl FnMut(&mut V, &V),
) {
    if incoming.is_empty() {
        return;
    }
    incoming.sort_by(|(left, _), (right, _)| left.cmp(right));
    incoming.dedup_by(|(key, value), (previous, retained)| {
        if key != previous {
            return false;
        }
        combine(retained, value);
        true
    });
    if target.is_empty() {
        *target = incoming;
        return;
    }
    let existing = std::mem::take(target);
    target.reserve(existing.len().saturating_add(incoming.len()));
    let mut existing_iter = existing.into_iter().peekable();
    let mut incoming_iter = incoming.into_iter().peekable();
    while let Some(incoming_front) = incoming_iter.peek() {
        let Some(existing_front) = existing_iter.peek() else {
            target.extend(incoming_iter);
            break;
        };
        match existing_front.0.cmp(&incoming_front.0) {
            Ordering::Less => {
                target.push(existing_iter.next().expect("peeked existing entry"));
            }
            Ordering::Greater => {
                target.push(incoming_iter.next().expect("peeked incoming entry"));
            }
            Ordering::Equal => {
                let mut merged = existing_iter.next().expect("peeked existing entry");
                let (_, incoming_value) = incoming_iter.next().expect("peeked incoming entry");
                combine(&mut merged.1, &incoming_value);
                target.push(merged);
            }
        }
    }
    target.extend(existing_iter);
}

/// The same captured file may be checked under Build and Product scopes or across
/// multiple targets. Its path, start byte and source contents identify the authored
/// declaration across those stages, matching `FileImportAdvisories`.
#[derive(Clone, Default)]
pub struct DeclarationUsageAdvisories(
    Vec<(AdvisoryKey, (&'static str, String, bool))>,
    /// Each own-package admission claim, by the same identity, and whether a
    /// root grant of some stage accepts it.
    Vec<(AdvisoryKey, (String, bool))>,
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
                AdvisoryKey::new(&file.path, byte_offset, &file.source),
                (kind_label, program.symbols.name(symbol).to_owned(), seen),
            ));
        }
        merge_owned_advisories(&mut self.0, observed, |existing, incoming| {
            existing.2 |= incoming.2;
        });
        Ok(())
    }

    /// Observe package-private top-level declarations (`machine`, `const`, `data`,
    /// `domain`) directly from frozen `SyntaxTrees` + Stage 02/04 additive
    /// side-tables (`ResolvedSideTable`, `PreparedSideTable`) without touching
    /// legacy `TypedTrees`.
    pub(crate) fn observe_side_tables(
        &mut self,
        syntax: &syntax_trees::SyntaxTrees,
        dense_index: &syntax_trees::DenseSyntaxIndex,
        resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
        prepared: &prepared_source::side_table::PreparedSideTable,
        sources: &crate::source_inputs::SourceMap,
        entry_name: Option<&str>,
    ) {
        use syntax_trees::item::Item;

        let active_entry = entry_name.unwrap_or("main");
        let mut used_symbols: Vec<u32> = Vec::with_capacity(
            resolved.expr_syms.len() + resolved.type_syms.len() + prepared.closed_calls.len(),
        );
        for &symbol_id in resolved.expr_syms.as_slice() {
            if symbol_id != 0 {
                used_symbols.push(symbol_id);
            }
        }
        for &symbol_id in resolved.type_syms.as_slice() {
            if symbol_id != 0 {
                used_symbols.push(symbol_id);
            }
        }
        for call in &prepared.closed_calls {
            if let prepared_source::side_table::PreparedCallTarget::Machine { spec_id } =
                call.target
                && let Some(spec) = prepared.specialization(spec_id)
                && spec.declaration_symbol_id != 0
            {
                used_symbols.push(spec.declaration_symbol_id);
            }
        }
        used_symbols.sort_unstable();
        used_symbols.dedup();

        let mut observed = Vec::new();
        for &handle in &syntax.roots.items {
            let Some(item_slot) = dense_index.items.slot_index(handle) else {
                continue;
            };
            let item_sym = resolved
                .item_syms
                .get_raw_slot(item_slot as usize)
                .unwrap_or(0);
            let (kind_label, name, span, is_public) = match syntax.root_item(handle) {
                Item::Machine(machine) => (
                    "machine",
                    machine.name.as_str(syntax),
                    machine.name.source_span(),
                    machine.is_public,
                ),
                Item::Const(constant) => (
                    "const",
                    constant.name.as_str(syntax),
                    constant.name.source_span(),
                    constant.is_public,
                ),
                Item::Data(data) => (
                    "data",
                    data.name.as_str(syntax),
                    data.name.source_span(),
                    data.is_public,
                ),
                Item::Domain(domain) => (
                    "domain",
                    domain.name.as_str(syntax),
                    domain.name.source_span(),
                    domain.is_public,
                ),
                _ => continue,
            };
            if is_public {
                continue;
            }
            let Some(file) = sources.get(span.source_id) else {
                continue;
            };
            if file.origin != source_admission::SourceOrigin::User {
                continue;
            }
            let is_entry = kind_label == "machine" && name == active_entry;
            let seen = is_entry || (item_sym != 0 && used_symbols.binary_search(&item_sym).is_ok());
            observed.push((
                AdvisoryKey::new(&file.path, span.span.start, &file.source),
                (kind_label, name.to_owned(), seen),
            ));
        }
        merge_owned_advisories(&mut self.0, observed, |existing, incoming| {
            existing.2 |= incoming.2;
        });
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
                AdvisoryKey::new(&file.path, span.span.start, &file.source),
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
        let located = |key: &AdvisoryKey, text: String| {
            let position = source_text::SourcePosition::of(&key.source, key.byte_offset);
            let mut warning = Diagnostic::warning(text);
            warning.resolved_location = Some(ResolvedSourceLocation {
                path: key.path.to_path_buf(),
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
    use crate::driver::advisories::upsert_sorted_ref;
    use std::path::PathBuf;
    use std::sync::Arc;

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
        assert_eq!(first.0[0].0.path.as_ref(), path_a);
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
        assert_eq!(left.0[0].0.path.as_ref(), path_a);
        assert_eq!(left.0[1].0.path.as_ref(), path_b);
        assert_eq!(left.0[2].0.path.as_ref(), path_c);
        assert_eq!(left.0[3].0.path.as_ref(), path_d);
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
            AdvisoryKey::new(&path_a, 1, &src),
            ("machine", "a".to_owned(), false),
        )];
        let incoming = vec![
            (
                AdvisoryKey::new(&path_b, 2, &src),
                ("const", "b".to_owned(), false),
            ),
            (
                AdvisoryKey::new(&path_a, 1, &src),
                ("machine", "a".to_owned(), true),
            ),
            (
                AdvisoryKey::new(&path_b, 2, &src),
                ("const", "b".to_owned(), true),
            ),
        ];
        merge_owned_advisories(&mut target, incoming, |existing, next| {
            existing.2 |= next.2;
        });
        assert_eq!(target.len(), 2);
        assert_eq!(target[0].0.path.as_ref(), path_a);
        assert!(target[0].1.2);
        assert_eq!(target[1].0.path.as_ref(), path_b);
        assert!(target[1].1.2);
    }
}
