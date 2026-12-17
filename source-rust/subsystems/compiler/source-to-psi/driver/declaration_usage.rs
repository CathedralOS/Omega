//! Advisory unused-declaration tracking merged across the Build and Product stages of one build.

use super::advisories::{AdvisoryKey, merge_sorted_advisories};
#[cfg(feature = "legacy-typed-trees")]
use crate::compile_time_invocations::from_supplied_roots;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::TypedTrees;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::machine::MachinePurpose;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::references::{ComputationDependencyRows, collect_program_declarations};
use crate::source_state::source_subjects;
use crate::source_state::trait_definition::Supply;
use crate::source_state::visibility::declaration_visibility;
use diagnostics::{Diagnostic, ResolvedSourceLocation};
use semantic_vocabulary::PackageKeyIdentity;
use source_provenance::DependencyScope;
use std::cmp::Ordering;
use symbols::{SymbolHandle, SymbolKind};

/// Roots for unused-declaration reporting only. Product typing can retain
/// Build files, but each pass owns the declarations in its own scope.
#[derive(Clone, Copy)]
pub(crate) enum AdvisoryRoots<'a> {
    Build(source_text::SourceId),
    Product(Option<&'a str>),
}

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
    #[cfg(feature = "legacy-typed-trees")]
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
        roots: AdvisoryRoots<'_>,
    ) {
        use syntax_trees::item::Item;

        let purpose = match roots {
            AdvisoryRoots::Build(_) => DependencyScope::Build,
            AdvisoryRoots::Product(_) => DependencyScope::Product,
        };
        let mut used_symbols: Vec<u32> = Vec::with_capacity(
            resolved.expr_syms.len() + resolved.type_syms.len() + prepared.closed_calls.len(),
        );
        let mut used_item_slots: Vec<u32> = Vec::with_capacity(prepared.closed_calls.len());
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
            {
                used_item_slots.push(spec.declaration_index);
                if spec.declaration_symbol_id != 0 {
                    used_symbols.push(spec.declaration_symbol_id);
                }
            }
        }
        used_symbols.sort_unstable();
        used_symbols.dedup();
        // Free machines resolve expression references to their overload group symbol
        // in Stage 02; map singleton groups back to their concrete machine symbol so
        // non-overloaded free calls count as used even when Stage 04 elided closed_calls.
        let mut group_mapped = Vec::new();
        for entry in &resolved.machine_overloads {
            let group_raw = entry.group.raw();
            if used_symbols.binary_search(&group_raw).is_ok() {
                let group_size = resolved
                    .machine_overloads
                    .iter()
                    .filter(|other| other.group == entry.group)
                    .count();
                if group_size == 1 {
                    group_mapped.push(entry.machine_symbol.raw());
                }
            }
        }
        if !group_mapped.is_empty() {
            used_symbols.extend(group_mapped);
            used_symbols.sort_unstable();
            used_symbols.dedup();
        }
        used_item_slots.sort_unstable();
        used_item_slots.dedup();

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
            if file.origin != source_admission::SourceOrigin::User
                || file.dependency_scope != purpose
            {
                continue;
            }
            let is_entry = match (syntax.root_item(handle), roots) {
                (Item::Machine(machine), AdvisoryRoots::Build(entry)) => {
                    span.source_id == entry
                        && machine.attached_data.is_none()
                        && (name == "build"
                            || name.starts_with(crate::BuildStageSource::PROFILE_PREFIX))
                }
                (Item::Machine(_), AdvisoryRoots::Product(selected)) => {
                    name == selected.unwrap_or("main")
                }
                _ => false,
            };
            let seen = is_entry
                || used_item_slots.binary_search(&item_slot).is_ok()
                || (item_sym != 0 && used_symbols.binary_search(&item_sym).is_ok());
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
    #[cfg(feature = "legacy-typed-trees")]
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

    /// Observe admission claims (bodyless boundary machines authoring an
    /// `ensures` fact) in `subjects` for `purpose` directly from frozen
    /// `SyntaxTrees` + Stage 02 [`symbol_resolved_trees::side_table::ResolvedSideTable`]
    /// without touching legacy `TypedTrees`.
    #[allow(dead_code)]
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn observe_claims_side_tables(
        &mut self,
        syntax: &syntax_trees::SyntaxTrees,
        dense_index: &syntax_trees::DenseSyntaxIndex,
        resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
        sources: &crate::source_inputs::SourceMap,
        subjects: &[Option<PackageKeyIdentity>],
        purpose: DependencyScope,
        granted_symbol_ids: &[u32],
    ) {
        use syntax_trees::item::{CapabilityContractKind, Item};

        if subjects.is_empty() {
            return;
        }
        let mut granted_sorted: Vec<u32> = granted_symbol_ids
            .iter()
            .copied()
            .filter(|&symbol_id| symbol_id != 0)
            .collect();
        granted_sorted.sort_unstable();
        granted_sorted.dedup();

        let mut observed = Vec::new();
        for &handle in &syntax.roots.items {
            let Item::Machine(machine) = syntax.root_item(handle) else {
                continue;
            };
            if !machine.bodyless || !machine.boundary {
                continue;
            }
            let authors_fact = syntax
                .items
                .capability_contracts(machine.contracts)
                .iter()
                .any(|contract| {
                    matches!(contract.kind, CapabilityContractKind::Ensures)
                        && !contract.facts.is_empty()
                });
            if !authors_fact {
                continue;
            }
            let span = machine.name.source_span();
            let Some(file) = sources.get(span.source_id) else {
                continue;
            };
            let requested = subjects.contains(&file.package_identity)
                || (subjects.contains(&None)
                    && file.origin == source_admission::SourceOrigin::User);
            if file.origin.is_toolchain()
                || !sources.source_is_selected(span.source_id)
                || file.dependency_scope != purpose
                || !requested
            {
                continue;
            }
            let item_sym = dense_index
                .items
                .slot_index(handle)
                .and_then(|slot| resolved.item_syms.get_raw_slot(slot as usize))
                .unwrap_or(0);
            let granted = item_sym != 0 && granted_sorted.binary_search(&item_sym).is_ok();
            observed.push((
                AdvisoryKey::new(&file.path, span.span.start, &file.source),
                (machine.name.as_str(syntax).to_owned(), granted),
            ));
        }
        merge_owned_advisories(&mut self.1, observed, |existing, incoming| {
            existing.1 |= incoming.1;
        });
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

    #[test]
    fn build_entries_are_roots_only_in_the_selected_build_file() {
        let text = "machine build() {} machine build_profile_fast() {} machine main() {}";
        let mut sources = crate::source_inputs::SourceMap::default();
        let mut file = sources
            .add_with_metadata(
                "build.omg".into(),
                text.into(),
                ".".into(),
                None,
                source_admission::SourceOrigin::User,
            )
            .clone();
        file.dependency_scope = DependencyScope::Build;
        let id = file.source_id;
        let sources = crate::source_inputs::SourceMap::from_files(vec![file]);
        let tokens = crate::test_support::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        let mut syntax = syntax_trees::SyntaxTrees::new(id);
        source_parser::parse_with_origin(&mut syntax, id, Arc::from(text), None, &tokens).unwrap();
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
        );
        assert!(resolved.is_ok());
        let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
        assert!(typed.is_ok());
        let prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &typed.typed,
        );
        let warnings = |roots| {
            let mut usage = DeclarationUsageAdvisories::default();
            usage.observe_side_tables(
                &typed.ast,
                &typed.dense_index,
                &typed.resolved,
                &prepared,
                &sources,
                roots,
            );
            usage.warnings()
        };
        let selected = warnings(AdvisoryRoots::Build(id));
        assert_eq!(selected.len(), 1);
        assert!(selected[0].message.contains("unused machine `main`"));
        assert_eq!(
            warnings(AdvisoryRoots::Build(source_text::SourceId(id.0 + 1))).len(),
            3
        );
        assert!(warnings(AdvisoryRoots::Product(None)).is_empty());
    }

    #[test]
    fn side_table_observe_usage_and_claims_without_typed_trees() {
        let source_text = "\
boundary machine ungranted_axiom(value: u64) -> u64 ensures result == value;
boundary machine granted_axiom(value: u64) -> u64 ensures result == value;

machine used_helper(value: u64) -> u64 {
    value +% 1u64
}

machine unused_helper(value: u64) -> u64 {
    value +% 2u64
}

machine main() -> u64 {
    used_helper(41u64)
}
";
        let mut sources = crate::source_inputs::SourceMap::default();
        let file = sources.add_with_metadata(
            PathBuf::from("claims.omg"),
            source_text.to_owned(),
            PathBuf::from("."),
            None,
            source_admission::SourceOrigin::User,
        );
        let source_id = file.source_id;
        let tokens = crate::test_support::frontend_fixture::Lexer::new(source_text)
            .tokenize()
            .expect("lex declaration usage fixture");
        let mut syntax = syntax_trees::SyntaxTrees::new(source_id);
        source_parser::parse_with_origin(
            &mut syntax,
            source_id,
            Arc::from(source_text),
            None,
            &tokens,
        )
        .expect("parse declaration usage fixture");

        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
        );
        assert!(resolved.is_ok());
        let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
        assert!(typed.is_ok());
        let prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &typed.typed,
        );

        let granted_sym = typed
            .ast
            .roots
            .items
            .iter()
            .copied()
            .find_map(|handle| {
                let syntax_trees::item::Item::Machine(machine) = typed.ast.root_item(handle) else {
                    return None;
                };
                if machine.name.as_str(&typed.ast) != "granted_axiom" {
                    return None;
                }
                let slot = typed.dense_index.items.slot_index(handle)?;
                typed.resolved.item_syms.get_raw_slot(slot as usize)
            })
            .expect("resolved symbol for granted_axiom");

        let mut advisories = DeclarationUsageAdvisories::default();
        advisories.observe_side_tables(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &prepared,
            &sources,
            AdvisoryRoots::Product(Some("main")),
        );
        advisories.observe_claims_side_tables(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &sources,
            &[None],
            DependencyScope::Product,
            &[granted_sym],
        );

        let warnings = advisories.warnings();
        assert!(
            warnings
                .iter()
                .any(|warning| warning.message.contains("unused machine `unused_helper`")),
            "expected unused_helper warning, got: {:?}",
            warnings.iter().map(|w| &w.message).collect::<Vec<_>>()
        );
        assert!(
            !warnings
                .iter()
                .any(|warning| warning.message.contains("`used_helper`")),
            "used_helper must not warn, got: {:?}",
            warnings.iter().map(|w| &w.message).collect::<Vec<_>>()
        );
        assert!(
            warnings
                .iter()
                .any(|warning| warning.message.contains("boundary claim `ungranted_axiom`")),
            "expected ungranted_axiom claim warning, got: {:?}",
            warnings.iter().map(|w| &w.message).collect::<Vec<_>>()
        );
        assert!(
            !warnings
                .iter()
                .any(|warning| warning.message.contains("boundary claim `granted_axiom`")),
            "granted_axiom must not emit a boundary claim warning when granted, got: {:?}",
            warnings.iter().map(|w| &w.message).collect::<Vec<_>>()
        );

        // Negative twin: non-matching scope (Build) must not report Product claims.
        let mut wrong_scope = DeclarationUsageAdvisories::default();
        wrong_scope.observe_claims_side_tables(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &sources,
            &[None],
            DependencyScope::Build,
            &[],
        );
        assert!(wrong_scope.warnings().is_empty());
    }
}
