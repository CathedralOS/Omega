// Defers advisory warning searches for an accepted compilation until first read, then caches and releases the retained inputs.
use crate::Discharge;
use crate::verdict::AcceptedProgram;
use checked_program::CheckedProgram;
use diagnostics::Diagnostic;
use std::sync::{Arc, Mutex, OnceLock};
use terminal_check_tables::program::Elaboration;

/// Whether the publication consumer will report optional warnings. This
/// choice never changes which obligations are checked or which errors are reported.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub enum AdvisoryRequest {
    /// Keep warning inputs until the first read of `AcceptedAdvisories::get`.
    #[default]
    Deferred,
    /// Collect branch warnings during discharge, then release machine tables.
    Eager,
    /// A transient invocation has no warning consumer. Release machine tables
    /// after validation without searching for warnings or retaining their inputs.
    Discard,
}

/// The advisories of an accepted compilation: warnings and their notes, none
/// of which is an error. They are data for whoever reports the compilation;
/// no verdict and no later stage reads them.
///
/// Reporters request the same warnings by default. Transient source jobs use
/// the accepted code without reporting it, so they must not start advisory
/// proof searches just to discard the diagnostics. Keep every accepted part
/// until the first read, then release the parts after aggregation.
pub struct AcceptedAdvisories {
    pending: Mutex<AdvisoryParts>, // Retained accepted parts; cleared to empty once `cached` is populated.
    cached: OnceLock<Vec<Diagnostic>>, // Materialized deduplicated warnings in judgment order.
}

#[derive(Default)]
struct AdvisoryParts {
    /// The root closure, whose program publication also holds, with the
    /// discharge that accepted it. Absent when `original_advisories` reports instead.
    root: Option<(Arc<CheckedProgram>, Discharge)>, // `None` when Pass 1 already materialized warnings before optimization.
    // A transformation may expose new constants. Source warnings must still
    // describe the program as written, from its first judgment.
    original_advisories: Option<Vec<Diagnostic>>, // Pre-optimization warnings captured before Pass 1's closure is dropped.
    additional: Vec<(Arc<Elaboration>, Discharge)>, // Generic check forms and witnesses, kept in judgment order.
}

impl std::fmt::Debug for AcceptedAdvisories {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("AcceptedAdvisories")
            .field("materialized", &self.cached.get().is_some())
            .finish_non_exhaustive()
    }
}

impl AcceptedAdvisories {
    pub(super) fn discarded() -> Self {
        Self {
            pending: Mutex::default(),
            cached: OnceLock::from(Vec::new()),
        }
    }

    pub(super) fn new(
        root: Arc<CheckedProgram>,
        discharge: Discharge,
        original_advisories: Option<Vec<Diagnostic>>,
        additional: Vec<(Arc<Elaboration>, Discharge)>,
    ) -> Self {
        Self {
            pending: Mutex::new(AdvisoryParts {
                root: original_advisories.is_none().then_some((root, discharge)),
                original_advisories,
                additional,
            }),
            cached: OnceLock::new(),
        }
    }

    /// The advisories of every accepted part: the entry closure and each
    /// generic check form, in the order the parts were judged.
    pub fn get(&self) -> &[Diagnostic] {
        self.cached.get_or_init(|| {
            let mut pending = self
                .pending
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            // Retain the parts if a diagnostic search panics, just as each
            // accepted closure retains its own deferred warning inputs.
            let part_results = pending.part_advisories();
            let result = aggregate(
                pending
                    .original_advisories
                    .take()
                    .into_iter()
                    .chain(part_results.into_iter().map(|(_, diagnostics)| diagnostics)),
            );
            *pending = AdvisoryParts::default();
            result
        })
    }
}

impl AdvisoryParts {
    /// Borrow the parts in judgment order. Keep a result buffer only for parts
    /// that actually report something, including when running in parallel.
    fn part_advisories(&self) -> Vec<(usize, Vec<Diagnostic>)> {
        let root_count = usize::from(self.root.is_some());
        let count = root_count + self.additional.len();
        let report = |index: usize| {
            let program = if index == 0
                && let Some((program, discharge)) = &self.root
            {
                AcceptedProgram {
                    elaboration: program.elaboration(),
                    discharge,
                }
            } else {
                let (elaboration, discharge) = &self.additional[index - root_count];
                AcceptedProgram {
                    elaboration,
                    discharge,
                }
            };
            let diagnostics = program.advisories();
            (!diagnostics.is_empty()).then_some((index, diagnostics))
        };
        (0..count).filter_map(report).collect()
    }
}

/// One authored machine may be judged in more than one part, and its advisory
/// is the same in each, so an advisory already listed is not listed again.
fn advisory_bucket_hash(advisory: &[Diagnostic]) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::hash::BuildHasher::build_hasher(&arena::BuildIndexHasher);
    advisory.len().hash(&mut hasher);
    for diagnostic in advisory {
        (diagnostic.severity as u8).hash(&mut hasher);
        diagnostic.message.hash(&mut hasher);
    }
    hasher.finish()
}

fn aggregate(parts: impl Iterator<Item = Vec<Diagnostic>>) -> Vec<Diagnostic> {
    const EMPTY_SLOT: usize = usize::MAX;
    let mut advisories: Vec<Diagnostic> = Vec::new();
    // Every advisory begins with a non-Note diagnostic followed only by Notes, so
    // an identical advisory slice can only match at a previously emitted boundary.
    let mut boundaries: Vec<(u64, usize, usize)> = Vec::new();
    let mut slots: Vec<usize> = Vec::new();
    for part in parts {
        // A warning and the note after it are one advisory.
        let mut rest = &part[..];
        while !rest.is_empty() {
            let length = 1 + rest[1..]
                .iter()
                .take_while(|diagnostic| {
                    diagnostic.severity == diagnostics::DiagnosticSeverity::Note
                })
                .count();
            let (advisory, after) = rest.split_at(length);
            let hash = advisory_bucket_hash(advisory);
            let mut duplicate = false;
            if !slots.is_empty() {
                let mask = slots.len() - 1;
                let mut probe = (hash as usize) & mask;
                while slots[probe] != EMPTY_SLOT {
                    let (entry_hash, start, entry_len) = boundaries[slots[probe]];
                    if entry_hash == hash
                        && entry_len == length
                        && advisories[start..start + entry_len] == *advisory
                    {
                        duplicate = true;
                        break;
                    }
                    probe = (probe + 1) & mask;
                }
            }
            if !duplicate {
                if boundaries.len() * 2 >= slots.len() {
                    let new_cap = (slots.len() * 2).max(32);
                    slots.clear();
                    slots.resize(new_cap, EMPTY_SLOT);
                    let mask = new_cap - 1;
                    for (entry_idx, &(entry_hash, _, _)) in boundaries.iter().enumerate() {
                        let mut probe = (entry_hash as usize) & mask;
                        while slots[probe] != EMPTY_SLOT {
                            probe = (probe + 1) & mask;
                        }
                        slots[probe] = entry_idx;
                    }
                }
                let start = advisories.len();
                advisories.extend_from_slice(advisory);
                let entry_idx = boundaries.len();
                boundaries.push((hash, start, length));
                let mask = slots.len() - 1;
                let mut probe = (hash as usize) & mask;
                while slots[probe] != EMPTY_SLOT {
                    probe = (probe + 1) & mask;
                }
                slots[probe] = entry_idx;
            }
            rest = after;
        }
    }
    advisories
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    fn judged(name: &str) -> AcceptedAdvisories {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../../../../../tests/fixtures/contracts/pass")
            .join(name)
            .join("main.omg");
        let text = std::fs::read_to_string(path).unwrap();
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0xa7; 32]).unwrap();
        let mut sources = crate::source_inputs::SourceMap::default();
        let id = sources
            .add_checked_instance(
                format!("accepted/{name}/main.omg").into(),
                text.as_str(),
                "accepted".into(),
                Some(package),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(&text)
            .tokenize()
            .unwrap();
        let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap();
        let lowered = crate::test_pipeline::side_table_compilation_from_request(
            crate::resolution::ResolutionRequest {
                syntax,
                sources: Some(Arc::new(sources)),
                top_level_bindings: Vec::new(),
            },
            Some("main"),
        );

        let (_, advisories) = crate::judge_publication(lowered, Default::default()).unwrap();
        advisories
    }

    fn entry_with_unreachable_arm() -> Elaboration {
        crate::test_pipeline::lower_entry_with_core(
            r#"
machine entry(count: u64) -> u64
requires count >= 10u64
{
    transition count < 5u64 {
        true -> count,
        false -> count - 10u64
    }
}
"#,
        )
    }

    #[test]
    fn transient_build_releases_branch_inputs_without_changing_publication() {
        let root = entry_with_unreachable_arm();
        let entry = root.module.machines[0].id;
        let judge = |advisories| {
            crate::judge_publication(
                crate::SideTableTestCompilation::from_elaboration(root.clone()),
                crate::PublicationJudgmentRequest {
                    advisories,
                    ..Default::default()
                },
            )
            .expect("a proved entry with an unreachable arm")
        };
        let (deferred, deferred_warnings) = judge(AdvisoryRequest::Deferred);
        let (eager, eager_warnings) = judge(AdvisoryRequest::Eager);
        let (transient, discarded) = judge(AdvisoryRequest::Discard);
        assert_eq!(transient.program().module(), deferred.program().module());
        assert_eq!(transient.program().module(), eager.program().module());
        assert_eq!(transient.obligation_count(), deferred.obligation_count());
        assert!(!deferred_warnings.get().is_empty());
        assert_eq!(eager_warnings.get(), deferred_warnings.get());
        assert!(discarded.pending.lock().unwrap().root.is_none());
        assert!(discarded.get().is_empty());
        let tables = transient
            .program()
            .elaboration()
            .tables
            .machines
            .get(entry)
            .unwrap();
        assert!(tables.knowledge.is_empty());
        assert!(tables.places.is_empty());
        assert!(tables.values.is_empty());
    }

    #[test]
    fn authored_advisories_wait_for_read_and_release_additional_forms_once() {
        let extra = entry_with_unreachable_arm();
        let root = crate::test_pipeline::lower_entry_with_core("machine entry() {}");
        let compilation = crate::SideTableTestCompilation {
            program: terminal_check_tables::TerminalCompilation::Prepared(
                terminal_check_tables::compilation::PreparedCompilation {
                    root_purpose: terminal_check_tables::RootPurpose::Execution,
                    synchronization_providers: Vec::new(),
                    closure: Ok(root),
                    further: Vec::new(),
                    arrivals: Vec::new(),
                    forms: vec![terminal_check_tables::compilation::GenericForms {
                        template: symbols::SymbolHandle::from_arena_index(0),
                        name: Box::from("entry"),
                        forms: Ok(vec![extra]),
                        applies: Some(vec![0]),
                    }],
                    witnesses: Vec::new(),
                    specializations: arena::IdTable::default(),
                    selection_witnesses: Vec::new(),
                    mathematics: Default::default(),
                },
            ),
        };
        let (_, advisories) = crate::judge_publication(compilation, Default::default()).unwrap();
        assert!(advisories.cached.get().is_none());
        assert!(!advisories.pending.lock().unwrap().additional.is_empty());
        let diagnostics = advisories.get();
        let warnings: Vec<_> = diagnostics
            .iter()
            .filter(|diagnostic| {
                diagnostic.severity == diagnostics::DiagnosticSeverity::Warning
                    && diagnostic.message.starts_with("unreachable branch:")
            })
            .collect();
        assert_eq!(warnings.len(), 1, "{diagnostics:?}");
        assert!(warnings[0].source_span.is_some());
        assert!(advisories.pending.lock().unwrap().additional.is_empty());
        assert!(advisories.pending.lock().unwrap().root.is_none());
        assert!(std::ptr::eq(
            diagnostics.as_ptr(),
            advisories.get().as_ptr()
        ));
        assert_eq!(advisories.get(), diagnostics);
    }

    #[test]
    fn parallel_reads_list_the_same_advisories_in_the_same_order() {
        let name = "generic_branch_contract_contradiction_exit";
        let serial = judged(name).get().to_vec();
        assert!(!serial.is_empty());
        let budget = worker_budget::ExecutionBudget::with_workers(4).unwrap();
        let parallel = budget.run(|| {
            assert_eq!(worker_budget::current_workers(), 4);
            judged(name).get().to_vec()
        });
        assert_eq!(parallel, serial);
    }

    #[test]
    fn specialization_only_advisories_remain_quiet_after_a_lazy_read() {
        let root = crate::test_pipeline::lower_entry_with_core("machine entry() {}");
        let compilation = crate::SideTableTestCompilation::from_elaboration(root);
        let (_, advisories) = crate::judge_publication(compilation, Default::default()).unwrap();
        assert!(advisories.cached.get().is_none());
        let budget = worker_budget::ExecutionBudget::with_workers(4).unwrap();
        budget.run(|| {
            let pending = advisories.pending.lock().unwrap();
            assert_eq!(pending.part_advisories().capacity(), 0);
        });
        assert!(advisories.get().is_empty());
        assert_eq!(advisories.cached.get().unwrap().capacity(), 0);
        assert!(advisories.pending.lock().unwrap().additional.is_empty());
        assert!(advisories.get().is_empty());
    }

    #[test]
    fn large_sum_match_advisories_preserve_unreachable_warnings_and_stay_bounded() {
        let build_match_source = |variant_count: usize, forbid_last: bool| {
            let mut source = String::from("data Tag [copy] {\n");
            for variant_index in 0..variant_count {
                source.push_str(&format!("    case V{variant_index}(payload: u64);\n"));
            }
            source.push_str("}\nmachine dispatch(tag: Tag) -> u64 ");
            if forbid_last {
                source.push_str(&format!("requires !(tag in Tag::V{}) ", variant_count - 1));
            }
            source.push_str("{\n    transition tag {\n");
            for variant_index in 0..variant_count {
                source.push_str(&format!(
                    "        Tag::V{variant_index} {{ payload }} -> payload ^ {}u64,\n",
                    variant_index + 1
                ));
            }
            source.push_str("    }\n}\nmachine entry() {\n");
            source.push_str("    let first: u64 = dispatch(Tag::V0 { payload: 10u64 });\n");
            let second_variant = if forbid_last { 1 } else { variant_count - 1 };
            source.push_str(&format!(
                "    _ = dispatch(Tag::V{second_variant} {{ payload: first }});\n}}\n"
            ));
            source
        };

        let check_advisories = |source: &str| {
            let lowered = crate::test_pipeline::lower_entry_with_core(source);
            let compilation = crate::SideTableTestCompilation {
                program: terminal_check_tables::TerminalCompilation::Prepared(
                    terminal_check_tables::compilation::PreparedCompilation {
                        root_purpose: terminal_check_tables::RootPurpose::Execution,
                        synchronization_providers: Vec::new(),
                        closure: Ok(lowered),
                        further: Vec::new(),
                        arrivals: Vec::new(),
                        forms: Vec::new(),
                        witnesses: Vec::new(),
                        specializations: arena::IdTable::default(),
                        selection_witnesses: Vec::new(),
                        mathematics: Default::default(),
                    },
                ),
            };
            let (_, advisories) = crate::judge_publication(compilation, Default::default())
                .expect("valid large sum match should pass Stage 06");
            advisories.get().to_vec()
        };

        // 200-arm reachable sum match must materialize advisories cleanly with 0 warnings.
        let reachable_source = build_match_source(200, false);
        let reachable_advisories = check_advisories(&reachable_source);
        assert!(
            reachable_advisories.is_empty(),
            "expected no warnings for reachable 200-arm sum match, got: {reachable_advisories:?}"
        );

        // 64-arm sum match with a precondition ruling out V63 must still emit
        // the exact unreachable-branch warning (proving zero semantic weakening).
        let unreachable_source = build_match_source(64, true);
        let unreachable_advisories = check_advisories(&unreachable_source);
        assert!(
            unreachable_advisories
                .iter()
                .any(|diagnostic| diagnostic.message.contains("unreachable branch:")),
            "expected unreachable branch warning for ruled-out V63 arm, got: {unreachable_advisories:?}"
        );
    }
}
