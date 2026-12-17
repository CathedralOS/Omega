//! Native bindings a Build made: `Build::bind_native::<Requirement>(builder, target,
//! locator)` says where one boundary requirement is found on one target
//! (`wiki/spec/build/foreign_bindings.md`). The Build names the requirement
//! without running anything of the Product, so it is held to the Product
//! here, when the Product is typed.
//!
//! Three steps share one reading of the request (`requirement`):
//!
//! - `collect` admits the bindings of the package being compiled.
//! - `capture_package_intents` turns a package's bindings into rows it hands
//!   to the packages that depend on it: the requirement as the source that
//!   declares it, and each executed binding as a target and a locator.
//! - `collect_captured` finds those requirements again in a consumer's own
//!   typing of that source and states the bindings there.
//!
//! Applied requirements retain their prepared operand through each step.
//! Package capture keeps its original declaration and complete argument graph;
//! receiving it must reconstruct the same canonical closed header.

use crate::declaration_selection::BuildOperation;
use crate::declaration_selection::CapturedNativeIntent;
use crate::declaration_selection::ExecutedNativeBinding;
#[cfg(test)]
use crate::declaration_selection::NativeBindingFormation;
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::PackageKeyIdentity;
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

use retained_product_selections::CapturedNativeDeclaration;

/// Side-table counterpart of [`NativeBindingSelection`] anchored to Stage 02
/// [`SymbolId`]s rather than legacy `TypedTrees` `SymbolHandle`s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableNativeBindingSelection {
    pub supplier_package: Option<PackageKeyIdentity>,
    pub target: semantic_vocabulary::source_selections::ProductTarget,
    pub resolved: ResolvedRequirement,
    pub locator: semantic_vocabulary::NativeBindingLocator,
    pub source_span: source_text::SourceSpan,
    pub(in super::super) origin: NativeBindingOrigin,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(in super::super) enum NativeBindingOrigin {
    Local {
        request: std::sync::Arc<crate::declaration_selection::ProductDeclarationRequest>,
        author: source_text::SourceSpan,
    },
    Captured {
        source: crate::declaration_selection::NativeBindingSource,
        requirement_identity: String,
        service_declaration: [u8; 32],
    },
}

use prepared_typed_trees_to_lowered_program::side_table_lowering::{
    BoundaryRequirement, BoundaryServiceFact,
};
use source_text::{SourceId, SourceSpan};
use std::sync::Arc;

/// Resolve source spellings only at admission. A captured declaration instead
/// rejoins the exact source instance and method span in the consumer's arena.
pub(in super::super) struct BoundaryServices<'syntax> {
    pub(in super::super) syntax: &'syntax SyntaxTrees,
    pub(in super::super) dense: &'syntax DenseSyntaxIndex,
    pub(in super::super) resolved: &'syntax ResolvedSideTable,
    pub(in super::super) files: &'syntax crate::source_inputs::SourceMap,
    facts: Vec<Option<Arc<BoundaryServiceFact>>>,
}

impl<'syntax> BoundaryServices<'syntax> {
    pub(in super::super) fn new(
        syntax: &'syntax SyntaxTrees,
        dense: &'syntax DenseSyntaxIndex,
        resolved: &'syntax ResolvedSideTable,
        files: &'syntax crate::source_inputs::SourceMap,
    ) -> Self {
        Self {
            syntax,
            dense,
            resolved,
            files,
            facts: Vec::new(),
        }
    }

    pub(in super::super) fn named(
        &mut self,
        target: Option<SourceId>,
        path: &str,
    ) -> Result<ResolvedRequirement, &'static str> {
        let semantic_vocabulary::RequirementName {
            owner,
            method: member,
        } = semantic_vocabulary::RequirementName::parse(path)
            .ok_or("expected a boundary requirement")?;
        self.resolve(target, |name, signature, _| {
            name == owner && signature == member
        })
    }

    fn operand(
        &mut self,
        operand: &crate::declaration_selection::ProductDeclarationOperand,
    ) -> Result<ResolvedRequirement, &'static str> {
        let names = crate::compile_product::ProductNames {
            sources: self.files,
            resolved: self.resolved,
        };
        let (target, path) = names.resolve(operand.source_span.source_id, &operand.path)?;
        self.named(target, path)
    }

    fn resolve(
        &mut self,
        target: Option<SourceId>,
        matches: impl Fn(&str, &str, SourceSpan) -> bool,
    ) -> Result<ResolvedRequirement, &'static str> {
        let syntax = self.syntax;
        let mut found = None;
        for &handle in syntax.root_item_handles() {
            let Item::Trait(definition) = syntax.root_item(handle) else {
                continue;
            };
            let source = definition.name.source_span().source_id;
            if !definition.is_boundary
                || target.is_some_and(|expected| expected != source)
                || !self.files.source_is_selected(source)
                || !self.files.get(source).is_some_and(|file| {
                    file.dependency_scope == source_provenance::DependencyScope::Product
                })
            {
                continue;
            }
            for &signature in syntax.items.state_signatures(definition.machines) {
                let method = syntax.items.state_signature(signature);
                let span = method.name.source_span();
                if span.source_id != source
                    || !matches(
                        definition.name.as_str(syntax),
                        method.name.as_str(syntax),
                        span,
                    )
                {
                    continue;
                }
                let owner = self
                    .resolved
                    .item_symbol(self.dense, handle)
                    .ok_or("unresolved boundary trait")?;
                if found
                    .replace((BoundaryRequirement { owner, signature }, span, definition))
                    .is_some()
                {
                    return Err("ambiguous boundary requirement");
                }
            }
        }
        let (requirement, span, definition) = found.ok_or("missing boundary requirement")?;
        let index = requirement.owner.zero_based_index();
        if self.facts.len() <= index {
            self.facts.resize_with(index + 1, || None);
        }
        let fact = &mut self.facts[index];
        if fact.is_none() {
            *fact = Some(Arc::new(BoundaryServiceFact::new(
                syntax,
                requirement.owner,
                definition,
            )?));
        }
        let service = fact.as_ref().ok_or("missing boundary service")?.clone();
        service
            .method(requirement)
            .ok_or("missing boundary method")?;
        let member = self
            .resolved
            .boundary_member(requirement.signature)
            .ok_or("missing boundary member symbol")?;
        Ok(ResolvedRequirement {
            requirement,
            member,
            span,
            service,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedRequirement {
    pub requirement: BoundaryRequirement,
    pub member: symbol_resolved_trees::side_table::SymbolId,
    pub span: SourceSpan,
    pub service: Arc<BoundaryServiceFact>,
}

impl ResolvedRequirement {
    pub fn identity(&self) -> &str {
        self.service
            .identity(self.requirement)
            .expect("admitted boundary method")
    }
}

/// Side-table counterpart of `collect`: admits executed `Build::bind_native`
/// requests directly over frozen `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`,
/// with zero `TypedTrees` dependency.
pub(in super::super) fn collect_native_bindings_from_side_tables(
    services: &mut BoundaryServices<'_>,
    supplier_package: Option<PackageKeyIdentity>,
    executed: &[ExecutedNativeBinding],
) -> Result<Vec<SideTableNativeBindingSelection>, Vec<Diagnostic>> {
    let mut selections = Vec::with_capacity(executed.len());
    for event in executed {
        let request = event.request.as_ref();
        request.validate_shape().map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(request.source_span),
            ]
        })?;
        if request.operation != BuildOperation::NativeBinding {
            return Err(vec![
                Diagnostic::error("native binding has the wrong designated operation")
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(request.source_span),
            ]);
        }
        let [operand] = request.operands.as_ref() else {
            return Err(vec![
                Diagnostic::error("native binding lost its exact requirement operand")
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(request.source_span),
            ]);
        };
        let Ok(resolved) = services.operand(operand) else {
            return Err(vec![
                Diagnostic::error(format!(
                    "native binding operand `{}` does not resolve to one visible Product boundary requirement",
                    operand.path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(operand.source_span),
            ]);
        };
        if selections
            .iter()
            .any(|existing: &SideTableNativeBindingSelection| {
                existing.target == event.target
                    && existing.resolved.requirement == resolved.requirement
            })
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "native binding for `{}` on target `{}` was selected more than once",
                    operand.path,
                    event.target.canonical_name()
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingConflict)
                .with_source_span(request.source_span),
            ]);
        }
        selections.push(SideTableNativeBindingSelection {
            supplier_package,
            target: event.target,
            resolved,
            locator: event.locator.clone(),
            source_span: request.source_span,
            origin: NativeBindingOrigin::Local {
                request: std::sync::Arc::clone(&event.request),
                author: event.selecting_machine,
            },
        });
    }
    Ok(selections)
}

/// Side-table counterpart of `collect_captured`: rejoins captured dependency
/// native binding intents directly over frozen `SyntaxTrees` + `ResolvedSideTable`
/// + `SourceMap`, with zero `TypedTrees` dependency.
pub(in super::super) fn collect_captured_from_side_tables(
    services: &mut BoundaryServices<'_>,
    declarations: &[CapturedNativeDeclaration],
    intents: &[CapturedNativeIntent],
) -> Result<Vec<SideTableNativeBindingSelection>, Vec<Diagnostic>> {
    let mut selections = Vec::with_capacity(intents.len());
    for intent in intents {
        let Some(captured) = declarations.get(intent.declaration as usize) else {
            return Err(vec![
                Diagnostic::error(
                    "captured native binding intent references a missing declaration",
                )
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            ]);
        };
        let invalid = |reason: &str| {
            vec![
                Diagnostic::error(format!(
                    "captured native binding `{}`: {reason}",
                    captured.requirement_identity
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            ]
        };
        let mut instances = services.files.selected_files().filter(|file| {
            file.dependency_scope == source_provenance::DependencyScope::Product
                && file.continues_capture_of(captured.requirement.source())
        });
        let Some(instance) = instances.next() else {
            continue;
        };
        if instances.next().is_some() || captured.requirement.kind() != symbols::SymbolKind::State {
            return Err(invalid("expected one admitted requirement source"));
        }
        let resolved = services
            .resolve(Some(instance.source_id), |_, _, span| {
                span.span == captured.requirement.span()
            })
            .map_err(invalid)?;
        let identity = if let Some(application) = &captured.application {
            crate::compile_product::retained_application::reanchor_retained_application_for_receiving_sources(
                application,
                services.files,
                &captured.source.requirement_path,
                source_provenance::DependencyScope::Product,
            ).map_err(|diagnostic| vec![diagnostic])?;
            application.identity.as_str()
        } else {
            resolved.identity()
        };
        if captured.requirement_identity != identity
            || captured.service_declaration != resolved.service.commitment()
        {
            return Err(invalid(
                "requirement identity or service commitment changed",
            ));
        }
        selections.push(SideTableNativeBindingSelection {
            supplier_package: Some(captured.source.producer.package),
            target: intent.target,
            resolved,
            locator: intent.locator.clone(),
            source_span: source_text::SourceSpan::default(),
            origin: NativeBindingOrigin::Captured {
                source: captured.source.clone(),
                requirement_identity: captured.requirement_identity.clone(),
                service_declaration: captured.service_declaration,
            },
        });
    }
    Ok(selections)
}

/// Captured native binding declaration anchored to a Stage 02 [`SymbolId`]
/// rather than a legacy `TypedTrees` `SymbolHandle`.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg(test)]
pub struct SideTableCapturedNativeDeclaration {
    pub package: PackageKeyIdentity,
    pub requirement: BoundaryRequirement,
    pub service_commitment: [u8; 32],
    pub source_span: source_text::SourceSpan,
}

/// Side-table counterpart of `capture_package_intents`: validates native binding
/// formations and executed selections directly over frozen `SyntaxTrees` +
/// `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees` dependency.
#[cfg(test)]
pub fn capture_package_intents_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    package: PackageKeyIdentity,
    formations: &[NativeBindingFormation],
    executed: &[ExecutedNativeBinding],
) -> Result<
    (
        Vec<SideTableCapturedNativeDeclaration>,
        Vec<SideTableNativeBindingSelection>,
    ),
    Vec<Diagnostic>,
> {
    if formations.is_empty() && executed.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut services = BoundaryServices::new(syntax, dense_index, resolved, sources);
    let mut declarations = Vec::with_capacity(formations.len());
    for formation in formations {
        formation.seal(package).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            ]
        })?;
        let [operand] = formation.request.operands.as_ref() else {
            return Err(vec![
                Diagnostic::error("expected one native requirement")
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            ]);
        };
        let resolved = services.operand(operand).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(formation.request.source_span),
            ]
        })?;
        declarations.push(SideTableCapturedNativeDeclaration {
            package,
            requirement: resolved.requirement,
            service_commitment: resolved.service.commitment(),
            source_span: formation.request.source_span,
        });
    }
    let intents = collect_native_bindings_from_side_tables(&mut services, Some(package), executed)?;
    Ok((declarations, intents))
}

#[cfg(test)]
mod side_table_commitment_tests {
    use super::*;
    use crate::source_inputs::SourceMap;
    use std::path::Path;
    use std::sync::Arc;

    #[test]
    fn captured_binding_rejoins_only_the_aliased_package_and_exact_method() {
        use crate::declaration_selection::{NativeBindingSource, ProductDeclarationOperand};
        use semantic_vocabulary::source_selections::{NativeBindingProducer, ProductTarget};
        let mut files = SourceMap::default();
        let mut add = |root: &str, digest| {
            files.add_checked_instance(
            Path::new(root).join("clock.omg"),
            "public boundary trait Clock { machine now() -> u64 reaches none; machine after() reaches none; }",
            root.into(), PackageKeyIdentity::from_digest([digest;32]), source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base, source_provenance::DependencyScope::Product,
        ).source_id
        };
        let first = add("first", 1);
        let second = add("second", 2);
        let parsed =
            crate::ParsedStageSources::parse(Arc::new(files.clone()), vec![first, second], vec![])
                .unwrap();
        let mut request = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(
            Arc::unwrap_or_clone(parsed.syntax.trees),
        );
        request.sources = Some(Arc::new(files.clone()));
        request.top_level_bindings = vec![
            crate::source_symbols::SourceScopedTopLevelBinding::file_import(first, second, "other"),
        ];
        let indexed = syntax_trees_to_symbol_resolved_trees::index_product_declarations(request);
        assert!(indexed.is_ok());
        let mut services = BoundaryServices::new(
            &indexed.ast,
            &indexed.dense_index,
            &indexed.side_table,
            &files,
        );
        let operand = ProductDeclarationOperand {
            path: "|other|::Clock::now".into(),
            application: None,
            source_span: SourceSpan::new(first, source_text::Span::new(0, 1)),
        };
        let selected = services.operand(&operand).unwrap();
        assert_eq!(selected.span.source_id, second);
        let missing = ProductDeclarationOperand {
            path: "|missing|::Clock::now".into(),
            ..operand.clone()
        };
        assert!(services.operand(&missing).is_err());
        assert!(services.named(None, "Clock::now").is_err());
        let collision = services.named(Some(first), "Clock::now").unwrap();
        assert_ne!(selected.requirement.owner, collision.requirement.owner);
        let other_method = services.named(Some(second), "Clock::after").unwrap();
        assert_ne!(selected.requirement, other_method.requirement);
        assert!(Arc::ptr_eq(&selected.service, &other_method.service));
        let declaration = CapturedNativeDeclaration {
            source: NativeBindingSource {
                producer: NativeBindingProducer {
                    package: files.get(second).unwrap().package_identity.unwrap(),
                    declaration_path: "build".into(),
                    callable_identity: "build(@mutable Build)".into(),
                },
                requirement_path: operand.path,
                source_occurrence_digest: [3; 32],
                resolution_stratum: source_admission::SourceResolutionStratum::Base,
            },
            requirement: source_admission::RetainedDeclaration::from_retained_parts(
                files.get(second).unwrap().clone(),
                selected.span.span,
                symbols::SymbolKind::State,
            )
            .unwrap(),
            requirement_identity: selected.identity().to_owned(),
            service_declaration: selected.service.commitment(),
            application: None,
            dependency_alias: None,
        };
        let intents = [CapturedNativeIntent {
            declaration: 0,
            target: ProductTarget::LinuxX86_64,
            locator: semantic_vocabulary::NativeBindingLocator::Syscall { number: 1 },
        }];
        let bindings = collect_captured_from_side_tables(
            &mut services,
            std::slice::from_ref(&declaration),
            &intents,
        )
        .unwrap();
        assert_eq!(bindings[0].resolved.requirement, selected.requirement);
        let lowered = [super::super::super::LoweredRequirement {
            service: semantic_vocabulary::ServiceId::new(1).unwrap(),
            requirement: collision.requirement,
            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
        }];
        assert_eq!(
            super::super::super::lowered_boundary(&lowered, bindings[0].resolved.requirement)
                .unwrap(),
            None
        );
        let mut changed = declaration;
        changed.service_declaration[0] ^= 1;
        assert!(collect_captured_from_side_tables(&mut services, &[changed], &intents).is_err());
    }

    #[test]
    fn side_table_service_commitments_and_package_intents_validate_and_fail_closed() {
        let mut files = SourceMap::default();
        let pkg = PackageKeyIdentity::from_digest([0x31; 32]).unwrap();
        let src = "public boundary trait Clock { machine now() -> u64 reaches Clock; }
public machine main() -> u64 { 0u64 }";
        let source_id = files
            .add_checked_instance(
                Path::new("pkg/main.omg").to_path_buf(),
                src,
                "pkg".into(),
                Some(pkg),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let parsed =
            crate::ParsedStageSources::parse(Arc::new(files.clone()), vec![source_id], vec![])
                .unwrap();
        let syntax = Arc::unwrap_or_clone(parsed.syntax.trees);
        let mut req = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
        req.sources = Some(Arc::new(files.clone()));
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(req);
        assert!(resolved.is_ok());

        let mut services = BoundaryServices::new(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
        );
        let first = services.named(None, "Clock::now").unwrap();
        let second = services.named(None, "Clock::now").unwrap();
        assert!(Arc::ptr_eq(&first.service, &second.service));
        assert_ne!(first.service.commitment(), [0; 32]);
        assert!(services.named(None, "main::now").is_err());
        assert!(services.named(None, "foreign::Clock::now").is_err());

        // Empty formations + executed intents succeed cleanly.
        let (decls, intents) = capture_package_intents_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            pkg,
            &[],
            &[],
        )
        .expect("empty intents capture succeeds");
        assert!(decls.is_empty() && intents.is_empty());
    }
}
