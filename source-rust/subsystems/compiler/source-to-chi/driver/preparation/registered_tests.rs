// Resolve the satisfiers and adapters of Build-registered tests in the Product's declaration index.

use crate::compile_product::{ProductNames, collect_root_bindings_from_side_tables};
use crate::declaration_selection::ProductEntryBinding;
use diagnostics::{Diagnostic, DriverRefusalKind};
use prepared_source::side_table::{PreparedSideTable, SpecId};
pub use source_declarations::declaration_selection::{
    TestEnginePolicy, TestEngineSelection, TestExpectations, TestFileExpectation,
    TestInvocationInputs, TestTargetEngines,
};
use symbol_resolved_trees::side_table::SymbolId;
use symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram;
use syntax_trees::item::{Item, TypeParameter, TypeParameterKind};

#[derive(Clone, Default)]
pub struct TestSelection {
    pub groups: Vec<String>,
    pub tags: Vec<String>,
    pub excluded_tags: Vec<String>,
}

impl TestSelection {
    pub fn is_empty(&self) -> bool {
        self.groups.is_empty() && self.tags.is_empty() && self.excluded_tags.is_empty()
    }
}

/// Index the selected Product declarations without checking disabled tests.
pub fn index_test_declarations(
    source: &crate::StageSource<'_>,
    timings: &mut crate::CompileTimings,
) -> Result<symbol_resolved_trees::side_table::ResolvedSyntaxProgram, Vec<Diagnostic>> {
    let request = crate::SideTablePipelineRequest::from_stage_source(source, None, timings)?;
    let indexed =
        syntax_trees_to_symbol_resolved_trees::index_product_declarations(request.resolution);
    if !indexed.is_ok() {
        return Err(crate::driver::side_table_pipeline::resolution_diagnostics(
            &indexed,
            Some(&source.parsed.files),
        ));
    }
    Ok(indexed)
}

/// A registered invocation is rooted at the exact satisfier, optionally
/// wrapped in a generic adapter from the same Build registration.
pub struct TestBinding {
    pub test: ProductEntryBinding,
    pub adapter: Option<ProductEntryBinding>,
}

impl TestBinding {
    pub fn entry(&self) -> &ProductEntryBinding {
        self.adapter.as_ref().unwrap_or(&self.test)
    }

    pub(crate) fn resolve(
        &self,
        typed: &TypedSyntaxProgram,
        sources: &crate::source_inputs::SourceMap,
    ) -> Result<ResolvedTest, Vec<Diagnostic>> {
        let symbol = |binding| {
            let roots = collect_root_bindings_from_side_tables(
                &typed.ast,
                &typed.dense_index,
                &typed.resolved,
                ProductNames {
                    sources,
                    resolved: &typed.resolved,
                },
                std::slice::from_ref(binding),
            )?;
            let [root] = roots.as_slice() else {
                return Err(vec![Diagnostic::error("test requires one entry binding")]);
            };
            Ok(root.implementation_symbol)
        };
        let test = symbol(&self.test)?;
        let adapter = self.adapter.as_ref().map(symbol).transpose()?;
        if let Some(adapter) = adapter {
            let machine = typed
                .ast
                .root_item_handles()
                .iter()
                .find_map(|&item| {
                    let Item::Machine(machine) = typed.ast.root_item(item) else {
                        return None;
                    };
                    (typed.resolved.item_symbol(&typed.dense_index, item) == Some(adapter))
                        .then_some(machine)
                })
                .ok_or_else(|| {
                    vec![Diagnostic::error(
                        "registered test adapter has no machine declaration",
                    )]
                })?;
            let parameters = typed.ast.items.type_parameters(machine.type_parameters);
            let callable = match parameters {
                [
                    TypeParameter {
                        kind: TypeParameterKind::Machine { .. },
                        ..
                    },
                ] => true,
                [
                    TypeParameter {
                        kind: TypeParameterKind::Const { type_reference },
                        ..
                    },
                ] => {
                    type_reference.is_valid()
                        && typed
                            .dense_index
                            .type_reference_slot(*type_reference)
                            .and_then(|slot| typed.typed.type_reference_type(slot))
                            .and_then(|ty| typed.typed.type_pool.row(ty))
                            .is_some_and(|row| {
                                row.kind == typed_trees::side_table::TypeKind::Machine
                            })
                }
                _ => false,
            };
            if machine.bodyless || !callable {
                return Err(vec![Diagnostic::error(format!(
                    "test adapter `{}` must define a body and take one static machine parameter",
                    machine.name.as_str(&typed.ast)
                )).with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid).with_source_span(machine.name.source_span())]);
            }
        }
        Ok(ResolvedTest { test, adapter })
    }
}

pub(crate) struct ResolvedTest {
    pub test: SymbolId,
    pub adapter: Option<SymbolId>,
}

impl ResolvedTest {
    pub(crate) fn adapter_request(
        &self,
    ) -> Option<typed_trees_to_prepared_typed_trees::CallableAdapterRequest> {
        Some(
            typed_trees_to_prepared_typed_trees::CallableAdapterRequest {
                adapter_symbol_id: self.adapter?.raw(),
                target_symbol_id: self.test.raw(),
            },
        )
    }

    pub(crate) fn entry_spec(
        &self,
        prepared: &PreparedSideTable,
    ) -> Result<SpecId, Vec<Diagnostic>> {
        let direct = crate::driver::side_table_pipeline::entry_specialization_for_symbol(
            prepared, self.test,
        )?;
        let Some(adapter) = self.adapter else {
            return Ok(direct);
        };
        let selected = [prepared_source::side_table::encode_spec_callable(direct)];
        prepared
            .specs
            .iter()
            .enumerate()
            .find_map(|(slot, spec)| {
                let id = SpecId::from_zero_based(slot);
                (!spec.is_nested
                    && spec.declaration_symbol_id == adapter.raw()
                    && prepared.specialization_type_args(id) == selected)
                    .then_some(id)
            })
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "source preparation lost the selected test adapter specialization",
                    )
                    .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
                ]
            })
    }
}

pub(crate) fn verify_adapter(
    binding: &TestBinding,
    module: &terminal_psi::TerminalModule,
    entry: semantic_vocabulary::MachineId,
    selected: Option<semantic_vocabulary::MachineId>,
) -> Result<(), Vec<Diagnostic>> {
    use crate::declaration_selection::RootBindingSelection;
    use terminal_semantics::control_graph::{InvocationOnReturn, invocation_on_return};
    let Some(adapter) = binding.adapter.as_ref() else {
        return Ok(());
    };
    let (RootBindingSelection::AuthoredPath(path), RootBindingSelection::Described(test)) =
        (&adapter.implementation, &binding.test.implementation)
    else {
        return Err(vec![Diagnostic::error(
            "invalid adapter and test entry bindings",
        )]);
    };
    let refuse = |why: &str| {
        vec![
            Diagnostic::error(format!(
                "test adapter `{}` {why} selected test `{}`",
                path.rsplit("::").next().unwrap_or(path),
                test.machine_name
            ))
            .with_refusal_kind(DriverRefusalKind::TestAdapterInvocationUnproved)
            .with_source_span(adapter.source_span),
        ]
    };
    let selected = selected.ok_or_else(|| refuse("does not invoke"))?;
    match invocation_on_return(module, entry, selected).map_err(|why| {
        vec![
            Diagnostic::error(format!(
                "internal compiler error: cannot verify test adapter control flow: {why:?}"
            ))
            .with_refusal_kind(DriverRefusalKind::RegisteredTestInvalid),
        ]
    })? {
        InvocationOnReturn::Required => Ok(()),
        InvocationOnReturn::Bypassed => Err(refuse("can return without invoking")),
        InvocationOnReturn::Unreached => Err(refuse("does not invoke")),
    }
}
