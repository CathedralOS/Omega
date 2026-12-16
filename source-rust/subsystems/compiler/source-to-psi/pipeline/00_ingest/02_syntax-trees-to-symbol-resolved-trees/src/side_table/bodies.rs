//! Pass 2 of Stage 02's additive side-table resolver: resolve type references,
//! declaration headers, statements, locals, expressions, patterns, and call routes
//! directly into [`ResolvedSideTable`] over frozen [`SyntaxTrees`].

use super::declarations::item_source_id;
use super::symbols::{
    NS_CONFORMANCE, NS_DOMAIN, NS_FIELD, NS_MATHEMATICAL, NS_TYPE, NS_VALUE, QualifiedNameLookup,
    SideTableSymbolIndex, SideTableSymbolKind,
};
use crate::source_symbols::is_builtin_type_spelling;
use source_text::{SourceId, SourceSpan};
use symbol_resolved_trees::side_table::{
    CallRoute, CallRouteKind, ResolveRefusalKind, ResolvedSyntaxProgram, SymbolId,
};
use syntax_trees::expression::{
    ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern, StaticMachineArgument,
    TableCallExpression, TableDestructurePattern, TableStructLiteral,
};
use syntax_trees::item::{
    CapabilityContract, CapabilityContractKind, CapabilityMember, ConformanceMember, DataMember,
    Item, ItemHandle, Machine, MachineParameterContract, MathematicalDefinitionBody,
    MathematicalTypeHandle, MathematicalTypeNode, ProofFact, StateSignature, TypeParameterKind,
};
use syntax_trees::statement::{StatementHandle, StatementNode, TransitionGuardNode};
use syntax_trees::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};

pub(crate) fn resolve_all_bodies(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
) {
    // First link type aliases to their nominal target symbols and conformances to their
    // trait symbols so `Alias::Variant` and inherited trait default methods (`Chosen::floor`)
    // resolve cleanly during body traversal.
    let root_items: Vec<ItemHandle> = program.ast.root_item_handles().to_vec();
    for &item_handle in &root_items {
        match program.ast.root_item(item_handle).clone() {
            Item::TypeAlias(alias) => {
                if let Some(alias_symbol) = program.item_symbol(item_handle) {
                    let source_id = alias.name.source_span().source_id;
                    let expansion = if alias.authored_expansion.is_valid() {
                        alias.authored_expansion
                    } else {
                        alias.expansion
                    };
                    if let Some(target_symbol) =
                        resolve_type_reference(program, symbols, alias_symbol, source_id, expansion)
                        && let Some(record) = symbols.record_mut(alias_symbol)
                    {
                        record.alias_target_symbol = Some(target_symbol);
                    }
                    if alias.expansion.is_valid() && alias.expansion != expansion {
                        resolve_type_reference(
                            program,
                            symbols,
                            alias_symbol,
                            source_id,
                            alias.expansion,
                        );
                    }
                }
            }
            Item::Conformance(conformance) => {
                if let Some(conf_symbol) = program.item_symbol(item_handle) {
                    let source_id = conformance.trait_name.source_span().source_id;
                    let trait_text = conformance.trait_name.as_str(&program.ast).to_owned();
                    if !trait_text.is_empty() {
                        let segments: Vec<&str> = trait_text.split("::").collect();
                        if let QualifiedNameLookup::Resolved { symbol, .. } = symbols
                            .resolve_qualified_path(
                                &program.side_table,
                                conf_symbol,
                                source_id,
                                &segments,
                                NS_TYPE | NS_CONFORMANCE,
                            )
                            && let Some(record) = symbols.record_mut(conf_symbol)
                        {
                            record.alias_target_symbol = Some(symbol);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    for item_handle in root_items {
        let source_id = item_source_id(&program.ast, program.ast.root_item(item_handle));
        let module_scope = symbols.ensure_source_module(source_id);
        resolve_item_body(program, symbols, module_scope, item_handle);
    }

    let math_defs = program.ast.root_mathematical_definition_handles().to_vec();
    for math_handle in math_defs {
        let definition = program
            .ast
            .root_mathematical_definition(math_handle)
            .clone();
        let source_id = definition.name.source_span().source_id;
        let module_scope = symbols.ensure_source_module(source_id);
        let name_id = symbols.intern_identifier(&program.ast, &definition.name);
        let scope = symbols
            .find_direct_child_in_namespace(module_scope, name_id, NS_MATHEMATICAL)
            .unwrap_or(module_scope);

        resolve_type_parameter_types(
            program,
            symbols,
            scope,
            source_id,
            definition.type_parameters,
        );
        let param_handles = program
            .ast
            .items
            .mathematical_parameters(definition.parameters)
            .to_vec();
        for param_handle in param_handles {
            let parameter = program
                .ast
                .items
                .mathematical_parameter(param_handle)
                .clone();
            resolve_mathematical_type(program, symbols, scope, source_id, parameter.ty);
            let param_name = symbols.intern_identifier(&program.ast, &parameter.name);
            symbols.insert_symbol(
                SideTableSymbolKind::GenericConstParam,
                Some(scope),
                param_name,
                source_id,
                false,
                None,
            );
        }
        resolve_mathematical_type(program, symbols, scope, source_id, definition.result);
        match definition.body {
            MathematicalDefinitionBody::Definition(expr) => {
                resolve_expression(program, symbols, scope, source_id, expr, false);
            }
            MathematicalDefinitionBody::DependentArrow { binders, body } => {
                let arrow_scope = symbols.insert_symbol(
                    SideTableSymbolKind::BlockScope,
                    Some(scope),
                    0,
                    source_id,
                    false,
                    None,
                );
                let binder_handles = program.ast.items.mathematical_parameters(binders).to_vec();
                for binder_handle in binder_handles {
                    let binder = program
                        .ast
                        .items
                        .mathematical_parameter(binder_handle)
                        .clone();
                    resolve_mathematical_type(program, symbols, arrow_scope, source_id, binder.ty);
                    let binder_name = symbols.intern_identifier(&program.ast, &binder.name);
                    symbols.insert_symbol(
                        SideTableSymbolKind::Parameter,
                        Some(arrow_scope),
                        binder_name,
                        source_id,
                        false,
                        None,
                    );
                }
                resolve_expression(program, symbols, arrow_scope, source_id, body, false);
            }
            MathematicalDefinitionBody::Assumption => {}
        }
    }
}

fn resolve_item_body(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    parent_scope: SymbolId,
    item_handle: ItemHandle,
) {
    let item_scope = program.item_symbol(item_handle).unwrap_or(parent_scope);
    match program.ast.root_item(item_handle).clone() {
        Item::Machine(machine) => {
            resolve_machine_body(program, symbols, item_scope, &machine);
        }
        Item::Data(data) => {
            let source_id = data.name.source_span().source_id;
            resolve_type_parameter_types(
                program,
                symbols,
                item_scope,
                source_id,
                data.type_parameters,
            );
            if let Some(generic_instance) = data.generic_instance {
                resolve_type_reference(program, symbols, item_scope, source_id, generic_instance);
            }
            resolve_conformance_bounds(
                program,
                symbols,
                item_scope,
                source_id,
                &data.conformance_bounds,
            );
            if let Some(quotient) = data.quotient {
                resolve_type_reference(program, symbols, item_scope, source_id, quotient.carrier);
                let rel_args = program
                    .ast
                    .type_references
                    .type_reference_handles(quotient.relation_arguments)
                    .to_vec();
                for arg in rel_args {
                    resolve_type_reference(program, symbols, item_scope, source_id, arg);
                }
                let rel_idents = program
                    .ast
                    .items
                    .identifier_path_members(quotient.relation)
                    .to_vec();
                if !rel_idents.is_empty() {
                    let segments_owned: Vec<String> = rel_idents
                        .iter()
                        .map(|ident| ident.as_str(&program.ast).to_owned())
                        .collect();
                    let segments: Vec<&str> = segments_owned.iter().map(String::as_str).collect();
                    let _ = symbols.resolve_qualified_path(
                        &program.side_table,
                        item_scope,
                        source_id,
                        &segments,
                        NS_VALUE | NS_MATHEMATICAL,
                    );
                }
                if let Some(equivalence) = quotient.equivalence {
                    let eq_rel_args = program
                        .ast
                        .type_references
                        .type_reference_handles(equivalence.relation_arguments)
                        .to_vec();
                    for arg in eq_rel_args {
                        resolve_type_reference(program, symbols, item_scope, source_id, arg);
                    }
                    let eq_trait_args = program
                        .ast
                        .type_references
                        .type_reference_handles(equivalence.trait_arguments)
                        .to_vec();
                    for arg in eq_trait_args {
                        resolve_type_reference(program, symbols, item_scope, source_id, arg);
                    }
                    let eq_conf_args = program
                        .ast
                        .type_references
                        .type_reference_handles(equivalence.conformance_arguments)
                        .to_vec();
                    for arg in eq_conf_args {
                        resolve_type_reference(program, symbols, item_scope, source_id, arg);
                    }
                }
            }
            if let Some(cleanup_selection) = data.cleanup_selection {
                resolve_static_machine_argument(
                    program,
                    symbols,
                    item_scope,
                    source_id,
                    &cleanup_selection,
                    NS_VALUE | NS_TYPE,
                );
            }
            let members: Vec<DataMember> = program.ast.items.data_members(data.members).to_vec();
            let mut direct_field_names: Vec<u32> = Vec::new();
            let data_field_scope = symbols.insert_symbol(
                SideTableSymbolKind::BlockScope,
                Some(item_scope),
                0,
                source_id,
                false,
                None,
            );
            for member in members {
                match member {
                    DataMember::Field(field) => {
                        let field_name_id = symbols.intern_identifier(&program.ast, &field.name);
                        direct_field_names.push(field_name_id);
                        if field.type_reference.is_valid() {
                            resolve_type_reference(
                                program,
                                symbols,
                                data_field_scope,
                                source_id,
                                field.type_reference,
                            );
                        }
                        if let Some(math_ty) = field.mathematical_type {
                            resolve_mathematical_type(
                                program,
                                symbols,
                                data_field_scope,
                                source_id,
                                math_ty,
                            );
                        }
                        symbols.insert_symbol(
                            SideTableSymbolKind::GenericConstParam,
                            Some(data_field_scope),
                            field_name_id,
                            source_id,
                            false,
                            None,
                        );
                    }
                    DataMember::Variant(variant) => {
                        let fields = program
                            .ast
                            .items
                            .data_payload_fields(variant.payload)
                            .to_vec();
                        let variant_fact_scope = symbols.insert_symbol(
                            SideTableSymbolKind::BlockScope,
                            Some(item_scope),
                            0,
                            source_id,
                            false,
                            None,
                        );
                        let self_name = symbols.names.intern("self");
                        symbols.insert_symbol(
                            SideTableSymbolKind::Parameter,
                            Some(variant_fact_scope),
                            self_name,
                            source_id,
                            false,
                            None,
                        );
                        for payload_field in fields {
                            let field_name =
                                symbols.intern_identifier(&program.ast, &payload_field.name);
                            symbols.insert_symbol(
                                SideTableSymbolKind::Parameter,
                                Some(variant_fact_scope),
                                field_name,
                                source_id,
                                false,
                                None,
                            );
                            if payload_field.type_reference.is_valid() {
                                resolve_type_reference(
                                    program,
                                    symbols,
                                    variant_fact_scope,
                                    source_id,
                                    payload_field.type_reference,
                                );
                            }
                        }
                        resolve_proof_facts(
                            program,
                            symbols,
                            variant_fact_scope,
                            source_id,
                            variant.requires_facts,
                        );
                    }
                    DataMember::Retired(_) => {}
                }
            }
            let fact_scope = symbols.insert_symbol(
                SideTableSymbolKind::BlockScope,
                Some(item_scope),
                0,
                source_id,
                false,
                None,
            );
            let self_name = symbols.names.intern("self");
            symbols.insert_symbol(
                SideTableSymbolKind::Parameter,
                Some(fact_scope),
                self_name,
                source_id,
                false,
                None,
            );
            for field_name in direct_field_names {
                symbols.insert_symbol(
                    SideTableSymbolKind::Parameter,
                    Some(fact_scope),
                    field_name,
                    source_id,
                    false,
                    None,
                );
            }
            resolve_proof_facts(program, symbols, fact_scope, source_id, data.requires_facts);
        }
        Item::Trait(trait_def) => {
            let source_id = trait_def.name.source_span().source_id;
            resolve_type_parameter_types(
                program,
                symbols,
                item_scope,
                source_id,
                trait_def.type_parameters,
            );
            resolve_conformance_bounds(
                program,
                symbols,
                item_scope,
                source_id,
                &trait_def.conformance_bounds,
            );
            if let Some(refines) = trait_def.refines {
                resolve_type_reference(program, symbols, item_scope, source_id, refines);
            }
            for clause in &trait_def.refinement_clauses {
                resolve_state_signature(program, symbols, item_scope, source_id, &clause.signature);
            }
            let parents = program
                .ast
                .type_references
                .type_reference_handles(trait_def.parents)
                .to_vec();
            for parent_type in parents {
                resolve_type_reference(program, symbols, item_scope, source_id, parent_type);
            }
            let signatures = program
                .ast
                .items
                .state_signatures(trait_def.machines)
                .to_vec();
            for sig_handle in signatures {
                let signature = program.ast.items.state_signature(sig_handle).clone();
                resolve_state_signature(program, symbols, item_scope, source_id, &signature);
            }
            let fields = program.ast.items.trait_fields(trait_def.fields).to_vec();
            for field in fields {
                if field.type_reference.is_valid() {
                    resolve_type_reference(
                        program,
                        symbols,
                        item_scope,
                        source_id,
                        field.type_reference,
                    );
                }
            }
            resolve_proof_facts(
                program,
                symbols,
                item_scope,
                source_id,
                trait_def.requires_facts,
            );
        }
        Item::TypeAlias(alias) => {
            let source_id = alias.name.source_span().source_id;
            resolve_type_parameter_types(
                program,
                symbols,
                item_scope,
                source_id,
                alias.type_parameters,
            );
            resolve_conformance_bounds(
                program,
                symbols,
                item_scope,
                source_id,
                &alias.conformance_bounds,
            );
        }
        Item::Const(constant) => {
            let source_id = constant.name.source_span().source_id;
            if constant.type_reference.is_valid() {
                resolve_type_reference(
                    program,
                    symbols,
                    parent_scope,
                    source_id,
                    constant.type_reference,
                );
            }
            let initializer = constant.value();
            if initializer.is_valid() {
                resolve_expression(
                    program,
                    symbols,
                    parent_scope,
                    source_id,
                    initializer,
                    false,
                );
            }
        }
        Item::Domain(domain) => {
            let source_id = domain.name.source_span().source_id;
            resolve_type_parameter_types(
                program,
                symbols,
                item_scope,
                source_id,
                domain.type_parameters,
            );
            if domain.target_type.is_valid() {
                resolve_type_reference(program, symbols, item_scope, source_id, domain.target_type);
            }
            let index_args = program
                .ast
                .type_references
                .type_reference_handles(domain.index_arguments)
                .to_vec();
            for arg in index_args {
                resolve_type_reference(program, symbols, item_scope, source_id, arg);
            }
            let fact_scope = symbols.insert_symbol(
                SideTableSymbolKind::BlockScope,
                Some(item_scope),
                0,
                source_id,
                false,
                None,
            );
            let self_name = symbols.names.intern("self");
            symbols.insert_symbol(
                SideTableSymbolKind::Parameter,
                Some(fact_scope),
                self_name,
                source_id,
                false,
                None,
            );
            resolve_proof_facts(program, symbols, fact_scope, source_id, domain.facts);
        }
        Item::Capability(capability) => {
            let source_id = capability.name.source_span().source_id;
            let members = program
                .ast
                .items
                .capability_members(capability.members)
                .to_vec();
            for member in members {
                match member {
                    CapabilityMember::Field(field) => {
                        if field.type_reference.is_valid() {
                            resolve_type_reference(
                                program,
                                symbols,
                                item_scope,
                                source_id,
                                field.type_reference,
                            );
                        }
                    }
                    CapabilityMember::State(state) => {
                        resolve_state_signature(
                            program,
                            symbols,
                            item_scope,
                            source_id,
                            &state.signature,
                        );
                        resolve_contracts(program, symbols, item_scope, source_id, state.contracts);
                    }
                }
            }
        }
        Item::Conformance(conformance) => {
            let source_id = conformance.trait_name.source_span().source_id;
            resolve_type_parameter_types(
                program,
                symbols,
                item_scope,
                source_id,
                conformance.type_parameters,
            );
            let trait_text = conformance.trait_name.as_str(&program.ast).to_owned();
            if !trait_text.is_empty() {
                let segments: Vec<&str> = trait_text.split("::").collect();
                if matches!(
                    symbols.resolve_qualified_path(
                        &program.side_table,
                        item_scope,
                        source_id,
                        &segments,
                        NS_TYPE | NS_CONFORMANCE,
                    ),
                    QualifiedNameLookup::NotFound | QualifiedNameLookup::UnknownMember { .. }
                ) {
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredType,
                        conformance.trait_name.source_span(),
                        None,
                        None,
                    );
                }
            }
            let trait_args = program
                .ast
                .type_references
                .type_reference_handles(conformance.trait_arguments)
                .to_vec();
            for arg in trait_args {
                resolve_generic_argument_type_reference(
                    program, symbols, item_scope, source_id, arg,
                );
            }
            let members = program
                .ast
                .items
                .conformance_members(conformance.members)
                .to_vec();
            for member in members {
                match member {
                    ConformanceMember::Machine(machine)
                    | ConformanceMember::TraitDefault { machine, .. }
                    | ConformanceMember::Synthesized(machine) => {
                        let name_id = symbols.intern_identifier(&program.ast, &machine.name);
                        let member_scope = symbols
                            .find_direct_child_by_name_and_kind(
                                item_scope,
                                name_id,
                                SideTableSymbolKind::Machine,
                            )
                            .unwrap_or(item_scope);
                        resolve_machine_body(program, symbols, member_scope, &machine);
                    }
                    ConformanceMember::Selection { target, .. } => {
                        let target_idents =
                            program.ast.items.identifier_path_members(target).to_vec();
                        if !target_idents.is_empty() {
                            let segments_owned: Vec<String> = target_idents
                                .iter()
                                .map(|ident| ident.as_str(&program.ast).to_owned())
                                .collect();
                            let segments: Vec<&str> =
                                segments_owned.iter().map(String::as_str).collect();
                            if matches!(
                                symbols.resolve_qualified_path(
                                    &program.side_table,
                                    item_scope,
                                    source_id,
                                    &segments,
                                    NS_VALUE,
                                ),
                                QualifiedNameLookup::NotFound
                                    | QualifiedNameLookup::UnknownMember { .. }
                            ) {
                                SideTableSymbolIndex::record_refusal(
                                    &mut program.side_table,
                                    ResolveRefusalKind::UndeclaredIdentifier,
                                    target_idents[0].source_span(),
                                    None,
                                    None,
                                );
                            }
                        }
                    }
                }
            }
        }
        Item::Measure(measure) => {
            let source_id = program
                .ast
                .items
                .identifier_path_members(measure.name)
                .first()
                .map_or(program.ast.source_id, |ident| ident.source_span().source_id);
            let measure_scope = symbols.insert_symbol(
                SideTableSymbolKind::BlockScope,
                Some(item_scope),
                0,
                source_id,
                false,
                None,
            );
            if measure.parameter.is_valid() {
                let param = program.ast.items.state_parameter(measure.parameter).clone();
                if param.type_reference.is_valid() {
                    resolve_type_reference(
                        program,
                        symbols,
                        measure_scope,
                        source_id,
                        param.type_reference,
                    );
                }
                let param_name = symbols.intern_identifier(&program.ast, &param.name);
                symbols.insert_symbol(
                    SideTableSymbolKind::Parameter,
                    Some(measure_scope),
                    param_name,
                    source_id,
                    false,
                    None,
                );
            }
            if measure.return_type.is_valid() {
                resolve_type_reference(
                    program,
                    symbols,
                    measure_scope,
                    source_id,
                    measure.return_type,
                );
            }
            let body_exprs = program
                .ast
                .expressions
                .expression_handles(measure.body)
                .to_vec();
            let lexicographic_owner = if measure.lexicographic {
                let name_parts = program
                    .ast
                    .items
                    .identifier_path_members(measure.name)
                    .to_vec();
                if name_parts.len() >= 2 {
                    let owner_segments_owned: Vec<String> = name_parts[..name_parts.len() - 1]
                        .iter()
                        .flat_map(|part| part.as_str(&program.ast).split("::"))
                        .map(str::to_owned)
                        .collect();
                    let owner_segments: Vec<&str> =
                        owner_segments_owned.iter().map(String::as_str).collect();
                    match symbols.resolve_qualified_path(
                        &program.side_table,
                        item_scope,
                        source_id,
                        &owner_segments,
                        NS_TYPE,
                    ) {
                        QualifiedNameLookup::Resolved { symbol, .. } => {
                            Some(symbols.follow_alias_target(symbol))
                        }
                        _ => None,
                    }
                } else {
                    None
                }
            } else {
                None
            };
            for expr in body_exprs {
                if let Some(owner_scope) = lexicographic_owner
                    && let ExpressionNode::Name {
                        members,
                        application: None,
                    } = program.ast.expressions.expression(expr).clone()
                {
                    let member_idents = program
                        .ast
                        .expressions
                        .identifier_path_members(members)
                        .to_vec();
                    if member_idents.len() == 1 {
                        let field_text = member_idents[0].as_str(&program.ast);
                        if let Some(field_name_id) = symbols.names.lookup(field_text)
                            && let Some(field_sym) = symbols.find_direct_child_in_namespace(
                                owner_scope,
                                field_name_id,
                                NS_FIELD,
                            )
                        {
                            program.bind_expression_symbol(expr, field_sym);
                            continue;
                        }
                    }
                }
                resolve_expression(program, symbols, measure_scope, source_id, expr, false);
            }
        }
        Item::Proposition(proposition) => {
            let source_id = proposition.name.source_span().source_id;
            resolve_type_parameter_types(
                program,
                symbols,
                item_scope,
                source_id,
                proposition.type_parameters,
            );
            let param_handles = program
                .ast
                .items
                .state_parameters(proposition.parameters)
                .to_vec();
            for param_handle in param_handles {
                let param = program.ast.items.state_parameter(param_handle).clone();
                if param.type_reference.is_valid() {
                    resolve_type_reference(
                        program,
                        symbols,
                        item_scope,
                        source_id,
                        param.type_reference,
                    );
                }
            }
        }
        Item::Use(_) | Item::Package(_) => {}
    }
}

fn resolve_machine_body(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    machine_scope: SymbolId,
    machine: &Machine,
) {
    let source_id = machine.name.source_span().source_id;
    resolve_type_parameter_types(
        program,
        symbols,
        machine_scope,
        source_id,
        machine.type_parameters,
    );
    resolve_conformance_bounds(
        program,
        symbols,
        machine_scope,
        source_id,
        &machine.conformance_bounds,
    );

    let reaches = program
        .ast
        .type_references
        .type_reference_handles(machine.service_reaches)
        .to_vec();
    for reach in reaches {
        resolve_service_reach_reference(program, symbols, machine_scope, source_id, reach);
    }

    let state_handles = program.ast.items.state_handles(machine.states).to_vec();
    let mut entry_state_scope: Option<SymbolId> = None;

    for (state_ordinal, state_handle) in state_handles.into_iter().enumerate() {
        let state = program.ast.items.state(state_handle).clone();
        let state_name_id = symbols.intern_identifier(&program.ast, &state.name);
        let state_scope = symbols
            .find_direct_child_by_name_and_kind(
                machine_scope,
                state_name_id,
                SideTableSymbolKind::State,
            )
            .unwrap_or_else(|| {
                symbols.insert_symbol(
                    SideTableSymbolKind::State,
                    Some(machine_scope),
                    state_name_id,
                    source_id,
                    false,
                    None,
                )
            });
        if state_ordinal == 0 {
            entry_state_scope = Some(state_scope);
        }

        // Resolve and register state parameters (rejecting duplicate parameter names).
        let param_handles = program
            .ast
            .items
            .state_parameters(state.parameters)
            .to_vec();
        for param_handle in param_handles {
            let param = program.ast.items.state_parameter(param_handle).clone();
            if param.type_reference.is_valid() {
                resolve_type_reference(
                    program,
                    symbols,
                    state_scope,
                    source_id,
                    param.type_reference,
                );
            }
            let param_name_id = symbols.intern_identifier(&program.ast, &param.name);
            if let Some(existing) = symbols.find_direct_child_by_name_and_kind(
                state_scope,
                param_name_id,
                SideTableSymbolKind::Parameter,
            ) {
                SideTableSymbolIndex::record_refusal(
                    &mut program.side_table,
                    ResolveRefusalKind::DuplicateParameter,
                    param.name.source_span(),
                    Some(existing),
                    Some(state_scope),
                );
                continue;
            }
            symbols.insert_symbol(
                SideTableSymbolKind::Parameter,
                Some(state_scope),
                param_name_id,
                source_id,
                false,
                None,
            );
        }

        if state.return_type.is_valid() {
            resolve_type_reference(program, symbols, state_scope, source_id, state.return_type);
        }

        resolve_contracts(program, symbols, state_scope, source_id, state.contracts);

        let statements = program.ast.items.statements(state.statements).to_vec();
        for stmt_handle in statements {
            resolve_statement(program, symbols, state_scope, source_id, stmt_handle);
        }
    }

    let contract_scope = entry_state_scope.unwrap_or(machine_scope);
    let invokes = program
        .ast
        .type_references
        .type_reference_handles(machine.invokes)
        .to_vec();
    for invoke in invokes {
        if invoke.is_valid()
            && let TypeReferenceNode::Named(identifier) =
                program.ast.type_references.type_reference(invoke).clone()
        {
            let text = identifier.as_str(&program.ast).to_owned();
            let segments: Vec<&str> = text.split("::").collect();
            match symbols.resolve_qualified_path(
                &program.side_table,
                contract_scope,
                source_id,
                &segments,
                NS_VALUE | NS_TYPE,
            ) {
                QualifiedNameLookup::Resolved { symbol, .. } => {
                    program.bind_type_symbol(invoke, symbol);
                }
                QualifiedNameLookup::UnknownMember { parent } => {
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredIdentifier,
                        identifier.source_span(),
                        None,
                        Some(parent),
                    );
                }
                QualifiedNameLookup::NotFound => {
                    // `invokes |alias|::LeafBoundary` may name a package-private `boundary trait`
                    // declared in an imported module to declare the synchronous invocation ceiling;
                    // private non-trait declarations remain strictly refused.
                    let private_boundary_trait = (segments.len() == 2)
                        .then(|| {
                            let alias_name = segments[0]
                                .strip_prefix('|')
                                .and_then(|stripped| stripped.strip_suffix('|'))?;
                            let alias_entry = symbols.lookup_file_alias(
                                &program.side_table,
                                source_id,
                                alias_name,
                            )?;
                            let member_name_id = symbols.names.lookup(segments[1])?;
                            let child = symbols.find_direct_child_in_namespace(
                                alias_entry.target_scope,
                                member_name_id,
                                NS_TYPE,
                            )?;
                            (symbols.record(child)?.kind == SideTableSymbolKind::Trait)
                                .then_some(child)
                        })
                        .flatten();
                    if let Some(trait_symbol) = private_boundary_trait {
                        program.bind_type_symbol(invoke, trait_symbol);
                    } else {
                        SideTableSymbolIndex::record_refusal(
                            &mut program.side_table,
                            ResolveRefusalKind::UndeclaredIdentifier,
                            identifier.source_span(),
                            None,
                            None,
                        );
                    }
                }
            }
        } else {
            resolve_type_reference(program, symbols, contract_scope, source_id, invoke);
        }
    }
    resolve_contracts(
        program,
        symbols,
        contract_scope,
        source_id,
        machine.contracts,
    );

    let ranking_subjects = program
        .ast
        .expressions
        .expression_handles(machine.ranking_subjects)
        .to_vec();
    for subject in ranking_subjects {
        resolve_expression(program, symbols, contract_scope, source_id, subject, false);
    }
    let ranking_view_args = program
        .ast
        .expressions
        .expression_handles(machine.ranking_view_arguments)
        .to_vec();
    for arg in ranking_view_args {
        resolve_expression(program, symbols, contract_scope, source_id, arg, false);
    }
    if machine.ranking_range.is_valid() {
        resolve_expression(
            program,
            symbols,
            contract_scope,
            source_id,
            machine.ranking_range,
            false,
        );
    }

    // Resolve nested machines.
    for nested_handle in machine.nested_machines.handles() {
        resolve_item_body(program, symbols, machine_scope, nested_handle);
    }
}

fn resolve_state_signature(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    owner_scope: SymbolId,
    source_id: SourceId,
    signature: &StateSignature,
) {
    let sig_scope = symbols.insert_symbol(
        SideTableSymbolKind::BlockScope,
        Some(owner_scope),
        0,
        source_id,
        false,
        None,
    );
    let type_params = program
        .ast
        .items
        .type_parameters(signature.type_parameters)
        .to_vec();
    for param in &type_params {
        let name_id = symbols.intern_identifier(&program.ast, &param.name);
        let kind = if param.kind.is_const_or_value() {
            SideTableSymbolKind::GenericConstParam
        } else {
            SideTableSymbolKind::GenericParam
        };
        symbols.insert_symbol(kind, Some(sig_scope), name_id, source_id, false, None);
    }
    resolve_type_parameter_types(
        program,
        symbols,
        sig_scope,
        source_id,
        signature.type_parameters,
    );
    let param_handles = program
        .ast
        .items
        .state_parameters(signature.parameters)
        .to_vec();
    for param_handle in param_handles {
        let param = program.ast.items.state_parameter(param_handle).clone();
        if param.type_reference.is_valid() {
            resolve_type_reference(program, symbols, sig_scope, source_id, param.type_reference);
        }
        let name_id = symbols.intern_identifier(&program.ast, &param.name);
        symbols.insert_symbol(
            SideTableSymbolKind::Parameter,
            Some(sig_scope),
            name_id,
            source_id,
            false,
            None,
        );
    }
    if signature.return_type.is_valid() {
        resolve_type_reference(
            program,
            symbols,
            sig_scope,
            source_id,
            signature.return_type,
        );
    }
    resolve_contracts(program, symbols, sig_scope, source_id, signature.contracts);
    if let Some(default_body) = signature.default_body {
        let stmts = program
            .ast
            .items
            .statements(default_body.statements)
            .to_vec();
        for stmt in stmts {
            resolve_statement(program, symbols, sig_scope, source_id, stmt);
        }
    }
}

fn resolve_conformance_bounds(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    bounds: &[syntax_trees::item::GenericConformanceBound],
) {
    for bound in bounds {
        let trait_text = bound.trait_name.as_str(&program.ast).to_owned();
        if !trait_text.is_empty() {
            let segments: Vec<&str> = trait_text.split("::").collect();
            if matches!(
                symbols.resolve_qualified_path(
                    &program.side_table,
                    scope,
                    source_id,
                    &segments,
                    NS_TYPE | NS_CONFORMANCE,
                ),
                QualifiedNameLookup::NotFound | QualifiedNameLookup::UnknownMember { .. }
            ) {
                SideTableSymbolIndex::record_refusal(
                    &mut program.side_table,
                    ResolveRefusalKind::UndeclaredType,
                    bound.trait_name.source_span(),
                    None,
                    None,
                );
            }
        }
        let arg_handles = program
            .ast
            .type_references
            .type_reference_handles(bound.arguments)
            .to_vec();
        for arg in arg_handles {
            resolve_generic_argument_type_reference(program, symbols, scope, source_id, arg);
        }
    }
}

fn resolve_type_parameter_types(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    span: arena::HandleSpan<syntax_trees::item::TypeParameter>,
) {
    let params = program.ast.items.type_parameters(span).to_vec();
    for param in params {
        match param.kind {
            TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference } => {
                if type_reference.is_valid()
                    && let Some(target_symbol) =
                        resolve_type_reference(program, symbols, scope, source_id, type_reference)
                {
                    let param_name_id = symbols.intern_identifier(&program.ast, &param.name);
                    if let Some(param_sym) = symbols.find_direct_child_by_name_and_kind(
                        scope,
                        param_name_id,
                        SideTableSymbolKind::GenericConstParam,
                    ) && let Some(record) = symbols.record_mut(param_sym)
                    {
                        record.alias_target_symbol = Some(target_symbol);
                    }
                }
            }
            TypeParameterKind::Proof { contract } => {
                resolve_state_signature(program, symbols, scope, source_id, &contract);
            }
            TypeParameterKind::Machine {
                contract: Some(MachineParameterContract::Structural(sig)),
            } => {
                resolve_state_signature(program, symbols, scope, source_id, &sig);
            }
            TypeParameterKind::Machine {
                contract:
                    Some(MachineParameterContract::Nominal {
                        trait_arguments, ..
                    }),
            } => {
                let args = program
                    .ast
                    .type_references
                    .type_reference_handles(trait_arguments)
                    .to_vec();
                for arg in args {
                    resolve_generic_argument_type_reference(
                        program, symbols, scope, source_id, arg,
                    );
                }
            }
            TypeParameterKind::Proposition {
                contract: Some(prop_sig),
            } => {
                let param_handles = program
                    .ast
                    .items
                    .state_parameters(prop_sig.parameters)
                    .to_vec();
                for handle in param_handles {
                    let p = program.ast.items.state_parameter(handle).clone();
                    if p.type_reference.is_valid() {
                        resolve_type_reference(
                            program,
                            symbols,
                            scope,
                            source_id,
                            p.type_reference,
                        );
                    }
                }
                if prop_sig.result.is_valid() {
                    resolve_type_reference(program, symbols, scope, source_id, prop_sig.result);
                }
            }
            _ => {}
        }
    }
}

fn resolve_contracts(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    contracts: arena::HandleSpan<CapabilityContract>,
) {
    let contracts = program.ast.items.capability_contracts(contracts).to_vec();
    for contract in contracts {
        let is_ensures = matches!(
            contract.kind,
            CapabilityContractKind::Ensures | CapabilityContractKind::EnsuresForResultCase { .. }
        );
        let contract_scope = if contract.binding.is_some() || is_ensures {
            let block_scope = symbols.insert_symbol(
                SideTableSymbolKind::BlockScope,
                Some(scope),
                0,
                source_id,
                false,
                None,
            );
            if let Some(binding) = &contract.binding {
                let name_id = symbols.intern_identifier(&program.ast, binding);
                symbols.insert_symbol(
                    SideTableSymbolKind::Local,
                    Some(block_scope),
                    name_id,
                    source_id,
                    false,
                    None,
                );
            }
            if is_ensures {
                let result_name = symbols.names.intern("result");
                if symbols
                    .find_direct_child_by_name_and_kind(
                        block_scope,
                        result_name,
                        SideTableSymbolKind::Local,
                    )
                    .is_none()
                {
                    symbols.insert_symbol(
                        SideTableSymbolKind::Local,
                        Some(block_scope),
                        result_name,
                        source_id,
                        false,
                        None,
                    );
                }
            }
            block_scope
        } else {
            scope
        };
        resolve_proof_facts(program, symbols, contract_scope, source_id, contract.facts);
    }
}

fn resolve_proof_facts(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    facts: arena::HandleSpan<ProofFact>,
) {
    let facts = program.ast.items.proof_facts(facts).to_vec();
    for fact in facts {
        match fact {
            ProofFact::Expression(expr) => {
                if expr.is_valid() {
                    resolve_expression(program, symbols, scope, source_id, expr, false);
                }
            }
            ProofFact::Membership(membership) => {
                if membership.value.is_valid() {
                    resolve_expression(program, symbols, scope, source_id, membership.value, false);
                }
                let domain_idents = program
                    .ast
                    .items
                    .identifier_path_members(membership.domain)
                    .to_vec();
                if !domain_idents.is_empty() {
                    let segments_owned: Vec<String> = domain_idents
                        .iter()
                        .flat_map(|ident| ident.as_str(&program.ast).split("::"))
                        .map(str::to_owned)
                        .collect();
                    let segments: Vec<&str> = segments_owned.iter().map(String::as_str).collect();
                    let first_span = domain_idents[0].source_span();
                    let last_span = domain_idents.last().unwrap().source_span();
                    let full_span = SourceSpan::new(
                        first_span.source_id,
                        source_text::Span::new(first_span.span.start, last_span.span.end),
                    );
                    if !check_ambiguous_case_domain_membership(
                        program, symbols, scope, &segments, full_span,
                    ) && matches!(
                        symbols.resolve_qualified_path(
                            &program.side_table,
                            scope,
                            source_id,
                            &segments,
                            NS_DOMAIN | NS_TYPE | NS_VALUE,
                        ),
                        QualifiedNameLookup::NotFound | QualifiedNameLookup::UnknownMember { .. }
                    ) {
                        SideTableSymbolIndex::record_refusal(
                            &mut program.side_table,
                            ResolveRefusalKind::UndeclaredType,
                            domain_idents[0].source_span(),
                            None,
                            None,
                        );
                    }
                }
                let args = program
                    .ast
                    .type_references
                    .type_reference_handles(membership.domain_arguments)
                    .to_vec();
                for arg in args {
                    resolve_generic_argument_type_reference(
                        program, symbols, scope, source_id, arg,
                    );
                }
            }
        }
    }
}

fn resolve_mathematical_type(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: MathematicalTypeHandle,
) {
    if !handle.is_valid() {
        return;
    }
    match program.ast.items.mathematical_type(handle).clone() {
        MathematicalTypeNode::Ordinary(type_ref) => {
            if type_ref.is_valid() {
                resolve_type_reference(program, symbols, scope, source_id, type_ref);
            }
        }
        MathematicalTypeNode::Arrow {
            binder,
            domain,
            codomain,
        } => {
            resolve_mathematical_type(program, symbols, scope, source_id, domain);
            let next_scope = if let Some(binder_ident) = binder {
                let block_scope = symbols.insert_symbol(
                    SideTableSymbolKind::BlockScope,
                    Some(scope),
                    0,
                    source_id,
                    false,
                    None,
                );
                let name_id = symbols.intern_identifier(&program.ast, &binder_ident);
                symbols.insert_symbol(
                    SideTableSymbolKind::Parameter,
                    Some(block_scope),
                    name_id,
                    source_id,
                    false,
                    None,
                );
                block_scope
            } else {
                scope
            };
            resolve_mathematical_type(program, symbols, next_scope, source_id, codomain);
        }
        MathematicalTypeNode::Application { callee, arguments } => {
            resolve_mathematical_type(program, symbols, scope, source_id, callee);
            let args = program
                .ast
                .expressions
                .expression_handles(arguments)
                .to_vec();
            for arg in args {
                resolve_expression(program, symbols, scope, source_id, arg, false);
            }
        }
    }
}

fn resolve_generic_argument_type_reference(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: TypeReferenceHandle,
) -> Option<SymbolId> {
    if !handle.is_valid() {
        return None;
    }
    if let Some(existing) = program.type_symbol(handle) {
        return Some(existing);
    }
    match program.ast.type_references.type_reference(handle).clone() {
        TypeReferenceNode::Named(identifier) => {
            let text = identifier.as_str(&program.ast).to_owned();
            if text.starts_with('\'') {
                return None;
            }
            let segments: Vec<&str> = text.split("::").collect();
            match symbols.resolve_qualified_path(
                &program.side_table,
                scope,
                source_id,
                &segments,
                NS_TYPE | NS_VALUE | NS_CONFORMANCE,
            ) {
                QualifiedNameLookup::Resolved { symbol, .. } => {
                    program.bind_type_symbol(handle, symbol);
                    validate_package_type_application(
                        program,
                        symbols,
                        symbol,
                        identifier.source_span(),
                        &[],
                    );
                    Some(symbol)
                }
                QualifiedNameLookup::UnknownMember { parent } => {
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredType,
                        identifier.source_span(),
                        None,
                        Some(parent),
                    );
                    None
                }
                QualifiedNameLookup::NotFound => {
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredType,
                        identifier.source_span(),
                        None,
                        None,
                    );
                    None
                }
            }
        }
        TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } => {
            let text = base_name.as_str(&program.ast).to_owned();
            let segments: Vec<&str> = text.split("::").collect();
            let resolved_base = match symbols.resolve_qualified_path(
                &program.side_table,
                scope,
                source_id,
                &segments,
                NS_TYPE | NS_VALUE | NS_CONFORMANCE,
            ) {
                QualifiedNameLookup::Resolved { symbol, .. } => {
                    program.bind_type_symbol(handle, symbol);
                    Some(symbol)
                }
                QualifiedNameLookup::UnknownMember { parent } => {
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredType,
                        base_name.source_span(),
                        None,
                        Some(parent),
                    );
                    None
                }
                QualifiedNameLookup::NotFound => {
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredType,
                        base_name.source_span(),
                        None,
                        None,
                    );
                    None
                }
            };
            let arg_handles = program
                .ast
                .type_references
                .type_reference_handles(arguments)
                .to_vec();
            if let Some(base_symbol) = resolved_base {
                validate_package_type_application(
                    program,
                    symbols,
                    base_symbol,
                    base_name.source_span(),
                    &arg_handles,
                );
            }
            for arg_handle in arg_handles {
                resolve_generic_argument_type_reference(
                    program, symbols, scope, source_id, arg_handle,
                );
            }
            resolved_base
        }
        _ => resolve_type_reference(program, symbols, scope, source_id, handle),
    }
}

fn resolve_service_reach_reference(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: TypeReferenceHandle,
) -> Option<SymbolId> {
    if !handle.is_valid() {
        return None;
    }
    if let Some(existing) = program.type_symbol(handle) {
        return Some(existing);
    }
    if let TypeReferenceNode::Named(identifier) =
        program.ast.type_references.type_reference(handle).clone()
    {
        let text = identifier.as_str(&program.ast).to_owned();
        if text == "_" || text.starts_with('\'') {
            return None;
        }
        let segments: Vec<&str> = text.split("::").collect();
        return match symbols.resolve_qualified_path(
            &program.side_table,
            scope,
            source_id,
            &segments,
            NS_TYPE,
        ) {
            QualifiedNameLookup::Resolved { symbol, .. } => {
                program.bind_type_symbol(handle, symbol);
                validate_package_type_application(
                    program,
                    symbols,
                    symbol,
                    identifier.source_span(),
                    &[],
                );
                Some(symbol)
            }
            QualifiedNameLookup::UnknownMember { parent } => {
                SideTableSymbolIndex::record_refusal(
                    &mut program.side_table,
                    ResolveRefusalKind::UndeclaredType,
                    identifier.source_span(),
                    None,
                    Some(parent),
                );
                None
            }
            QualifiedNameLookup::NotFound => {
                if segments.len() == 1
                    && !text.contains('|')
                    && let Some(symbol) = symbols
                        .lookup_core_service_in_reaches(&text)
                        .or_else(|| symbols.find_unique_public_top_level_trait(&text))
                {
                    program.bind_type_symbol(handle, symbol);
                    return Some(symbol);
                }
                SideTableSymbolIndex::record_refusal(
                    &mut program.side_table,
                    ResolveRefusalKind::UndeclaredType,
                    identifier.source_span(),
                    None,
                    None,
                );
                None
            }
        };
    }
    resolve_type_reference(program, symbols, scope, source_id, handle)
}

pub(crate) fn resolve_type_reference(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: TypeReferenceHandle,
) -> Option<SymbolId> {
    if !handle.is_valid() {
        return None;
    }
    if let Some(existing) = program.type_symbol(handle) {
        return Some(existing);
    }

    match program.ast.type_references.type_reference(handle).clone() {
        TypeReferenceNode::Named(identifier) => {
            let text = identifier.as_str(&program.ast).to_owned();
            if text.starts_with('\'') {
                return None;
            }
            let segments: Vec<&str> = text.split("::").collect();
            match symbols.resolve_qualified_path(
                &program.side_table,
                scope,
                source_id,
                &segments,
                NS_TYPE,
            ) {
                QualifiedNameLookup::Resolved { symbol, .. } => {
                    program.bind_type_symbol(handle, symbol);
                    validate_package_type_application(
                        program,
                        symbols,
                        symbol,
                        identifier.source_span(),
                        &[],
                    );
                    Some(symbol)
                }
                QualifiedNameLookup::UnknownMember { parent } => {
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredType,
                        identifier.source_span(),
                        None,
                        Some(parent),
                    );
                    None
                }
                QualifiedNameLookup::NotFound => {
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredType,
                        identifier.source_span(),
                        None,
                        None,
                    );
                    None
                }
            }
        }
        TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } => {
            let text = base_name.as_str(&program.ast).to_owned();
            let segments: Vec<&str> = text.split("::").collect();
            let resolved_base = match symbols.resolve_qualified_path(
                &program.side_table,
                scope,
                source_id,
                &segments,
                NS_TYPE,
            ) {
                QualifiedNameLookup::Resolved { symbol, .. } => {
                    program.bind_type_symbol(handle, symbol);
                    Some(symbol)
                }
                QualifiedNameLookup::UnknownMember { parent } => {
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredType,
                        base_name.source_span(),
                        None,
                        Some(parent),
                    );
                    None
                }
                QualifiedNameLookup::NotFound => {
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredType,
                        base_name.source_span(),
                        None,
                        None,
                    );
                    None
                }
            };
            let arg_handles = program
                .ast
                .type_references
                .type_reference_handles(arguments)
                .to_vec();
            if let Some(base_symbol) = resolved_base {
                validate_package_type_application(
                    program,
                    symbols,
                    base_symbol,
                    base_name.source_span(),
                    &arg_handles,
                );
            }
            for arg_handle in arg_handles {
                resolve_generic_argument_type_reference(
                    program, symbols, scope, source_id, arg_handle,
                );
            }
            resolved_base
        }
        TypeReferenceNode::StaticSelection(argument)
        | TypeReferenceNode::ConstructorCarrier(argument) => {
            let resolved = resolve_static_machine_argument(
                program, symbols, scope, source_id, &argument, NS_TYPE,
            );
            if let Some(symbol) = resolved {
                program.bind_type_symbol(handle, symbol);
            }
            resolved
        }
        TypeReferenceNode::Reference { referee, .. } => {
            resolve_type_reference(program, symbols, scope, source_id, referee)
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let base_sym = resolve_type_reference(program, symbols, scope, source_id, base_type);
            let constraints = program
                .ast
                .type_references
                .constraints(constraints)
                .to_vec();
            let single = constraints.len() == 1;
            for domain_constraint in constraints {
                let domain_text = domain_constraint.name.as_str(&program.ast).to_owned();
                let segments: Vec<&str> = domain_text.split("::").collect();
                match symbols.resolve_qualified_path(
                    &program.side_table,
                    scope,
                    source_id,
                    &segments,
                    NS_DOMAIN | NS_TYPE,
                ) {
                    // The base keeps its own type symbol. The constrained
                    // occurrence names the domain, just like an entry cast.
                    QualifiedNameLookup::Resolved { symbol, .. }
                        if single
                            && symbols
                                .record(symbol)
                                .is_some_and(|row| row.kind == SideTableSymbolKind::Domain) =>
                    {
                        program.bind_type_symbol(handle, symbol);
                    }
                    QualifiedNameLookup::NotFound => SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredType,
                        domain_constraint.name.source_span(),
                        None,
                        None,
                    ),
                    _ => {}
                }
                let args = program
                    .ast
                    .type_references
                    .type_reference_handles(domain_constraint.arguments)
                    .to_vec();
                for arg in args {
                    resolve_generic_argument_type_reference(
                        program, symbols, scope, source_id, arg,
                    );
                }
            }
            base_sym
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            resolve_type_reference(program, symbols, scope, source_id, element_type);
            match length {
                FixedArrayLength::ConstParameter(ident) | FixedArrayLength::ConstCall(ident) => {
                    let text = ident.as_str(&program.ast).to_owned();
                    let segments: Vec<&str> = text.split("::").collect();
                    if let QualifiedNameLookup::NotFound = symbols.resolve_qualified_path(
                        &program.side_table,
                        scope,
                        source_id,
                        &segments,
                        NS_VALUE | NS_TYPE,
                    ) {
                        SideTableSymbolIndex::record_refusal(
                            &mut program.side_table,
                            ResolveRefusalKind::UndeclaredIdentifier,
                            ident.source_span(),
                            None,
                            None,
                        );
                    }
                }
                FixedArrayLength::Expression(length_ref) => {
                    resolve_type_reference(program, symbols, scope, source_id, length_ref);
                }
                FixedArrayLength::Literal(_) => {}
            }
            None
        }
        TypeReferenceNode::Slice { element_type } => {
            resolve_type_reference(program, symbols, scope, source_id, element_type);
            None
        }
        TypeReferenceNode::Callable { signature } => {
            if signature.is_valid() {
                let sig = program.ast.items.state_signature(signature).clone();
                resolve_state_signature(program, symbols, scope, source_id, &sig);
            }
            None
        }
        TypeReferenceNode::ConstExpression(expr) => {
            resolve_expression(program, symbols, scope, source_id, expr, false)
        }
        TypeReferenceNode::SomeOpening(ident) => {
            if is_builtin_type_spelling(ident.as_str(&program.ast)) {
                SideTableSymbolIndex::record_refusal(
                    &mut program.side_table,
                    ResolveRefusalKind::BindingNameConflict,
                    ident.source_span(),
                    None,
                    None,
                );
                return None;
            }
            let name_id = symbols.intern_identifier(&program.ast, &ident);
            if let Some(existing) = symbols.find_direct_child_by_name_and_kind(
                scope,
                name_id,
                SideTableSymbolKind::GenericParam,
            ) {
                SideTableSymbolIndex::record_refusal(
                    &mut program.side_table,
                    ResolveRefusalKind::BindingNameConflict,
                    ident.source_span(),
                    Some(existing),
                    None,
                );
                return None;
            }
            let sym = symbols.insert_symbol(
                SideTableSymbolKind::GenericParam,
                Some(scope),
                name_id,
                source_id,
                false,
                None,
            );
            program.bind_type_symbol(handle, sym);
            Some(sym)
        }
        TypeReferenceNode::Unit => {
            let unit = symbols.lexical_candidate(SymbolId::ROOT, "Unit", NS_TYPE);
            if let Some(symbol) = unit {
                program.bind_type_symbol(handle, symbol);
            }
            unit
        }
    }
}

fn validate_package_type_application(
    program: &mut ResolvedSyntaxProgram,
    symbols: &SideTableSymbolIndex,
    base_symbol: SymbolId,
    base_span: SourceSpan,
    arg_handles: &[TypeReferenceHandle],
) {
    let target = symbols.follow_alias_target(base_symbol);
    let Some(item_handle) = symbols.record(target).and_then(|record| record.item_handle) else {
        return;
    };
    let Item::Data(data) = program.ast.root_item(item_handle) else {
        return;
    };
    let type_params = program.ast.items.type_parameters(data.type_parameters);
    let hidden_some_count = type_params
        .iter()
        .filter(|param| matches!(param.kind, TypeParameterKind::SomeType))
        .count();
    let public_count = type_params.len().saturating_sub(hidden_some_count);

    let non_lifetime_args: Vec<TypeReferenceHandle> = arg_handles
        .iter()
        .copied()
        .filter(|&arg_handle| {
            !matches!(
                program.ast.type_references.type_reference(arg_handle),
                TypeReferenceNode::Named(ident) if ident.as_str(&program.ast).starts_with('\'')
            )
        })
        .collect();

    let has_some_opening = non_lifetime_args.iter().any(|&arg_handle| {
        matches!(
            program.ast.type_references.type_reference(arg_handle),
            TypeReferenceNode::SomeOpening(_)
        )
    });

    if has_some_opening {
        if non_lifetime_args.len() > type_params.len() {
            SideTableSymbolIndex::record_refusal(
                &mut program.side_table,
                ResolveRefusalKind::InvalidConstructorApplication,
                base_span,
                None,
                Some(target),
            );
            return;
        }
        for (arg_index, &arg_handle) in non_lifetime_args.iter().enumerate() {
            if let TypeReferenceNode::SomeOpening(ident) =
                program.ast.type_references.type_reference(arg_handle)
                && !matches!(
                    type_params.get(arg_index).map(|param| &param.kind),
                    Some(TypeParameterKind::SomeType)
                )
            {
                SideTableSymbolIndex::record_refusal(
                    &mut program.side_table,
                    ResolveRefusalKind::InvalidConstructorApplication,
                    ident.source_span(),
                    None,
                    Some(target),
                );
            }
        }
    } else if hidden_some_count > 0 && non_lifetime_args.len() != public_count {
        SideTableSymbolIndex::record_refusal(
            &mut program.side_table,
            ResolveRefusalKind::InvalidConstructorApplication,
            base_span,
            None,
            Some(target),
        );
    }
}

fn resolve_static_machine_argument(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    argument: &StaticMachineArgument,
    namespace_mask: u32,
) -> Option<SymbolId> {
    if argument.type_reference.is_valid() {
        return resolve_generic_argument_type_reference(
            program,
            symbols,
            scope,
            source_id,
            argument.type_reference,
        );
    }
    if let Some(application) = &argument.application {
        for sub_arg in &application.arguments {
            resolve_static_machine_argument(
                program,
                symbols,
                scope,
                source_id,
                sub_arg,
                NS_TYPE | NS_VALUE | NS_CONFORMANCE,
            );
        }
    }
    if argument.path.is_empty() {
        return None;
    }
    let segments_owned: Vec<String> = argument
        .path
        .iter()
        .flat_map(|ident| ident.as_str(&program.ast).split("::"))
        .map(str::to_owned)
        .collect();
    if segments_owned.len() == 1
        && (segments_owned[0].starts_with('\'')
            || matches!(segments_owned[0].as_str(), "true" | "false"))
    {
        return None;
    }
    let segments: Vec<&str> = segments_owned.iter().map(String::as_str).collect();
    match symbols.resolve_qualified_path(
        &program.side_table,
        scope,
        source_id,
        &segments,
        namespace_mask | NS_CONFORMANCE,
    ) {
        QualifiedNameLookup::Resolved { symbol, .. } => Some(symbol),
        QualifiedNameLookup::UnknownMember { parent } => {
            let span = argument
                .path
                .last()
                .map_or(SourceSpan::default(), |ident| ident.source_span());
            SideTableSymbolIndex::record_refusal(
                &mut program.side_table,
                if (namespace_mask & NS_TYPE) != 0 && (namespace_mask & NS_VALUE) == 0 {
                    ResolveRefusalKind::UndeclaredType
                } else {
                    ResolveRefusalKind::UndeclaredIdentifier
                },
                span,
                None,
                Some(parent),
            );
            None
        }
        QualifiedNameLookup::NotFound => {
            let span = argument
                .path
                .first()
                .map_or(SourceSpan::default(), |ident| ident.source_span());
            SideTableSymbolIndex::record_refusal(
                &mut program.side_table,
                if (namespace_mask & NS_TYPE) != 0 && (namespace_mask & NS_VALUE) == 0 {
                    ResolveRefusalKind::UndeclaredType
                } else {
                    ResolveRefusalKind::UndeclaredIdentifier
                },
                span,
                None,
                None,
            );
            None
        }
    }
}

fn is_discard_assignment_target(
    syntax: &syntax_trees::SyntaxTrees,
    target: ExpressionHandle,
) -> bool {
    if !target.is_valid() {
        return false;
    }
    let ExpressionNode::Name {
        members,
        application: None,
    } = syntax.expressions.expression(target)
    else {
        return false;
    };
    let path_members = syntax.expressions.identifier_path_members(*members);
    path_members.len() == 1 && path_members[0].as_str(syntax) == "_"
}

fn resolve_statement(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: StatementHandle,
) {
    if !handle.is_valid() {
        return;
    }
    match program.ast.statements.statement(handle).clone() {
        StatementNode::LocalData(local) => {
            // Resolve type and initializer BEFORE introducing the local into scope.
            if local.type_reference.is_valid() {
                resolve_type_reference(program, symbols, scope, source_id, local.type_reference);
            }
            if local.initial_value.is_valid() {
                resolve_expression(
                    program,
                    symbols,
                    scope,
                    source_id,
                    local.initial_value,
                    false,
                );
            }
            let local_name_id = symbols.intern_identifier(&program.ast, &local.name);
            let local_symbol = symbols.insert_symbol(
                SideTableSymbolKind::Local,
                Some(scope),
                local_name_id,
                source_id,
                false,
                None,
            );
            program.bind_local_symbol(handle, local_symbol);

            let pattern_fields = program
                .ast
                .expressions
                .match_fields(local.pattern_fields)
                .to_vec();
            for field in pattern_fields {
                if let MatchFieldAction::Bind(bound_ident) = field.action {
                    let bound_name = symbols.intern_identifier(&program.ast, &bound_ident);
                    symbols.insert_symbol(
                        SideTableSymbolKind::PatternBinding,
                        Some(scope),
                        bound_name,
                        source_id,
                        false,
                        None,
                    );
                }
            }
        }
        StatementNode::Assignment(assign) => {
            if !is_discard_assignment_target(&program.ast, assign.target) {
                resolve_expression(program, symbols, scope, source_id, assign.target, false);
            }
            resolve_expression(program, symbols, scope, source_id, assign.value, false);
        }
        StatementNode::Call(call) => {
            resolve_expression(program, symbols, scope, source_id, call.expression, false);
        }
        StatementNode::Expression(expr) => {
            resolve_expression(program, symbols, scope, source_id, expr, false);
        }
        StatementNode::Transition(transition) => {
            let patterns = program
                .ast
                .statements
                .transition_patterns(transition.patterns)
                .to_vec();
            let arm_scope = if patterns.is_empty() {
                scope
            } else {
                symbols.insert_symbol(
                    SideTableSymbolKind::BlockScope,
                    Some(scope),
                    0,
                    source_id,
                    false,
                    None,
                )
            };
            for pattern in patterns {
                if pattern.subject.is_valid() {
                    resolve_expression(program, symbols, scope, source_id, pattern.subject, false);
                }
                resolve_destructure_pattern(
                    program,
                    symbols,
                    arm_scope,
                    source_id,
                    pattern.pattern,
                );
            }
            if let TransitionGuardNode::When(guard) = transition.guard {
                resolve_expression(program, symbols, arm_scope, source_id, guard, false);
            }
            for target_handle in transition.targets() {
                if let Some(target_expr) = program
                    .ast
                    .statements
                    .transition_target(target_handle)
                    .expression()
                {
                    resolve_expression(program, symbols, arm_scope, source_id, target_expr, false);
                }
            }
            let selectors = program
                .ast
                .statements
                .outcome_proof_selectors(transition.proof_selectors)
                .to_vec();
            for selector in selectors {
                let binding_name = symbols.intern_identifier(&program.ast, &selector.binding);
                symbols.insert_symbol(
                    SideTableSymbolKind::Local,
                    Some(arm_scope),
                    binding_name,
                    source_id,
                    false,
                    None,
                );
            }
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = program.ast.statements.dispatch(dispatch_handle).clone();
            let subjects = program
                .ast
                .statements
                .expression_handles(dispatch.subjects)
                .to_vec();
            for &subject in &subjects {
                resolve_expression(program, symbols, scope, source_id, subject, false);
            }
            for arm in dispatch.arms {
                let arm_scope = symbols.insert_symbol(
                    SideTableSymbolKind::BlockScope,
                    Some(scope),
                    0,
                    source_id,
                    false,
                    None,
                );
                for slot in arm.patterns {
                    match slot.pattern {
                        MatchPattern::Wildcard => {}
                        MatchPattern::Value(value_expr) => {
                            if subjects.is_empty() {
                                resolve_expression(
                                    program, symbols, arm_scope, source_id, value_expr, false,
                                );
                            } else {
                                resolve_match_value_pattern(
                                    program, symbols, arm_scope, source_id, value_expr,
                                );
                            }
                        }
                        MatchPattern::Destructure(pattern) => {
                            resolve_destructure_pattern(
                                program, symbols, arm_scope, source_id, pattern,
                            );
                        }
                    }
                }
                if let TransitionGuardNode::When(guard) = arm.guard {
                    resolve_expression(program, symbols, arm_scope, source_id, guard, false);
                }
                if let Some(target_expr) = program
                    .ast
                    .statements
                    .transition_target(arm.target)
                    .expression()
                {
                    resolve_expression(program, symbols, arm_scope, source_id, target_expr, false);
                }
            }
        }
        StatementNode::RootBinding(binding) => {
            resolve_expression(program, symbols, scope, source_id, binding.receiver, false);
            if binding.implementation_operand.is_valid() {
                resolve_expression(
                    program,
                    symbols,
                    scope,
                    source_id,
                    binding.implementation_operand,
                    false,
                );
            }
        }
        StatementNode::ProofOutputBindingStatement(binding_stmt) => {
            resolve_expression(program, symbols, scope, source_id, binding_stmt.call, false);
            let selectors = program
                .ast
                .statements
                .proof_output_selectors(binding_stmt.bindings)
                .to_vec();
            for selector in selectors {
                let binding_name = symbols.intern_identifier(&program.ast, &selector.binding);
                symbols.insert_symbol(
                    SideTableSymbolKind::Local,
                    Some(scope),
                    binding_name,
                    source_id,
                    false,
                    None,
                );
            }
        }
        StatementNode::AssemblyFact(fact) => {
            resolve_expression(program, symbols, scope, source_id, fact.expression, false);
        }
        StatementNode::Assembly(asm_handle) => {
            let graph = program.ast.statements.assembly(asm_handle).clone();
            let blocks = program
                .ast
                .statements
                .assembly_blocks(graph.blocks)
                .to_vec();
            for block in blocks {
                let instructions = program
                    .ast
                    .statements
                    .assembly_instructions(block.instructions)
                    .to_vec();
                for instruction in instructions {
                    resolve_statement(program, symbols, scope, source_id, instruction);
                }
            }
        }
        StatementNode::AuthoredAssembly(_) => {}
    }
}

fn resolve_destructure_pattern(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    arm_scope: SymbolId,
    source_id: SourceId,
    pattern: TableDestructurePattern,
) {
    if pattern.application_type.is_valid() {
        resolve_type_reference(
            program,
            symbols,
            arm_scope,
            source_id,
            pattern.application_type,
        );
    }
    if pattern.head.is_valid() {
        resolve_expression(program, symbols, arm_scope, source_id, pattern.head, false);
    }
    if pattern.subject_binding.is_valid()
        && let ExpressionNode::Name { members, .. } = program
            .ast
            .expressions
            .expression(pattern.subject_binding)
            .clone()
        && let Some(ident) = program
            .ast
            .expressions
            .identifier_path_members(members)
            .first()
            .cloned()
    {
        let binding_text = ident.as_str(&program.ast);
        if binding_text != "_" {
            let binding_name = symbols.intern_identifier(&program.ast, &ident);
            if let Some(existing) = symbols.find_visible_runtime_binding(arm_scope, binding_name) {
                SideTableSymbolIndex::record_refusal(
                    &mut program.side_table,
                    ResolveRefusalKind::BindingNameConflict,
                    ident.source_span(),
                    Some(existing),
                    None,
                );
            } else {
                let sym = symbols.insert_symbol(
                    SideTableSymbolKind::PatternBinding,
                    Some(arm_scope),
                    binding_name,
                    source_id,
                    false,
                    None,
                );
                program.bind_expression_symbol(pattern.subject_binding, sym);
            }
        }
    }
    let fields = program
        .ast
        .expressions
        .match_fields(pattern.fields)
        .to_vec();
    for field in fields {
        match field.action {
            MatchFieldAction::Bind(bound_ident) => {
                let bound_text = bound_ident.as_str(&program.ast);
                if bound_text == "_" {
                    continue;
                }
                let name_id = symbols.intern_identifier(&program.ast, &bound_ident);
                if let Some(existing) = symbols.find_visible_runtime_binding(arm_scope, name_id) {
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::BindingNameConflict,
                        bound_ident.source_span(),
                        Some(existing),
                        None,
                    );
                } else {
                    symbols.insert_symbol(
                        SideTableSymbolKind::PatternBinding,
                        Some(arm_scope),
                        name_id,
                        source_id,
                        false,
                        None,
                    );
                }
            }
            MatchFieldAction::Equal(equal_expr) => {
                resolve_expression(program, symbols, arm_scope, source_id, equal_expr, false);
            }
            MatchFieldAction::Waive => {}
        }
    }
    if pattern.guard.is_valid() {
        resolve_expression(program, symbols, arm_scope, source_id, pattern.guard, false);
    }
}

fn resolve_match_value_pattern(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    arm_scope: SymbolId,
    source_id: SourceId,
    value_expr: ExpressionHandle,
) {
    if value_expr.is_valid()
        && let ExpressionNode::Name {
            members,
            application: None,
        } = program.ast.expressions.expression(value_expr).clone()
    {
        let member_idents = program
            .ast
            .expressions
            .identifier_path_members(members)
            .to_vec();
        if member_idents.len() == 1 {
            let ident = &member_idents[0];
            let text = ident.as_str(&program.ast).to_owned();
            if !text.contains("::") && !matches!(text.as_str(), "_" | "true" | "false") {
                let name_id = symbols.names.intern(&text);
                if let Some(existing) = symbols.find_visible_runtime_binding(arm_scope, name_id) {
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::BindingNameConflict,
                        ident.source_span(),
                        Some(existing),
                        None,
                    );
                    return;
                }
                let is_variant_or_domain = symbols
                    .lexical_candidate(arm_scope, &text, NS_VALUE | NS_DOMAIN)
                    .and_then(|sym| symbols.record(sym))
                    .is_some_and(|record| {
                        matches!(
                            record.kind,
                            SideTableSymbolKind::Variant | SideTableSymbolKind::Domain
                        )
                    });
                if !is_variant_or_domain {
                    let sym = symbols.insert_symbol(
                        SideTableSymbolKind::PatternBinding,
                        Some(arm_scope),
                        name_id,
                        source_id,
                        false,
                        None,
                    );
                    program.bind_expression_symbol(value_expr, sym);
                    return;
                }
            }
        }
    }
    resolve_expression(program, symbols, arm_scope, source_id, value_expr, false);
}

fn resolve_expression(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: ExpressionHandle,
    in_call_callee_position: bool,
) -> Option<SymbolId> {
    if !handle.is_valid() {
        return None;
    }
    match program.ast.expressions.expression(handle).clone() {
        ExpressionNode::Name {
            members,
            application,
        } => {
            if let Some(app) = application {
                for arg in &app.arguments {
                    resolve_static_machine_argument(
                        program,
                        symbols,
                        scope,
                        source_id,
                        arg,
                        NS_TYPE | NS_VALUE,
                    );
                }
            }
            let member_idents = program
                .ast
                .expressions
                .identifier_path_members(members)
                .to_vec();
            if member_idents.is_empty() {
                return None;
            }
            let segments_owned: Vec<String> = member_idents
                .iter()
                .flat_map(|ident| ident.as_str(&program.ast).split("::"))
                .map(str::to_owned)
                .collect();
            let segments: Vec<&str> = segments_owned.iter().map(String::as_str).collect();
            let lookup_mask = if segments.len() >= 2 {
                NS_VALUE | NS_TYPE | NS_MATHEMATICAL | NS_DOMAIN | NS_CONFORMANCE | NS_FIELD
            } else {
                NS_VALUE | NS_TYPE | NS_MATHEMATICAL | NS_DOMAIN | NS_CONFORMANCE
            };
            match symbols.resolve_qualified_path(
                &program.side_table,
                scope,
                source_id,
                &segments,
                lookup_mask,
            ) {
                QualifiedNameLookup::Resolved { symbol, .. } => {
                    if !in_call_callee_position && symbols.is_overloaded_machine(symbol) {
                        SideTableSymbolIndex::record_refusal(
                            &mut program.side_table,
                            ResolveRefusalKind::AmbiguousName,
                            member_idents[0].source_span(),
                            Some(symbol),
                            None,
                        );
                        return None;
                    }
                    program.bind_expression_symbol(handle, symbol);
                    Some(symbol)
                }
                QualifiedNameLookup::UnknownMember { parent } => {
                    let span = member_idents
                        .last()
                        .map_or(SourceSpan::default(), |ident| ident.source_span());
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredIdentifier,
                        span,
                        None,
                        Some(parent),
                    );
                    None
                }
                QualifiedNameLookup::NotFound => {
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredIdentifier,
                        member_idents[0].source_span(),
                        None,
                        None,
                    );
                    None
                }
            }
        }
        ExpressionNode::Call(call) => {
            resolve_call_expression(program, symbols, scope, source_id, handle, &call)
        }
        ExpressionNode::StructLiteral(literal) => {
            resolve_struct_literal(program, symbols, scope, source_id, handle, &literal)
        }
        ExpressionNode::Block(block) => {
            let block_scope = symbols.insert_symbol(
                SideTableSymbolKind::BlockScope,
                Some(scope),
                0,
                source_id,
                false,
                None,
            );
            let stmts = program
                .ast
                .statements
                .block_statements(block.statements)
                .to_vec();
            for stmt in stmts {
                resolve_statement(program, symbols, block_scope, source_id, stmt);
            }
            if block.tail.is_valid() {
                resolve_expression(program, symbols, block_scope, source_id, block.tail, false)
            } else {
                None
            }
        }
        ExpressionNode::Match(match_expr) => {
            let subjects: Vec<ExpressionHandle> = program
                .ast
                .expressions
                .match_subject_values(match_expr)
                .collect();
            for &subject in &subjects {
                resolve_expression(program, symbols, scope, source_id, subject, false);
            }
            let arms = program.ast.expressions.match_arms(match_expr.arms).to_vec();
            for arm in arms {
                let arm_scope = symbols.insert_symbol(
                    SideTableSymbolKind::BlockScope,
                    Some(scope),
                    0,
                    source_id,
                    false,
                    None,
                );
                let patterns = program
                    .ast
                    .expressions
                    .match_patterns(arm.patterns)
                    .to_vec();
                for pattern in patterns {
                    match pattern {
                        MatchPattern::Wildcard => {}
                        MatchPattern::Value(value_expr) => {
                            resolve_match_value_pattern(
                                program, symbols, arm_scope, source_id, value_expr,
                            );
                        }
                        MatchPattern::Destructure(destructure) => {
                            resolve_destructure_pattern(
                                program,
                                symbols,
                                arm_scope,
                                source_id,
                                destructure,
                            );
                        }
                    }
                }
                if arm.guard.is_valid() {
                    resolve_expression(program, symbols, arm_scope, source_id, arm.guard, false);
                }
                if arm.value.is_valid() {
                    resolve_expression(program, symbols, arm_scope, source_id, arm.value, false);
                }
            }
            None
        }
        ExpressionNode::Binary(binary) => {
            resolve_expression(program, symbols, scope, source_id, binary.left, false);
            resolve_expression(program, symbols, scope, source_id, binary.right, false);
            None
        }
        ExpressionNode::Unary(unary) => {
            resolve_expression(program, symbols, scope, source_id, unary.operand, false);
            None
        }
        ExpressionNode::Cast(cast) => {
            resolve_expression(program, symbols, scope, source_id, cast.value, false);
            if cast.target_type.is_valid() {
                resolve_type_reference(program, symbols, scope, source_id, cast.target_type);
            }
            let domain_idents = program
                .ast
                .expressions
                .identifier_path_members(cast.semantic_domain)
                .to_vec();
            if !domain_idents.is_empty() {
                let segments_owned: Vec<String> = domain_idents
                    .iter()
                    .flat_map(|ident| ident.as_str(&program.ast).split("::"))
                    .map(str::to_owned)
                    .collect();
                let segments: Vec<&str> = segments_owned.iter().map(String::as_str).collect();
                if let QualifiedNameLookup::Resolved { symbol, .. } = symbols
                    .resolve_qualified_path(
                        &program.side_table,
                        scope,
                        source_id,
                        &segments,
                        NS_DOMAIN,
                    )
                {
                    program.bind_expression_symbol(handle, symbol);
                }
            }
            let domain_args = program
                .ast
                .type_references
                .type_reference_handles(cast.semantic_domain_arguments)
                .to_vec();
            for arg in domain_args {
                resolve_type_reference(program, symbols, scope, source_id, arg);
            }
            None
        }
        ExpressionNode::Indexed(indexed) => {
            resolve_expression(
                program,
                symbols,
                scope,
                source_id,
                indexed.collection,
                false,
            );
            resolve_expression(program, symbols, scope, source_id, indexed.index, false);
            None
        }
        ExpressionNode::Range(range) => {
            resolve_expression(program, symbols, scope, source_id, range.start, false);
            resolve_expression(program, symbols, scope, source_id, range.end, false);
            None
        }
        ExpressionNode::Membership(membership) => {
            resolve_expression(program, symbols, scope, source_id, membership.value, false);
            let domain_idents = program
                .ast
                .expressions
                .identifier_path_members(membership.domain)
                .to_vec();
            if !domain_idents.is_empty() {
                let segments_owned: Vec<String> = domain_idents
                    .iter()
                    .flat_map(|ident| ident.as_str(&program.ast).split("::"))
                    .map(str::to_owned)
                    .collect();
                let segments: Vec<&str> = segments_owned.iter().map(String::as_str).collect();
                let first_span = domain_idents[0].source_span();
                let last_span = domain_idents.last().unwrap().source_span();
                let full_span = SourceSpan::new(
                    first_span.source_id,
                    source_text::Span::new(first_span.span.start, last_span.span.end),
                );
                if !check_ambiguous_case_domain_membership(
                    program, symbols, scope, &segments, full_span,
                ) {
                    match symbols.resolve_qualified_path(
                        &program.side_table,
                        scope,
                        source_id,
                        &segments,
                        NS_DOMAIN | NS_TYPE | NS_VALUE,
                    ) {
                        QualifiedNameLookup::Resolved { symbol, .. } => {
                            program.bind_expression_symbol(handle, symbol);
                        }
                        QualifiedNameLookup::UnknownMember { parent } => {
                            SideTableSymbolIndex::record_refusal(
                                &mut program.side_table,
                                ResolveRefusalKind::UndeclaredType,
                                domain_idents.last().unwrap().source_span(),
                                None,
                                Some(parent),
                            );
                        }
                        QualifiedNameLookup::NotFound => {
                            SideTableSymbolIndex::record_refusal(
                                &mut program.side_table,
                                ResolveRefusalKind::UndeclaredType,
                                domain_idents[0].source_span(),
                                None,
                                None,
                            );
                        }
                    }
                }
            }
            let domain_args = program
                .ast
                .type_references
                .type_reference_handles(membership.domain_arguments)
                .to_vec();
            for arg in domain_args {
                resolve_type_reference(program, symbols, scope, source_id, arg);
            }
            program.expression_symbol(handle)
        }
        ExpressionNode::Member(member) => {
            let receiver_sym =
                resolve_expression(program, symbols, scope, source_id, member.receiver, false);
            if let Some(receiver_symbol) = receiver_sym {
                let owner = symbols.follow_alias_target(receiver_symbol);
                let member_name = member.member.as_str(&program.ast);
                if !member_name.is_empty()
                    && let Some(member_name_id) = symbols.names.lookup(member_name)
                    && let Some(resolved_member) = symbols.find_direct_child_in_namespace(
                        owner,
                        member_name_id,
                        NS_VALUE | NS_TYPE,
                    )
                {
                    program.bind_expression_symbol(handle, resolved_member);
                    return Some(resolved_member);
                }
            }
            None
        }
        ExpressionNode::Borrow(borrow) => {
            resolve_expression(program, symbols, scope, source_id, borrow.target, false);
            None
        }
        ExpressionNode::ArrayLiteral(elements) => {
            let handles = program
                .ast
                .expressions
                .expression_handles(elements)
                .to_vec();
            for element in handles {
                resolve_expression(program, symbols, scope, source_id, element, false);
            }
            None
        }
        ExpressionNode::Atomic(atomic) => {
            resolve_expression(program, symbols, scope, source_id, atomic.value, false);
            if atomic.result.is_valid() {
                resolve_expression(program, symbols, scope, source_id, atomic.result, false);
            }
            None
        }
        ExpressionNode::RequirementBinding(binding) => {
            resolve_expression(program, symbols, scope, source_id, binding.machine, false);
            let args = program
                .ast
                .type_references
                .type_reference_handles(binding.trait_arguments)
                .to_vec();
            for arg in args {
                resolve_type_reference(program, symbols, scope, source_id, arg);
            }
            None
        }
        ExpressionNode::TypeExpression(type_ref) => {
            resolve_generic_argument_type_reference(program, symbols, scope, source_id, type_ref)
        }
        ExpressionNode::ZeroValue(type_ref) => {
            resolve_type_reference(program, symbols, scope, source_id, type_ref)
        }
        ExpressionNode::SavedSubject(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::String(_) => None,
    }
}

fn resolve_call_expression(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: ExpressionHandle,
    call: &TableCallExpression,
) -> Option<SymbolId> {
    let receiver_symbol = if call.receiver.is_valid() {
        resolve_expression(program, symbols, scope, source_id, call.receiver, false)
    } else {
        None
    };
    for static_arg in &call.machine_arguments {
        resolve_static_machine_argument(
            program,
            symbols,
            scope,
            source_id,
            static_arg,
            NS_TYPE | NS_VALUE,
        );
    }
    let arg_handles = program
        .ast
        .expressions
        .expression_handles(call.arguments)
        .to_vec();
    let argument_count = arg_handles.len();
    let is_root_binding_call =
        syntax_trees::root_bindings::is_root_binding_candidate(&program.ast, call);
    for (arg_index, arg) in arg_handles.into_iter().enumerate() {
        // `Build::bind(builder, <target>::<EntrySlot>, <implementation>)`: the middle
        // argument is a target entry-slot descriptor, not an ordinary runtime value.
        if is_root_binding_call && arg_index == 1 {
            continue;
        }
        resolve_expression(program, symbols, scope, source_id, arg, false);
    }

    let mut route = CallRoute {
        kind: CallRouteKind::Ordinary,
        operation: 0,
    };
    if call.receiver.is_valid() {
        let method_name = call.target.as_str(&program.ast);
        if let ExpressionNode::Name { members, .. } =
            program.ast.expressions.expression(call.receiver)
            && let Some(receiver_ident) = program
                .ast
                .expressions
                .identifier_path_members(*members)
                .last()
        {
            match (receiver_ident.as_str(&program.ast), method_name) {
                ("root", "file" | "directory" | "package" | "source" | "sources") => {
                    route.kind = CallRouteKind::RootPath;
                }
                ("root", "description" | "project" | "metadata") => {
                    route.kind = CallRouteKind::RootDescription;
                }
                ("product", "executable" | "library" | "test" | "artifact") => {
                    route.kind = CallRouteKind::Product;
                }
                _ => {}
            }
        }
    }

    let resolved_callee = if call.callee.is_valid() {
        if let ExpressionNode::Name {
            members,
            application,
        } = program.ast.expressions.expression(call.callee).clone()
        {
            if let Some(app) = application {
                for arg in &app.arguments {
                    resolve_static_machine_argument(
                        program,
                        symbols,
                        scope,
                        source_id,
                        arg,
                        NS_TYPE | NS_VALUE,
                    );
                }
            }
            let member_idents = program
                .ast
                .expressions
                .identifier_path_members(members)
                .to_vec();
            let segments_owned: Vec<String> = member_idents
                .iter()
                .flat_map(|ident| ident.as_str(&program.ast).split("::"))
                .map(str::to_owned)
                .collect();
            let segments: Vec<&str> = segments_owned.iter().map(String::as_str).collect();
            match symbols.resolve_qualified_path(
                &program.side_table,
                scope,
                source_id,
                &segments,
                NS_VALUE | NS_TYPE | NS_MATHEMATICAL | NS_DOMAIN | NS_CONFORMANCE,
            ) {
                QualifiedNameLookup::Resolved {
                    symbol,
                    public_only,
                } => {
                    if public_only {
                        route.kind = CallRouteKind::PublicOnly;
                    }
                    let selected = if symbols.is_overloaded_machine(symbol) {
                        symbols
                            .select_overload_by_arity(symbol, argument_count)
                            .unwrap_or(symbol)
                    } else {
                        symbol
                    };
                    program.bind_expression_symbol(call.callee, selected);
                    Some(selected)
                }
                QualifiedNameLookup::UnknownMember { parent } => {
                    let span = member_idents
                        .last()
                        .map_or(SourceSpan::default(), |ident| ident.source_span());
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredIdentifier,
                        span,
                        None,
                        Some(parent),
                    );
                    None
                }
                QualifiedNameLookup::NotFound => {
                    let span = member_idents
                        .first()
                        .map_or(SourceSpan::default(), |ident| ident.source_span());
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredIdentifier,
                        span,
                        None,
                        None,
                    );
                    None
                }
            }
        } else {
            resolve_expression(program, symbols, scope, source_id, call.callee, true)
        }
    } else {
        let target_text = call.target.as_str(&program.ast).to_owned();
        if target_text.is_empty() {
            None
        } else if receiver_symbol.is_some_and(|sym| {
            symbols.record(sym).is_some_and(|record| {
                record.kind == SideTableSymbolKind::Module
                    || (record.kind == SideTableSymbolKind::Data
                        && symbols
                            .build_prelude_module()
                            .is_some_and(|prelude_module| record.parent == Some(prelude_module)))
            })
        }) && let ExpressionNode::Name { members, .. } =
            program.ast.expressions.expression(call.receiver)
            && let Some(receiver_ident) = program
                .ast
                .expressions
                .identifier_path_members(*members)
                .last()
        {
            // Namespace-qualified call parsed with a module receiver (e.g. `Build::bind(...)`,
            // `Build::dependency(...)`, `Optimizations::enable(...)`). Resolve through the
            // module alias so `public` visibility and unknown-member refusals fail closed.
            let receiver_text = receiver_ident.as_str(&program.ast).to_owned();
            let mut segments_owned = vec![receiver_text];
            segments_owned.extend(target_text.split("::").map(str::to_owned));
            let segments: Vec<&str> = segments_owned.iter().map(String::as_str).collect();
            match symbols.resolve_qualified_path(
                &program.side_table,
                scope,
                source_id,
                &segments,
                NS_VALUE | NS_TYPE | NS_MATHEMATICAL | NS_DOMAIN | NS_CONFORMANCE,
            ) {
                QualifiedNameLookup::Resolved {
                    symbol,
                    public_only,
                } => {
                    if public_only {
                        route.kind = CallRouteKind::PublicOnly;
                    }
                    let selected = if symbols.is_overloaded_machine(symbol) {
                        symbols
                            .select_overload_by_arity(symbol, argument_count)
                            .unwrap_or(symbol)
                    } else {
                        symbol
                    };
                    Some(selected)
                }
                QualifiedNameLookup::UnknownMember { parent } => {
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredIdentifier,
                        call.target.source_span(),
                        None,
                        Some(parent),
                    );
                    None
                }
                QualifiedNameLookup::NotFound => {
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredIdentifier,
                        call.target.source_span(),
                        None,
                        None,
                    );
                    None
                }
            }
        } else {
            let segments: Vec<&str> = target_text.split("::").collect();
            match symbols.resolve_qualified_path(
                &program.side_table,
                scope,
                source_id,
                &segments,
                NS_VALUE | NS_TYPE | NS_MATHEMATICAL | NS_DOMAIN | NS_CONFORMANCE,
            ) {
                QualifiedNameLookup::Resolved {
                    symbol,
                    public_only,
                } => {
                    if public_only {
                        route.kind = CallRouteKind::PublicOnly;
                    }
                    let selected = if symbols.is_overloaded_machine(symbol) {
                        symbols
                            .select_overload_by_arity(symbol, argument_count)
                            .unwrap_or(symbol)
                    } else {
                        symbol
                    };
                    Some(selected)
                }
                QualifiedNameLookup::UnknownMember { parent } => {
                    SideTableSymbolIndex::record_refusal(
                        &mut program.side_table,
                        ResolveRefusalKind::UndeclaredIdentifier,
                        call.target.source_span(),
                        None,
                        Some(parent),
                    );
                    None
                }
                QualifiedNameLookup::NotFound => {
                    // Receiver method calls (`value.method(...)`) are resolved during typing
                    // once the receiver's type is known.
                    if !call.receiver.is_valid() {
                        SideTableSymbolIndex::record_refusal(
                            &mut program.side_table,
                            ResolveRefusalKind::UndeclaredIdentifier,
                            call.target.source_span(),
                            None,
                            None,
                        );
                    }
                    None
                }
            }
        }
    };

    program.record_call_route(handle, route);
    if let Some(callee_symbol) = resolved_callee {
        program.bind_expression_symbol(handle, callee_symbol);
    }
    resolved_callee
}

fn check_ambiguous_case_domain_membership(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    segments: &[&str],
    full_span: SourceSpan,
) -> bool {
    if segments.len() != 2 {
        return false;
    }
    let Some(owner_sym) = symbols.lexical_candidate(scope, segments[0], NS_TYPE) else {
        return false;
    };
    let owner_target = symbols.follow_alias_target(owner_sym);
    if !symbols
        .record(owner_target)
        .is_some_and(|record| record.kind == SideTableSymbolKind::Data)
    {
        return false;
    }
    let Some(leaf_name_id) = symbols.names.lookup(segments[1]) else {
        return false;
    };
    let Some(variant_sym) = symbols.find_direct_child_by_name_and_kind(
        owner_target,
        leaf_name_id,
        SideTableSymbolKind::Variant,
    ) else {
        return false;
    };
    let Some(domain_sym) = symbols.lexical_candidate(scope, segments[1], NS_DOMAIN) else {
        return false;
    };
    let domain_matches_owner = symbols
        .record(domain_sym)
        .and_then(|record| record.item_handle)
        .is_some_and(|item_handle| match program.ast.root_item(item_handle) {
            Item::Domain(domain) => {
                let raw = domain.name.as_str(&program.ast);
                raw.strip_suffix(segments[1])
                    .and_then(|prefix| prefix.strip_suffix("::"))
                    .is_some_and(|carrier| carrier == segments[0])
            }
            _ => false,
        });
    if !domain_matches_owner {
        return false;
    }
    SideTableSymbolIndex::record_refusal(
        &mut program.side_table,
        ResolveRefusalKind::AmbiguousMembership,
        full_span,
        Some(variant_sym),
        Some(domain_sym),
    );
    true
}

fn resolve_struct_literal(
    program: &mut ResolvedSyntaxProgram,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: ExpressionHandle,
    literal: &TableStructLiteral,
) -> Option<SymbolId> {
    if literal.application_type.is_valid() {
        resolve_type_reference(program, symbols, scope, source_id, literal.application_type);
    }

    let ctor_text = literal.constructor_name.as_str(&program.ast).to_owned();
    let resolved = if !ctor_text.is_empty() {
        let segments: Vec<&str> = ctor_text.split("::").collect();
        match symbols.resolve_qualified_path(
            &program.side_table,
            scope,
            source_id,
            &segments,
            NS_TYPE | NS_VALUE,
        ) {
            QualifiedNameLookup::Resolved { symbol, .. } => {
                program.bind_expression_symbol(handle, symbol);
                Some(symbol)
            }
            QualifiedNameLookup::UnknownMember { parent } => {
                SideTableSymbolIndex::record_refusal(
                    &mut program.side_table,
                    ResolveRefusalKind::InvalidConstructorApplication,
                    literal.constructor_name.source_span(),
                    None,
                    Some(parent),
                );
                None
            }
            QualifiedNameLookup::NotFound => {
                SideTableSymbolIndex::record_refusal(
                    &mut program.side_table,
                    ResolveRefusalKind::InvalidConstructorApplication,
                    literal.constructor_name.source_span(),
                    None,
                    None,
                );
                None
            }
        }
    } else {
        None
    };

    let fields = program
        .ast
        .expressions
        .struct_fields(literal.fields)
        .to_vec();
    for field in fields {
        resolve_expression(program, symbols, scope, source_id, field.value, false);
    }

    resolved
}
