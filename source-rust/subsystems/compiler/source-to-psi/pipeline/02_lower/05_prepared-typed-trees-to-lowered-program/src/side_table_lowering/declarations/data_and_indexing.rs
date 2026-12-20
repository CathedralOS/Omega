// Recursive item-tree indexing, topological monomorphic data lowering, nominal source identity, cleanup owner qualification, and proof-only machine detection.

use super::*;

pub(in super::super) fn lower_monomorphic_data_topological(
    context: &mut SideTableContext<'_>,
    bootstrap_machine: MachineId,
    symbol_id: u32,
    item_handle: ItemHandle,
    all_data_items: &[(u32, ItemHandle)],
    skipped_data_symbols: &[u32],
    visiting: &mut Vec<u32>,
    lowered: &mut Vec<(u32, ItemHandle)>,
) -> Checked<()> {
    if context.record_for_symbol(symbol_id).is_some()
        || skipped_data_symbols.contains(&symbol_id)
        || visiting.contains(&symbol_id)
    {
        return Ok(());
    }
    let Item::Data(definition) = context.syntax.items.item(item_handle) else {
        return Ok(());
    };
    if !definition.type_parameters.is_empty() {
        return Ok(());
    }
    visiting.push(symbol_id);

    // Collect referenced monomorphic Data symbols from fields/variants and lower them first
    // so every field/array/element type has a strictly smaller StructuralTypeId than this record.
    let mut dep_symbols: Vec<u32> = Vec::new();
    if let Some(quotient) = &definition.quotient {
        collect_data_dep_symbols_in_type_ref(context, quotient.carrier, &mut dep_symbols);
    }
    let members = context.syntax.items.data_members(definition.members);
    for member in members {
        match member {
            syntax_trees::item::DataMember::Field(field) => {
                collect_data_dep_symbols_in_type_ref(
                    context,
                    field.type_reference,
                    &mut dep_symbols,
                );
            }
            syntax_trees::item::DataMember::Variant(variant) => {
                for field in context.syntax.items.data_payload_fields(variant.payload) {
                    collect_data_dep_symbols_in_type_ref(
                        context,
                        field.type_reference,
                        &mut dep_symbols,
                    );
                }
            }
            _ => {}
        }
    }
    for dep_sym in dep_symbols {
        if dep_sym == symbol_id {
            continue;
        }
        if let Some(&(_, dep_handle)) = all_data_items.iter().find(|&&(sym, _)| sym == dep_sym) {
            lower_monomorphic_data_topological(
                context,
                bootstrap_machine,
                dep_sym,
                dep_handle,
                all_data_items,
                skipped_data_symbols,
                visiting,
                lowered,
            )?;
        }
    }

    if let Some(quotient) = &definition.quotient {
        if let Some(carrier_sym) = context
            .resolved
            .type_symbol(context.dense_index, quotient.carrier)
            && let Some(carrier_record_id) = context.record_for_symbol(carrier_sym.raw())
        {
            context.bind_symbol_record(symbol_id, carrier_record_id);
            visiting.pop();
            lowered.push((symbol_id, item_handle));
            return Ok(());
        }
        visiting.pop();
        return Ok(());
    }
    let record_id =
        context.declare_data_record(bootstrap_machine, symbol_id, definition, &[], &[])?;
    context.bind_symbol_record(symbol_id, record_id);
    visiting.pop();
    lowered.push((symbol_id, item_handle));
    Ok(())
}

pub(super) fn collect_data_dep_symbols_in_type_ref(
    context: &SideTableContext<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
    out: &mut Vec<u32>,
) {
    if !type_ref.is_valid() {
        return;
    }
    if let Some(type_id) = context.type_reference_type(type_ref) {
        collect_data_dep_symbols_in_type_id(context, type_id, out);
    }
}

pub(super) fn collect_data_dep_symbols_in_type_id(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    out: &mut Vec<u32>,
) {
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return;
    };
    match row.kind {
        typed_trees::side_table::TypeKind::Data => {
            if !out.contains(&row.data_first) {
                out.push(row.data_first);
            }
        }
        typed_trees::side_table::TypeKind::Array
        | typed_trees::side_table::TypeKind::Slice
        | typed_trees::side_table::TypeKind::Reference => {
            if let Some(inner) = TypeId::new(row.data_first) {
                collect_data_dep_symbols_in_type_id(context, inner, out);
            }
        }
        typed_trees::side_table::TypeKind::Tuple => {
            let args: Vec<u32> = context
                .typed
                .type_pool
                .arguments_slice(row.data_first, row.data_second)
                .to_vec();
            for raw in args {
                if let Some(elem) = TypeId::new(raw) {
                    collect_data_dep_symbols_in_type_id(context, elem, out);
                }
            }
        }
        _ => {}
    }
}

pub(in super::super) fn index_item_tree(
    context: &mut SideTableContext<'_>,
    item_handle: ItemHandle,
    enclosing: Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
    in_conformance_member: bool,
    data_items: &mut Vec<(u32, ItemHandle)>,
    machine_sources: &mut Vec<(u32, MachineSource)>,
    boundary_items: &mut Vec<(u32, ItemHandle)>,
    nested_in_conformance: &mut Vec<ItemHandle>,
) {
    let symbol_id = context
        .resolved
        .item_symbol(context.dense_index, item_handle)
        .map(|symbol| symbol.raw())
        .unwrap_or(0);
    if symbol_id != 0 {
        context.bind_symbol_item(symbol_id, item_handle);
    }

    match context.syntax.items.item(item_handle) {
        Item::Data(_) => {
            if symbol_id != 0 {
                data_items.push((symbol_id, item_handle));
            }
        }
        Item::Domain(domain_def) => {
            let domain_name = domain_def.name.as_str(context.syntax);
            context.bind_domain(symbol_id, domain_name, item_handle);
        }
        Item::Const(const_def) => {
            let const_name = const_def.name.as_str(context.syntax);
            context.bind_const_item(const_name, item_handle);
        }
        Item::TypeAlias(alias) => {
            let expansion = alias.expansion;
            if expansion.is_valid()
                && let syntax_trees::types::TypeReferenceNode::Callable { signature } =
                    context.syntax.type_references.type_reference(expansion)
                && let Some(type_id) = context.type_reference_type(expansion)
            {
                context.bind_callable_signature(type_id, *signature);
            }
        }
        Item::Machine(machine_decl) => {
            let slot = context
                .dense_index
                .item_index(item_handle)
                .expect("indexed syntax item");
            context.enclosing_parameters[slot] = enclosing;
            if in_conformance_member {
                nested_in_conformance.push(item_handle);
            }
            if machine_decl.bodyless || machine_decl.boundary {
                boundary_items.push((symbol_id, item_handle));
            } else if symbol_id != 0 || in_conformance_member {
                machine_sources.push((symbol_id, MachineSource::Item(item_handle)));
            }
            let child_generic = if machine_decl.type_parameters.is_empty() {
                enclosing
            } else {
                Some(machine_decl.type_parameters)
            };
            for nested_handle in machine_decl.nested_machines.handles() {
                index_item_tree(
                    context,
                    nested_handle,
                    child_generic,
                    in_conformance_member,
                    data_items,
                    machine_sources,
                    boundary_items,
                    nested_in_conformance,
                );
            }
        }
        Item::Conformance(conformance) => {
            let member_count = context
                .syntax
                .items
                .conformance_members(conformance.members)
                .len();
            for member_index in 0..member_count {
                let member = &context
                    .syntax
                    .items
                    .conformance_members(conformance.members)[member_index];
                let member_machine = match member {
                    ConformanceMember::Machine(machine_decl)
                    | ConformanceMember::TraitDefault {
                        machine: machine_decl,
                        ..
                    }
                    | ConformanceMember::Synthesized(machine_decl) => Some(machine_decl),
                    ConformanceMember::Selection { .. } => None,
                };
                if let Some(machine_decl) = member_machine {
                    let member_source = MachineSource::ConformanceMember {
                        conformance_item: item_handle,
                        member_index,
                    };
                    let member_symbol = context
                        .resolved
                        .conformance_member_symbol(symbol_id, member_index);
                    if let Some(member) = member_symbol {
                        context.bind_conformance_member(member.raw(), item_handle, member_index);
                    }
                    // Single-member conformances can be referenced by the conformance symbol
                    // itself, so bind `symbol_id` to member 0 alongside the member symbol.
                    if symbol_id != 0 && member_count == 1 {
                        context.bind_conformance_member(symbol_id, item_handle, member_index);
                    }
                    let child_generic = (!machine_decl.type_parameters.is_empty())
                        .then_some(machine_decl.type_parameters)
                        .or(enclosing);
                    for nested_handle in machine_decl.nested_machines.handles() {
                        index_item_tree(
                            context,
                            nested_handle,
                            child_generic,
                            true,
                            data_items,
                            machine_sources,
                            boundary_items,
                            nested_in_conformance,
                        );
                    }
                    machine_sources.push((
                        member_symbol.map_or(0, |member| member.raw()),
                        member_source,
                    ));
                }
            }
        }
        Item::Trait(trait_def) => {
            let trait_generic =
                (!trait_def.type_parameters.is_empty()).then_some(trait_def.type_parameters);
            for &sig_handle in context.syntax.items.state_signatures(trait_def.machines) {
                let state_sig = context.syntax.items.state_signature(sig_handle);
                if let Some(default_body) = state_sig.default_body {
                    let child_generic = (!state_sig.type_parameters.is_empty())
                        .then_some(state_sig.type_parameters)
                        .or(trait_generic);
                    for nested_handle in default_body.nested_machines.handles() {
                        index_item_tree(
                            context,
                            nested_handle,
                            child_generic,
                            false,
                            data_items,
                            machine_sources,
                            boundary_items,
                            nested_in_conformance,
                        );
                    }
                }
            }
        }
        _ => {}
    }
}

pub(in crate::side_table_lowering) fn needs_static_arguments(
    context: &SideTableContext<'_>,
    machine: &syntax_trees::item::Machine,
) -> bool {
    context
        .syntax
        .items
        .type_parameters(machine.type_parameters)
        .iter()
        .any(|parameter| {
            !matches!(
                parameter.kind,
                syntax_trees::item::TypeParameterKind::Value { .. }
            )
        })
}

/// The selected syntax declaration supplies the file. Two imported machines
/// can have the same name, even when their packages also share a filename.
pub(in crate::side_table_lowering) struct NominalSource {
    pub(in crate::side_table_lowering) crypto_round: Option<terminal_psi::CheckedCryptoRound>,
    pub(in crate::side_table_lowering) package: Option<semantic_vocabulary::PackageKeyIdentity>, // None for toolchain sources.
    owner: String, // Encoded `OwnerForm::Package` or `OwnerForm::ToolchainSource` atom.
    pub(in crate::side_table_lowering) path: String, // `<logical_filename>::<declaration_name>`.
}

impl NominalSource {
    pub(in crate::side_table_lowering) fn identity(&self, state: Option<&str>) -> String {
        use application_identity::type_identity::{
            encoding::{atom, compound},
            vocabulary::{Label, NameForm},
        };
        let path = match state {
            Some(state) => format!("{}::{state}", self.path),
            None => self.path.clone(),
        };
        compound(
            NameForm::Nominal,
            [self.owner.clone(), atom(Label::Path, &path)],
        )
    }
}

pub(in crate::side_table_lowering) fn nominal_source(
    sources: &source_symbol_table::source_inputs::SourceMap,
    source: source_text::SourceId,
    name: &str,
    machine: MachineId,
) -> Checked<NominalSource> {
    use application_identity::type_identity::{encoding::byte_atom, vocabulary::OwnerForm};
    let missing = || {
        refuse(
            machine,
            Construct::Machine,
            Unserved::Type("missing nominal declaration source owner"),
        )
    };
    let file = sources.get(source).ok_or_else(missing)?;
    let package = match file.package_identity {
        None if !file.origin.is_toolchain() => Some(
            semantic_vocabulary::PackageKeyIdentity::from_digest(
                sources.content_digest(source).ok_or_else(missing)?,
            )
            .ok_or_else(missing)?,
        ),
        other => other,
    };
    let (owner, filename) = match package {
        Some(key) => (
            byte_atom(OwnerForm::Package, &key.digest()),
            file.logical_filename().map_err(|_| missing())?,
        ),
        None => {
            // Virtual toolchain entries are their own roots. Their canonical
            // consumed path still names the unit even when strip_prefix
            // would leave an empty filename.
            let unit = source_admission::source_identity::consumed_source_unit_with_digest(
                file,
                false,
                sources.content_digest(source).ok_or_else(missing)?,
            )
            .map_err(|_| missing())?;
            let digest = sources
                .toolchain_source_identity_digest(source)
                .map_err(|_| missing())?;
            (
                byte_atom(OwnerForm::ToolchainSource, &digest),
                unit.relative_path().join("/"),
            )
        }
    };
    let path = format!("{filename}::{name}");
    Ok(NominalSource {
        crypto_round: checked_crypto_round(&filename, name, file.source.as_bytes()),
        package,
        owner,
        path,
    })
}

/// Authenticate the whole portable implementation, including private helpers.
/// A matching name alone must never authorize a hardware replacement.
fn checked_crypto_round(
    filename: &str,
    name: &str,
    implementation: &[u8],
) -> Option<terminal_psi::CheckedCryptoRound> {
    use terminal_psi::CheckedCryptoRound as Round;

    const AES: [u8; 32] = [
        0xc1, 0x5a, 0x22, 0x8a, 0x1e, 0x01, 0xca, 0xdc, 0x99, 0x60, 0x2c, 0x3d, 0xae, 0xc3, 0xd8,
        0xdc, 0xe2, 0x0d, 0x9f, 0xce, 0x66, 0x55, 0xc5, 0x9b, 0x53, 0x57, 0x53, 0xdf, 0xed, 0xd0,
        0x35, 0xd6,
    ];
    const SHA256: [u8; 32] = [
        0x61, 0xd0, 0x51, 0xb0, 0xb2, 0x4e, 0x33, 0x8d, 0x7a, 0x2d, 0x12, 0xb3, 0xe9, 0x1d, 0xbf,
        0x74, 0xe0, 0x57, 0x54, 0xc4, 0x76, 0xef, 0x9a, 0x2a, 0xf1, 0x29, 0xc8, 0x56, 0xc4, 0x9b,
        0xad, 0x60,
    ];
    let (round, expected) = match (filename, name) {
        ("simd/aes.omg", "aes_encrypt_round") => (Round::AesEncrypt, AES),
        ("simd/aes.omg", "aes_encrypt_last_round") => (Round::AesEncryptLast, AES),
        ("simd/aes.omg", "aes_decrypt_round") => (Round::AesDecrypt, AES),
        ("simd/aes.omg", "aes_decrypt_last_round") => (Round::AesDecryptLast, AES),
        ("simd/sha256.omg", "sha256_rounds2") => (Round::Sha256Rounds2, SHA256),
        ("simd/sha256.omg", "sha256_msg1") => (Round::Sha256Message1, SHA256),
        ("simd/sha256.omg", "sha256_msg2") => (Round::Sha256Message2, SHA256),
        _ => return None,
    };
    (wire::crypto::sha256::Sha256::digest(implementation) == expected).then_some(round)
}

/// Retain the declaring source of a nominal cleanup. A standalone file has no
/// admitted package graph, so use its own captured revision and logical path.
pub(in crate::side_table_lowering) fn qualify_cleanup_owners(
    context: &mut SideTableContext<'_>,
    sources: &source_symbol_table::source_inputs::SourceMap,
    machine: MachineId,
) -> Checked<()> {
    for &handle in &context.syntax.roots.items {
        let Item::Data(definition) = context.syntax.items.item(handle) else {
            continue;
        };
        let Some(symbol) = context.resolved.item_symbol(context.dense_index, handle) else {
            continue;
        };
        let Some(record) = context
            .record_for_symbol(symbol.raw())
            .and_then(|id| context.records.get_mut(id))
        else {
            continue;
        };
        let source = definition.name.source_span().source_id;
        let nominal = nominal_source(
            sources,
            source,
            definition.name.as_str(context.syntax),
            machine,
        );
        let identity = match nominal {
            Ok(nominal) => nominal.identity(None),
            Err(error) if definition.cleanup_selection.is_some() => return Err(error),
            Err(_) => continue,
        };
        if let Some(cleanup) = &mut record.cleanup {
            cleanup.declaration_identity = identity.clone();
        }
        if !record.identity.starts_with("named(") {
            record.identity = identity;
        }
    }
    Ok(())
}

fn type_is_mathematical_only(
    context: &SideTableContext<'_>,
    type_id: typed_trees::side_table::TypeId,
    visiting: &mut Vec<u32>,
    depth: usize,
) -> bool {
    if depth > 16 {
        return false;
    }
    let pool = &context.typed.type_pool;
    let Some(row) = pool.row(type_id) else {
        return false;
    };
    match row.kind {
        typed_trees::side_table::TypeKind::GenericInstance => {
            if matches!(
                context.resolved.intrinsic(row.data_first),
                Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::TypeWitness)
            ) {
                return true;
            }
            if visiting.contains(&row.data_first) {
                return true;
            }
            let Some(item_handle) = context.item_for_symbol(row.data_first) else {
                return false;
            };
            visiting.push(row.data_first);
            let found = data_item_is_mathematical_only(context, item_handle, visiting, depth + 1);
            visiting.pop();
            found
        }
        typed_trees::side_table::TypeKind::Data => {
            if visiting.contains(&row.data_first) {
                return true;
            }
            let Some(item_handle) = context.item_for_symbol(row.data_first) else {
                return false;
            };
            visiting.push(row.data_first);
            let found = data_item_is_mathematical_only(context, item_handle, visiting, depth + 1);
            visiting.pop();
            found
        }
        _ => false,
    }
}

fn data_item_is_mathematical_only(
    context: &SideTableContext<'_>,
    item_handle: syntax_trees::item::ItemHandle,
    visiting: &mut Vec<u32>,
    depth: usize,
) -> bool {
    let syntax_trees::item::Item::Data(definition) = context.syntax.items.item(item_handle) else {
        return false;
    };
    if let Some(quotient) = &definition.quotient
        && context
            .type_reference_type(quotient.carrier)
            .is_some_and(|carrier| type_is_mathematical_only(context, carrier, visiting, depth + 1))
    {
        return true;
    }
    context
        .syntax
        .items
        .data_members(definition.members)
        .iter()
        .any(|member| match member {
            syntax_trees::item::DataMember::Field(field) => context
                .type_reference_type(field.type_reference)
                .is_some_and(|field_ty| {
                    type_is_mathematical_only(context, field_ty, visiting, depth + 1)
                }),
            syntax_trees::item::DataMember::Variant(variant) => context
                .syntax
                .items
                .data_payload_fields(variant.payload)
                .iter()
                .any(|field| {
                    context
                        .type_reference_type(field.type_reference)
                        .is_some_and(|field_ty| {
                            type_is_mathematical_only(context, field_ty, visiting, depth + 1)
                        })
                }),
            _ => false,
        })
}

pub(super) fn is_mathematical_proof_only_machine(
    context: &SideTableContext<'_>,
    machine_decl: &syntax_trees::item::Machine,
) -> bool {
    let syntax = context.syntax;
    if let &[state_handle] = syntax.items.state_handles(machine_decl.states) {
        let state = syntax.items.state(state_handle);
        let mut visiting = Vec::new();
        let carries_mathematical_type = (state.return_type.is_valid()
            && context
                .type_reference_type(state.return_type)
                .is_some_and(|ty| type_is_mathematical_only(context, ty, &mut visiting, 0)))
            || syntax
                .items
                .state_parameters(state.parameters)
                .iter()
                .any(|&handle| {
                    let formal = syntax.items.state_parameter(handle);
                    visiting.clear();
                    context
                        .type_reference_type(formal.type_reference)
                        .is_some_and(|ty| type_is_mathematical_only(context, ty, &mut visiting, 0))
                });
        if carries_mathematical_type
            && machine_decl.type_parameters.is_empty()
            && context.indexed.records.is_empty()
        {
            return true;
        }
    }
    if machine_decl.is_public
        || !machine_decl.type_parameters.is_empty()
        || !machine_decl.nested_machines.is_empty()
    {
        return false;
    }
    let syntax = context.syntax;
    let &[state_handle] = syntax.items.state_handles(machine_decl.states) else {
        return false;
    };
    let state = syntax.items.state(state_handle);
    // Identity over runtime records has ordinary field obligations, even
    // when the body consists entirely of citations to other machines.
    if syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .any(|&handle| {
            let formal = syntax.items.state_parameter(handle);
            formal.relevance != language_core::BindingRelevance::Erased
                && context
                    .type_reference_type(formal.type_reference)
                    .is_some_and(|ty| {
                        let pool = &context.typed.type_pool;
                        pool.row(pool.peel_references(ty)).is_some_and(|row| {
                            matches!(
                                row.kind,
                                typed_trees::side_table::TypeKind::Data
                                    | typed_trees::side_table::TypeKind::GenericInstance
                            ) && context.record_for_symbol(row.data_first).is_some()
                        })
                    })
        })
    {
        return false;
    }
    let returns_unit = !state.return_type.is_valid()
        || matches!(
            syntax.type_references.type_reference(state.return_type),
            syntax_trees::types::TypeReferenceNode::Unit
        );
    if !returns_unit {
        return false;
    }
    // A primitive identity is a runtime proof obligation even for an empty body.
    if syntax
        .items
        .capability_contracts(machine_decl.contracts)
        .iter()
        .chain(syntax.items.capability_contracts(state.contracts))
        .flat_map(|contract| syntax.items.proof_facts(contract.facts))
        .any(|fact| {
            let syntax_trees::item::ProofFact::Expression(expression) = fact else {
                return false;
            };
            let syntax_trees::expression::ExpressionNode::Call(call) =
                syntax.expressions.expression(*expression)
            else {
                return false;
            };
            super::super::contracts::is_identity(context, *expression, call)
                && syntax
                    .expressions
                    .expression_handles(call.arguments)
                    .iter()
                    .any(|argument| {
                        context
                            .effective_expression_type(None, *argument)
                            .and_then(|carrier| {
                                super::super::contracts::scalar_type_from_type_id(context, carrier)
                            })
                            .is_some()
                    })
        })
    {
        return false;
    }
    let statements = syntax.items.statements(state.statements);
    let only_proof_calls =
        statements
            .iter()
            .all(|&stmt_h| match syntax.statements.statement(stmt_h) {
                syntax_trees::statement::StatementNode::Call(_) => true,
                syntax_trees::statement::StatementNode::Transition(transfer)
                    if matches!(
                        transfer.guard,
                        syntax_trees::statement::TransitionGuardNode::Always
                    ) && transfer.patterns.is_empty() =>
                {
                    syntax
                        .statements
                        .transition_target(transfer.target)
                        .expression()
                        .is_some_and(|expr_h| {
                            matches!(
                                syntax.expressions.expression(expr_h),
                                syntax_trees::expression::ExpressionNode::Call(_)
                            )
                        })
                }
                _ => false,
            });
    if !only_proof_calls {
        return false;
    }
    syntax
        .items
        .capability_contracts(machine_decl.contracts)
        .iter()
        .chain(syntax.items.capability_contracts(state.contracts).iter())
        .any(|contract| {
            matches!(
                contract.kind,
                syntax_trees::item::CapabilityContractKind::Requires
                    | syntax_trees::item::CapabilityContractKind::Ensures
            ) && syntax.items.proof_facts(contract.facts).iter().any(|fact| {
                let syntax_trees::item::ProofFact::Expression(expr_h) = fact else {
                    return false;
                };
                match syntax.expressions.expression(*expr_h) {
                    syntax_trees::expression::ExpressionNode::Call(call) => {
                        let target = call.target.as_str(syntax);
                        let leaf = if !target.is_empty() {
                            target.rsplit("::").next().unwrap_or(target)
                        } else if call.callee.is_valid()
                            && let syntax_trees::expression::ExpressionNode::Name {
                                members, ..
                            } = syntax.expressions.expression(call.callee)
                        {
                            syntax
                                .expressions
                                .identifier_path_members(*members)
                                .last()
                                .map(|ident| ident.as_str(syntax))
                                .unwrap_or("")
                        } else {
                            ""
                        };
                        leaf == "Identity"
                            || leaf == "IsMere"
                            || syntax.roots.mathematical_definitions.iter().any(|&h| {
                                syntax.root_mathematical_definition(h).name.as_str(syntax) == leaf
                                    && math_def_is_non_scalar_predicate(context, h)
                            })
                    }
                    _ => false,
                }
            })
        })
}

/// Returns true unless `def_handle` is a monomorphic predicate whose parameters
/// are all concrete runtime scalars (e.g. `let nonzero(v: i32): |proof|::Strict<0>`).
/// Fail-closed: generic, nullary, or unresolved definitions return `true`.
pub(super) fn math_def_is_non_scalar_predicate(
    context: &SideTableContext<'_>,
    def_handle: syntax_trees::item::MathematicalDefinitionHandle,
) -> bool {
    let syntax = context.syntax;
    let def = syntax.root_mathematical_definition(def_handle);
    if !def.type_parameters.is_empty() {
        return true;
    }
    let params = syntax.items.mathematical_parameters(def.parameters);
    if params.is_empty() {
        return true;
    }
    params.iter().any(|&param_handle| {
        let param = syntax.items.mathematical_parameter(param_handle);
        match syntax.items.mathematical_type(param.ty) {
            syntax_trees::item::MathematicalTypeNode::Ordinary(type_ref) => context
                .type_reference_type(*type_ref)
                .and_then(|ty| super::super::contracts::scalar_type_from_type_id(context, ty))
                .is_none(),
            _ => true,
        }
    })
}
