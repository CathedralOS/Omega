// Core side-table lowering driver, boundary service propagation, and callback conformance queueing.

use super::*;

pub(in crate::side_table_lowering) fn resolve_side_table_numeric_intrinsic(
    result_policy: Option<crate::body::Policy>,
    declaration: language_core::float_operations::FloatDeclaration,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Option<numerics::intrinsics::NumericIntrinsic> {
    use language_core::float_operations::FloatCarrier;
    use numerics::integer_carrier::FixedInteger;
    use numerics::intrinsics::{
        FloatBuiltin, NumericIntrinsic, NumericResult, NumericType, PrimitiveFloatBinaryOperation,
    };
    use semantic_vocabulary::{IeeeFloatFormat, ScalarType};

    let scalar_to_numeric = |scalar: ScalarType| -> Option<NumericType> {
        match scalar {
            ScalarType::Integer(carrier) => semantic_vocabulary::fixed_integer_type(carrier)
                .ok()
                .map(NumericType::Integer),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => Some(NumericType::F32),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => Some(NumericType::F64),
            ScalarType::BooleanBits(_) | ScalarType::Callable(_) => None,
        }
    };

    if !boundary.structural_parameters.is_empty()
        || boundary.parameter_order.len() != boundary.scalar_parameters.len()
    {
        return None;
    }
    let validate_signature = |meaning: NumericIntrinsic| {
        let signature = meaning.signature()?;
        let result = match &boundary.result {
            terminal_psi::BoundaryMachineResult::Scalar(qualified) => match qualified.scalar_type {
                ScalarType::BooleanBits(_) => Some(NumericResult::Boolean),
                other => scalar_to_numeric(other).map(NumericResult::Primitive),
            },
            terminal_psi::BoundaryMachineResult::Structural(_) => Some(NumericResult::FloatClass),
            terminal_psi::BoundaryMachineResult::Unit => None,
        };
        (signature.accepts(
            boundary
                .scalar_parameters
                .iter()
                .copied()
                .map(scalar_to_numeric),
            result,
        ) && terminal_semantics::numeric_primitives::float_declaration(meaning).ok()?
            == declaration)
            .then_some(meaning)
    };
    if let Some(operation) = match declaration.name {
        "Float::add" => Some(PrimitiveFloatBinaryOperation::Add),
        "Float::subtract" => Some(PrimitiveFloatBinaryOperation::Subtract),
        "Float::multiply" => Some(PrimitiveFloatBinaryOperation::Multiply),
        "Float::divide" => Some(PrimitiveFloatBinaryOperation::Divide),
        "Float::equal" => Some(PrimitiveFloatBinaryOperation::Equal),
        "Float::not_equal" => Some(PrimitiveFloatBinaryOperation::NotEqual),
        "Float::less" => Some(PrimitiveFloatBinaryOperation::Less),
        "Float::less_or_equal" => Some(PrimitiveFloatBinaryOperation::LessOrEqual),
        "Float::greater" => Some(PrimitiveFloatBinaryOperation::Greater),
        "Float::greater_or_equal" => Some(PrimitiveFloatBinaryOperation::GreaterOrEqual),
        _ => None,
    } {
        let format = match boundary.scalar_parameters.first() {
            Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)) => {
                numeric_literals::FloatFormat::F32
            }
            Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)) => {
                numeric_literals::FloatFormat::F64
            }
            _ => return None,
        };
        return validate_signature(NumericIntrinsic::FloatBinary { operation, format });
    }

    let numeric_type = |carrier| {
        Some(match carrier {
            FloatCarrier::Float => return None,
            FloatCarrier::F32 => NumericType::F32,
            FloatCarrier::F64 => NumericType::F64,
            FloatCarrier::I8 => NumericType::Integer(FixedInteger::signed(8)),
            FloatCarrier::I16 => NumericType::Integer(FixedInteger::signed(16)),
            FloatCarrier::I32 => NumericType::Integer(FixedInteger::signed(32)),
            FloatCarrier::I64 => NumericType::Integer(FixedInteger::signed(64)),
            FloatCarrier::U8 => NumericType::Integer(FixedInteger::unsigned(8)),
            FloatCarrier::U16 => NumericType::Integer(FixedInteger::unsigned(16)),
            FloatCarrier::U32 => NumericType::Integer(FixedInteger::unsigned(32)),
            FloatCarrier::U64 => NumericType::Integer(FixedInteger::unsigned(64)),
        })
    };
    let target = numeric_type(declaration.owner)?;
    let method_name = declaration.member;
    let meaning = if let Some(source) = declaration.conversion_source {
        let source = numeric_type(source)?;
        NumericIntrinsic::Conversion {
            source,
            target,
            domain: crate::body::Policy::domain(result_policy),
        }
    } else {
        let format = match target {
            NumericType::F32 => numeric_literals::FloatFormat::F32,
            NumericType::F64 => numeric_literals::FloatFormat::F64,
            _ => return None,
        };
        if method_name == "negate" {
            NumericIntrinsic::Negation(format)
        } else {
            FloatBuiltin::from_name(method_name)?.intrinsic(format)
        }
    };
    validate_signature(meaning)
}

// A type argument contributes its identity even when no value of that
// type crosses the boundary. Keep all width bits in the compiler atom.
pub(in crate::side_table_lowering) fn boundary_boolean_identity(
    pool: &typed_trees::side_table::TypePool,
    ty: typed_trees::side_table::TypeId,
) -> Option<String> {
    if pool.kind(ty)? != typed_trees::side_table::TypeKind::Bool {
        return None;
    }
    Some(application_identity::type_identity::compiler_type_identity(
        &pool.scalar_name(ty)?,
    ))
}

pub(in crate::side_table_lowering) fn boundary_method_operands(
    pool: &typed_trees::side_table::TypePool,
    type_args: &[u32],
    const_overrides: &[(usize, u64)],
) -> Option<Vec<(semantic_vocabulary::CallingOperandKind, String)>> {
    use application_identity::type_identity::{
        compiler_type_identity,
        encoding::{atom, compound},
        vocabulary::{IndexForm, TypeForm},
    };
    use semantic_vocabulary::CallingOperandKind;
    use typed_trees::side_table::TypeId;

    let total = type_args.len().max(
        const_overrides
            .iter()
            .map(|&(slot, _)| slot + 1)
            .max()
            .unwrap_or(0),
    );
    if total == 0 {
        return None;
    }
    let mut operands = Vec::with_capacity(total);
    for slot in 0..total {
        let ty = type_args.get(slot).copied().and_then(TypeId::new);
        let constant = const_overrides
            .iter()
            .find_map(|&(index, value)| (index == slot).then_some(value))
            .or_else(|| pool.const_u64_value(ty?));
        if let Some(value) = constant {
            operands.push((
                CallingOperandKind::Const,
                compound(
                    TypeForm::IndexExpression,
                    [atom(IndexForm::Integer, &value.to_string())],
                ),
            ));
            continue;
        }
        let ty = ty?;
        let identity = match ty {
            TypeId::I8 => compiler_type_identity("i8"),
            TypeId::I16 => compiler_type_identity("i16"),
            TypeId::I32 => compiler_type_identity("i32"),
            TypeId::I64 => compiler_type_identity("i64"),
            TypeId::U8 => compiler_type_identity("u8"),
            TypeId::U16 => compiler_type_identity("u16"),
            TypeId::U32 => compiler_type_identity("u32"),
            TypeId::U64 => compiler_type_identity("u64"),
            _ => boundary_boolean_identity(pool, ty)?,
        };
        operands.push((CallingOperandKind::Type, identity));
    }
    Some(operands)
}

#[allow(clippy::too_many_arguments)]
pub(in crate::side_table_lowering) fn lower_from_side_tables_internal(
    input: SideTableLoweringInput<'_>,
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
    target: SideTableTarget<'_>,
    extra_root_symbols: &[u32],
    provider_conformance_symbols: &[(u32, bool)],
    calling_policy_specs: &[SideTableCallingPolicySpec],
    prepared_provider_selections: &[PreparedProviderSelection],
    closed_native_specializations: &[ClosedNativeSpecialization],
    publication: terminal_codec::TerminalPublication,
    mathematics: Option<&mut MathematicalSignature>,
    scope: EntryScope,
    prelude_reuse: BuildPreludeLoweringReuse<'_>,
) -> Checked<(
    Elaboration,
    Vec<SideTableCallSite>,
    SideTableScratchStats,
    SideTableLoweredRoots,
    Vec<LoweredRequirement>,
)> {
    let entry_fallback = MachineId::new(1).expect("entry machine id");

    // Fail closed if any upstream stage recorded a refusal.
    if !input.resolved.is_ok() {
        return Err(refuse(
            entry_fallback,
            Construct::Machine,
            Unserved::Declaration("upstream Stage 02 ResolvedSideTable contains refusals"),
        ));
    }
    if !input.typed.is_ok() {
        return Err(refuse(
            entry_fallback,
            Construct::Machine,
            Unserved::Typing("upstream Stage 03 TypedSideTable contains refusals"),
        ));
    }
    if !input.prepared.is_ok() {
        return Err(refuse(
            entry_fallback,
            Construct::Machine,
            Unserved::Declaration("upstream Stage 04 PreparedSideTable contains refusals"),
        ));
    }

    let matched_prelude_declarations = prelude_reuse.declarations.filter(|snapshot| {
        snapshot.matches_appended_prefix(input.syntax, input.dense_index, input.resolved)
    });
    let owned_defaults;
    let mut context = if let Some(snapshot) = matched_prelude_declarations {
        SideTableContext::from_prelude_snapshot(
            input.syntax,
            input.dense_index,
            input.resolved,
            input.typed,
            input.prepared,
            snapshot,
        )
    } else {
        owned_defaults = self::context::trait_defaults(
            input.syntax,
            input.dense_index,
            input.resolved,
            input.typed,
        );
        let mut context = SideTableContext::new(
            input.syntax,
            input.dense_index,
            input.resolved,
            input.typed,
            input.prepared,
        );
        context.defaults = &owned_defaults;
        context
    };
    context.prepared_provider_selections = prepared_provider_selections;
    context.target = target;
    context.publication = publication;
    context.bind_contract_sources(sources);

    if let Some(source_map) = context.sources {
        for item in context.syntax.root_items() {
            if let syntax_trees::item::Item::Machine(machine) = item
                && machine.bodyless
                && !machine.boundary
                && source_map
                    .get(machine.name.source_span().source_id)
                    .is_some_and(|file| file.origin != source_admission::SourceOrigin::Toolchain)
            {
                let name = machine.name.as_str(context.syntax);
                return Err(crate::reject(
                    entry_fallback,
                    crate::SourceOrigin::of(machine.name.source_span()),
                    format!(
                        "`{name}` has no body and is neither a boundary signature nor a compiler-catalog primitive"
                    ),
                ));
            }
        }
    }

    let allow_frozen_tail = matched_prelude_declarations.is_some()
        && prelude_reuse.finished_storage.is_some()
        && prepared_provider_selections.iter().all(|selection| {
            selection.member_overrides.is_empty()
                && selection.subject_type_args.is_empty()
                && selection.provider_type_args.is_empty()
        })
        && !matches!(scope, EntryScope::Initializer(_));
    let (mut signatures, tail_plan_outcome) =
        declarations::lower_declarations_and_signatures_with_prelude_and_tail(
            &mut context,
            input.entry_specialization,
            extra_root_symbols,
            provider_conformance_symbols,
            calling_policy_specs,
            closed_native_specializations,
            matches!(scope, EntryScope::PrimaryFile),
            matched_prelude_declarations,
            allow_frozen_tail,
        )?;
    let (frozen_tail_hit, mut pending_tail_plan) = match tail_plan_outcome {
        declarations::TailPlanOutcome::Hit(frozen) => (Some(frozen), None),
        declarations::TailPlanOutcome::Pending(pending) => (None, Some(pending)),
        declarations::TailPlanOutcome::None => (None, None),
    };
    let wasm_members =
        wasm_providers::lower_members(&mut context, entry_fallback, prepared_provider_selections)?;
    contracts::propagate_conformance_trait_bound_contracts(&context, &mut signatures)?;
    contracts::collect_theorem_parameters(&mut context)?;
    let is_declaration_product = publication == terminal_codec::TerminalPublication::Portable
        && input.entry_specialization.is_none()
        && (!extra_root_symbols.is_empty()
            || !provider_conformance_symbols.is_empty()
            || context.sources.is_some_and(|sources| {
                sources.files().any(|file| {
                    file.origin == source_admission::SourceOrigin::User
                        && file.dependency_scope == source_provenance::DependencyScope::Product
                }) && context
                    .resolved
                    .build_sources
                    .contains(&context.syntax.source_id)
            }));
    if context.machine_plans.is_empty()
        && !matches!(scope, EntryScope::Initializer(_))
        && !is_declaration_product
    {
        return Err(refuse(
            entry_fallback,
            Construct::Machine,
            Unserved::Machine("no machines available to lower from side-tables"),
        ));
    }

    let program_entry = if let Some(entry_spec) = input.entry_specialization {
        Some(context.machine_for_spec(entry_spec).ok_or_else(|| {
            refuse(
                entry_fallback,
                Construct::Machine,
                Unserved::Machine("requested entry specialization was not lowered"),
            )
        })?)
    } else {
        // Conformance members are planned to implement selected requirements.
        // Only an authored free machine may become an implicit program entry.
        context.machine_plans.iter().find_map(|plan| {
            let context::MachineSource::Item(handle) = plan.source else {
                return None;
            };
            input
                .syntax
                .root_item_handles()
                .contains(&handle)
                .then_some(plan.machine_id)
        })
    };
    // Declaration products can contain only conformance methods or generic/type
    // declarations. They need a diagnostic anchor while checking bodies but have
    // no executable entry.
    let entry = match program_entry {
        Some(entry) => entry,
        None if matches!(scope, EntryScope::Initializer(_)) => entry_fallback,
        None if is_declaration_product => entry_fallback,
        None => {
            return Err(refuse(
                entry_fallback,
                Construct::Machine,
                Unserved::Machine("no free machine available as a program entry"),
            ));
        }
    };

    context.build_entry_span = program_entry.and_then(|entry| {
        let plan = context.machine_plan(entry)?;
        Some(context.machine_decl(plan.source)?.name.source_span())
    });
    let mut collected_calls = Vec::new();
    let mut names = terminal_check_tables::CheckingRows::default();
    let mut captured_tail_names: Vec<crate::MachineNames> = Vec::new();
    let mut captured_tail_calls: Vec<SideTableCallSite> = Vec::new();
    let (mut bodies, scratch_stats) = bodies::lower_machine_bodies_with_tail(
        &mut context,
        &mut signatures,
        &mut collected_calls,
        &mut names,
        frozen_tail_hit.as_deref(),
        pending_tail_plan.as_ref().map(|pending| {
            (
                pending.first_machine_id,
                pending.last_machine_id,
                &mut captured_tail_names,
                &mut captured_tail_calls,
            )
        }),
    )?;

    let mut deferred_const_declarations = Vec::new();
    let deferred_consts = std::mem::take(&mut context.deferred_const_initializers);
    for (_, const_item, obs_index) in deferred_consts {
        use crate::body::{Ceiling, CrashCeiling, Signature, Termination};
        let syntax_trees::item::Item::Const(constant) = input.syntax.items.item(const_item) else {
            continue;
        };
        let u64_type = crate::body::ValueType::plain(semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64"),
        ));
        let mut signature = Signature::unread();
        signature.result = Some(u64_type);
        signature.crashes = CrashCeiling::DeclaredNone;
        signature.reaches = Ceiling::Authored(Vec::new());
        signature.invokes = Ceiling::Authored(Vec::new());
        signature.operational.suspension = Some(false);
        signature.operational.blocking = Some(false);
        signature.termination = Termination::Promised;
        let init_id = signatures.push(signature);
        let body = bodies::lower_const_initializer_body(
            &mut context,
            &signatures,
            init_id,
            const_item,
            constant.value(),
            u64_type,
        )?;
        bodies.push(body);
        let name = constant.name.as_str(input.syntax);
        names.push(crate::MachineNames {
            machine: name.to_owned(),
            state: String::from("initializer"),
            declared: Some(constant.name.source_span()),
            ..Default::default()
        });
        if let Some(slot) = context.layout_observations.get_mut(obs_index) {
            *slot = context::ScalarAppEntry::Evaluate(init_id);
        }
        deferred_const_declarations.push((init_id, name, constant.name.source_span()));
    }

    let (entry, initializer_name) = if let EntryScope::Initializer(item) = scope {
        use crate::body::{Ceiling, CrashCeiling, Signature, Termination};
        let syntax_trees::item::Item::Const(constant) = input.syntax.items.item(item) else {
            return Err(refuse(
                entry,
                Construct::Machine,
                Unserved::Machine("expected a constant initializer"),
            ));
        };
        // A nested helper can return only one part of an aggregate. The
        // initializer's caller returns the type of the entire constant.
        let result_type = context
            .type_reference_type(constant.type_reference)
            .or_else(|| context.effective_expression_type(None, constant.value()))
            .ok_or_else(|| {
                refuse(
                    entry,
                    Construct::Machine,
                    Unserved::Type("missing constant type"),
                )
            })?;
        let result = context
            .lower_type_for_reference(entry, constant.type_reference, result_type, &[])?
            .ok_or_else(|| {
                refuse(
                    entry,
                    Construct::Machine,
                    Unserved::Type("constant has no result type"),
                )
            })?;
        let mut signature = Signature::unread();
        signature.result = Some(result);
        signature.crashes = CrashCeiling::DeclaredNone;
        signature.reaches = Ceiling::Authored(Vec::new());
        signature.invokes = Ceiling::Authored(Vec::new());
        signature.operational.suspension = Some(false);
        signature.operational.blocking = Some(false);
        signature.termination = Termination::Promised;
        let caller = signatures.push(signature);
        let body = bodies::lower_const_initializer_body(
            &mut context,
            &signatures,
            caller,
            item,
            constant.value(),
            result,
        )?;
        bodies.push(body);
        let name = constant.name.as_str(input.syntax);
        names.push(crate::MachineNames {
            machine: name.to_owned(),
            declared: Some(constant.name.source_span()),
            ..Default::default()
        });
        (caller, Some(name))
    } else {
        (entry, None)
    };

    if !context.indexed.records.is_empty() || !context.structural_laws.is_empty() {
        let output = mathematics.ok_or_else(|| {
            refuse(
                entry,
                Construct::Machine,
                Unserved::Type(
                    "indexed evidence requires a compilation-wide mathematical signature",
                ),
            )
        })?;
        if !context.indexed.records.is_empty() {
            for (theorem_id, _, theorem_names, _) in &mut context.indexed.theorems {
                if let Some(machine_names) = names.get(*theorem_id) {
                    if theorem_names.formals.is_empty() {
                        theorem_names.formals.clone_from(&machine_names.formals);
                    }
                    if theorem_names.ensures.is_empty() {
                        theorem_names.ensures.clone_from(&machine_names.ensures);
                    }
                }
            }
            *output = context.indexed.signature(entry)?;
        }
        structural_laws::append(&context, sources, output)?;
    }

    // Translation cliff: emit canonical Terminal Psi and drop all frontend side-tables.
    let domains = access::declarations(&mut context, &signatures, entry)?;
    if context.sources.is_some() {
        declarations::qualify_cleanup_owners(&mut context, entry)?;
    }
    access::separate_boundary_grants(&context, &domains, &mut signatures)?;
    let mut unused_domain_checks: Vec<(MachineId, &str, source_text::SourceSpan)> = Vec::new();
    let domain_check_slice: &[syntax_trees::item::ItemHandle] = match matched_prelude_declarations {
        Some(snapshot) => &snapshot.domain_root_items,
        None => input.syntax.root_item_handles(),
    };
    for &item_handle in domain_check_slice {
        let syntax_trees::item::Item::Domain(domain_def) = input.syntax.items.item(item_handle)
        else {
            continue;
        };
        if domain_def.facts.is_empty()
            || domain_def.alias.is_some()
            || !domain_def.index_arguments.is_empty()
        {
            continue;
        }
        let type_params = input
            .syntax
            .items
            .type_parameters(domain_def.type_parameters);
        if type_params.len() != 1
            || !matches!(
                type_params[0].kind,
                syntax_trees::item::TypeParameterKind::Type
            )
        {
            continue;
        }
        let param_name = type_params[0].name.as_str(input.syntax);
        let is_carrier_generic = matches!(
            input.syntax.type_references.type_reference(domain_def.target_type),
            syntax_trees::types::TypeReferenceNode::Named(ident)
                if ident.as_str(input.syntax) == param_name
        );
        if !is_carrier_generic {
            continue;
        }
        let dummy_scalar = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .expect("u8"),
        );
        if let Ok(clauses) = contracts::lower_domain_entry_clauses(
            &context,
            entry,
            &[],
            domain_def,
            dummy_scalar,
            Vec::new(),
        ) && !clauses.is_empty()
        {
            let mut signature = crate::Signature::unread();
            signature.requires = clauses;
            signature.crashes = crate::body::CrashCeiling::DeclaredNone;
            signature.reaches = crate::Ceiling::Authored(Vec::new());
            signature.invokes = crate::Ceiling::Authored(Vec::new());
            signature.operational.suspension = Some(false);
            signature.operational.blocking = Some(false);
            signature.termination = crate::Termination::Promised;
            let check_id = signatures.push(signature);
            bodies.push(crate::body::Body {
                assembly_target_requirement: Default::default(),
                slots: Vec::new(),
                statements: Vec::new(),
                has_selected_call: false,
            });
            let short_name = input
                .resolved
                .item_symbol(input.dense_index, item_handle)
                .and_then(|symbol| input.resolved.domain_name(symbol.raw()))
                .unwrap_or_else(|| domain_def.name.as_str(input.syntax));
            names.push(crate::MachineNames {
                machine: short_name.to_owned(),
                state: String::from("entry"),
                declared: Some(domain_def.name.source_span()),
                ..Default::default()
            });
            unused_domain_checks.push((check_id, short_name, domain_def.name.source_span()));
        }
    }

    let mut root_item_set: arena::FlatFnvMap<(u32, u32), ()> =
        arena::FlatFnvMap::with_capacity(context.syntax.root_item_handles().len());
    for &handle in context.syntax.root_item_handles() {
        root_item_set.insert((handle.arena_index(), handle.generation()), ());
    }
    let mut declarations = Vec::with_capacity(signatures.len());
    for plan in &context.machine_plans {
        let machine = context.machine_decl(plan.source).ok_or_else(|| {
            refuse(
                plan.machine_id,
                Construct::Machine,
                Unserved::Machine("planned machine has no source declaration"),
            )
        })?;
        let name = machine.name.as_str(context.syntax);
        let state = context
            .machine_state(plan.source, plan.state_index)
            .map(|state| state.name.as_str(context.syntax))
            .unwrap_or("entry");
        // A static callable argument selects a distinct concrete entry. Keep
        // the nominal root unique even when several applications are published.
        let mut nominal = context
            .sources
            .map(|_| {
                context.nominal_source(machine.name.source_span().source_id, name, plan.machine_id)
            })
            .transpose()?;
        if let (Some(owner), context::MachineSource::Item(item)) = (&mut nominal, plan.source)
            && let Some(symbol) = context.resolved.item_symbol(context.dense_index, item)
            && let Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::CryptoRound(
                intrinsic,
            )) = context.resolved.intrinsic(symbol.raw())
        {
            use symbol_resolved_trees::side_table::CryptoRound as Intrinsic;
            use terminal_psi::CheckedCryptoRound as Round;
            owner.crypto_round = Some(match intrinsic {
                Intrinsic::AesEncrypt => Round::AesEncrypt,
                Intrinsic::AesEncryptLast => Round::AesEncryptLast,
                Intrinsic::AesDecrypt => Round::AesDecrypt,
                Intrinsic::AesDecryptLast => Round::AesDecryptLast,
                Intrinsic::Sha256Rounds2 => Round::Sha256Rounds2,
                Intrinsic::Sha256Message1 => Round::Sha256Message1,
                Intrinsic::Sha256Message2 => Round::Sha256Message2,
            });
        }
        if let (Some(owner), Some(spec)) = (&mut nominal, plan.spec_id)
            && let [argument] = context.prepared.specialization_type_args(spec)
            && let Some(selected) = context.static_machine_source(*argument)
            && let Some(callee) = context.machine_decl(selected)
        {
            let argument = context.nominal_source(
                callee.name.source_span().source_id,
                callee.name.as_str(context.syntax),
                plan.machine_id,
            )?;
            owner.path =
                std::sync::Arc::from(format!("{}::<{}>", owner.path, argument.identity(None)));
        }
        let scalar = nominal.as_ref().and_then(|source| {
            let context::MachineSource::Item(item) = plan.source else {
                return None;
            };
            if !machine.type_parameters.is_empty()
                || machine.attached_data.is_some()
                || !machine.lifetime_parameters.is_empty()
                || machine.states.len() != 1
                || !machine.service_reaches.is_empty()
                || !machine.invokes.is_empty()
                || !root_item_set.contains_key((item.arena_index(), item.generation()))
            {
                return None;
            }
            let state_node = context.machine_state(plan.source, plan.state_index)?;
            let modes = context
                .syntax
                .items
                .state_parameters(state_node.parameters)
                .iter()
                .map(|&handle| {
                    let formal = context.syntax.items.state_parameter(handle);
                    (formal.is_mutable, formal.is_const, formal.relevance)
                })
                .collect();
            crate::declare::BoundaryDeclarationSource::scalar_body(
                source.package?,
                &source.path,
                source.identity(None),
                source.identity(Some(state)),
                modes,
                signatures.get(plan.machine_id)?,
            )
        });

        declarations.push(PlannedDeclaration {
            // A separately compiled provider has different local MachineIds.
            // Use the qualified declaration and source position for a concrete
            // member. Instantiations still require their specialization identity.
            member_path: match (&nominal, plan.source) {
                (
                    Some(owner),
                    context::MachineSource::ConformanceMember { .. }
                    | context::MachineSource::Item(_),
                ) if machine.type_parameters.is_empty()
                    && context.plan_type_args(plan).is_empty()
                    && context.plan_type_arg_refs(Some(*plan)).is_empty()
                    && context.plan_const_overrides(plan).is_empty() =>
                {
                    Some(std::sync::Arc::from(format!(
                        "side_table::{}#{}",
                        owner.identity(Some(state)),
                        machine.name.source_span().span.start
                    )))
                }
                (Some(owner), context::MachineSource::Item(_))
                    if !machine.type_parameters.is_empty()
                        && machine.type_parameters.len() == context.plan_type_args(plan).len()
                        && context.plan_const_overrides(plan).is_empty() =>
                {
                    access::scalar_application(&context, context.plan_type_args(plan)).map(
                        |arguments| {
                            let path = format!(
                                "side_table::{}#{}",
                                owner.identity(Some(state)),
                                machine.name.source_span().span.start
                            );
                            std::sync::Arc::from(access::applied_path(&path, &arguments))
                        },
                    )
                }
                _ => None,
            },
            scalar,
            origin: Some(crate::SourceOrigin::of(machine.name.source_span())),
            machine: plan.machine_id,
            name,
            state,
            nominal,
        });
    }
    for (init_id, name, span) in deferred_const_declarations {
        declarations.push(PlannedDeclaration {
            member_path: None,
            machine: init_id,
            origin: Some(crate::SourceOrigin::of(span)),
            name,
            state: "initializer",
            scalar: None,
            nominal: None,
        });
    }
    if let Some(name) = initializer_name {
        declarations.push(PlannedDeclaration {
            member_path: None,
            machine: entry,
            origin: None,
            name,
            state: "initializer",
            scalar: None,
            nominal: None,
        });
    }
    let has_unused_domain_checks = !unused_domain_checks.is_empty();
    for (check_id, short_name, span) in unused_domain_checks {
        declarations.push(PlannedDeclaration {
            member_path: None,
            machine: check_id,
            origin: Some(crate::SourceOrigin::of(span)),
            name: short_name,
            state: "entry",
            scalar: None,
            nominal: None,
        });
    }
    let binder_crash_relaxations: arena::IdTable<MachineId, [bool; 2]> = {
        let mut table = arena::IdTable::default();
        for (machine_id, _) in signatures.iter() {
            let relax = context
                .machine_plan(machine_id)
                .map(|plan| {
                    let axes = context
                        .callback_dependencies
                        .for_plan(&context, Some(*plan));
                    [axes.crashes_trap, axes.crashes_abort]
                })
                .unwrap_or([false, false]);
            table.push(relax);
        }
        table
    };
    if !context.qualified_arguments.is_empty()
        || !context.deferred_const_initializers.is_empty()
        || !context.indexed.records.is_empty()
        || !context.structural_laws.is_empty()
        || !context.theorem_parameters.is_empty()
        || has_unused_domain_checks
        || !context.clause_calls.is_empty()
    {
        pending_tail_plan = None;
    }
    let mut captured_tail_identities: Option<(
        terminal_psi::TerminalIdentityTable,
        Vec<std::sync::Arc<str>>,
    )> = None;
    let mut elaboration = crate::elaboration::lower_side_table_program_with_tail(
        (program_entry.is_some() || matches!(scope, EntryScope::Initializer(_))).then_some(entry),
        &mut declarations,
        &context.scalar_applications,
        &bodies,
        &signatures,
        &context.theorem_parameters,
        &context.records,
        &[],
        Some(&binder_crash_relaxations),
        &context.callables,
        &context.boundaries,
        &context.field_openings,
        &context.package_schemas,
        &context.nominal,
        &domains,
        &context.build_selections,
        &collect_record_declaration_identities(&context),
        publication,
        prelude_reuse.finished_storage,
        frozen_tail_hit
            .as_ref()
            .map(|tail| tail.elaboration.as_ref()),
        pending_tail_plan.as_ref().map(|pending| {
            (
                pending.first_machine_id,
                pending.last_machine_id,
                &mut captured_tail_identities,
            )
        }),
    )?;

    elaboration.names = names;
    for (machine_id, calls) in &context.clause_calls {
        if let Some(machine) = elaboration.module.machine(*machine_id) {
            elaboration.clause_applications.push(
                terminal_check_tables::program::ClauseApplications {
                    diagnostic: *machine_id,
                    inputs: machine.parameters.clone(),
                    places: machine.structural_parameters.clone(),
                    result: machine.result.clone(),
                    calls: calls.clone(),
                },
            );
        }
    }
    let activation_steps = activation::publish(&context, &mut elaboration.module)
        .map_err(|reason| refuse(entry, Construct::Machine, Unserved::Machine(reason)))?;
    for method in &context.specialized_boundary_methods {
        let is_core_task_start = context
            .item_for_symbol(method.requirement.owner.raw())
            .is_some_and(|item| match context.syntax.items.item(item) {
                syntax_trees::item::Item::Trait(trait_def)
                    if context.sources.and_then(|sources| {
                        sources.bundled_core_file(trait_def.name.source_span().source_id)
                    }) == Some(language_core::bundled_files::BundledFile::CoreTask)
                        && trait_def.name.as_str(context.syntax) == "TaskRuntime" =>
                {
                    let name = context
                        .syntax
                        .items
                        .state_signature(method.requirement.signature)
                        .name
                        .as_str(context.syntax);
                    matches!(name, "start" | "try_start")
                }
                _ => false,
            });
        if !is_core_task_start {
            continue;
        }
        let Some(&worker_arg) = method.type_args.get(2) else {
            continue;
        };
        let Some(worker_id) = context.callback_machine(worker_arg, &method.type_args) else {
            continue;
        };
        let Some((identity, contract_commitment)) = elaboration
            .module
            .machine(worker_id)
            .and_then(|machine| machine.declaration.as_ref())
            .map(|decl| (decl.semantic_declaration, decl.contract))
        else {
            continue;
        };
        if let Some(declaration) = elaboration
            .module
            .interfaces
            .boundary_machines
            .iter_mut()
            .find(|boundary| boundary.id == method.boundary_id)
            .and_then(|boundary| boundary.declaration.as_mut())
            && declaration.method_arguments.is_empty()
        {
            declaration
                .method_arguments
                .push(terminal_psi::ClosedReachArgument::Machine {
                    identity,
                    contract_commitment,
                });
        }
    }
    contracts::finalize_delegated_boundaries(&context, &mut elaboration.module);
    if !context.disambiguated_boundaries.is_empty() {
        use application_identity::conformance_identity::{
            MachineOperandSelectionIdentity, requirement_application_commitment,
        };
        use terminal_psi::{CheckedBoundaryExecution, CheckedMachineSpecialization};
        let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
        for (boundary_id, base_callable) in &context.disambiguated_boundaries {
            let Some(boundary) = elaboration
                .module
                .interfaces
                .boundary_machines
                .iter_mut()
                .find(|row| row.id == *boundary_id)
            else {
                continue;
            };
            let Some(declaration) = boundary.declaration.as_mut() else {
                continue;
            };
            if declaration.source.specialization.is_some()
                || !matches!(
                    declaration.execution,
                    CheckedBoundaryExecution::CoreResident(_)
                        | CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                        | CheckedBoundaryExecution::CoreEach(_)
                        | CheckedBoundaryExecution::AccessView
                )
            {
                continue;
            }
            let template_callable = identities.intern(base_callable);
            let commitment = requirement_application_commitment(
                base_callable,
                &[MachineOperandSelectionIdentity::Const(
                    boundary_id.get().to_string(),
                )],
            )
            .unwrap_or([1; 32]);
            declaration.source.specialization = Some(CheckedMachineSpecialization {
                capture: None,
                template: declaration.source.machine.clone(),
                template_entry: declaration.source.state.clone(),
                template_callable,
                template_semantic_declaration: declaration.source.semantic_declaration,
                commitment,
            });
        }
        elaboration.module.identities = identities.build();
    }
    context.populate_elaboration_boundary_diagnostics(&mut elaboration);
    if !context.layout_observations.is_empty() {
        let u64_scalar = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64"),
        );
        for (index, entry_row) in context.layout_observations.iter().enumerate() {
            let expected_id = u64::try_from(index + 1)
                .ok()
                .and_then(semantic_vocabulary::ScalarApplicationId::new)
                .ok_or_else(|| {
                    refuse(
                        entry,
                        Construct::Machine,
                        Unserved::Declaration("scalar application identity overflow"),
                    )
                })?;
            let app = match *entry_row {
                context::ScalarAppEntry::LayoutObservation(subject, measurement) => {
                    terminal_psi::ScalarApplication::LayoutObservation {
                        subject,
                        measurement,
                        semantics_version: terminal_psi::LayoutMeasurement::SEMANTICS_VERSION,
                        scalar_type: u64_scalar,
                    }
                }
                context::ScalarAppEntry::Evaluate(machine_id)
                | context::ScalarAppEntry::UnboundExtent(machine_id) => {
                    terminal_psi::ScalarApplication::Evaluate {
                        entry: terminal_psi::TargetMachineCallable::Machine(machine_id),
                        scalar_type: u64_scalar,
                    }
                }
            };
            let inserted = elaboration.module.scalars.scalar_applications.insert(app);
            if inserted != Ok(expected_id) {
                return Err(refuse(
                    entry,
                    Construct::Machine,
                    Unserved::Declaration("layout observation application identity mismatch"),
                ));
            }
        }
    }
    if !context.opaque_representations.is_empty() {
        let mut pairs = std::mem::take(&mut context.opaque_representations);
        pairs.sort_by_key(|(opaque, ..)| *opaque);
        pairs.dedup_by_key(|(opaque, ..)| *opaque);
        let mut next_field_id = elaboration
            .module
            .types
            .structural_types
            .iter()
            .flat_map(|row| row.shape.fields())
            .map(|field| field.id.get())
            .max()
            .unwrap_or(0);
        let mut next_case_id = elaboration
            .module
            .types
            .structural_types
            .iter()
            .filter_map(|row| row.shape.sum_cases())
            .flatten()
            .map(|case| case.id.get())
            .max()
            .unwrap_or(0);
        let mut fresh_field_id = || {
            next_field_id += 1;
            semantic_vocabulary::StructuralFieldId::new(next_field_id)
                .expect("nonzero structural field id")
        };
        let mut fresh_case_id = || {
            next_case_id += 1;
            semantic_vocabulary::StructuralCaseId::new(next_case_id)
                .expect("nonzero structural case id")
        };
        for (opaque, carrier, application) in pairs {
            let (carrier_storage_identity, mut cloned_shape, carrier_restriction) = elaboration
                .module
                .structural_type(carrier)
                .map(|row| {
                    (
                        row.identity,
                        row.shape.clone(),
                        row.scalar_restriction.clone(),
                    )
                })
                .ok_or_else(|| {
                    refuse(
                        entry,
                        Construct::Machine,
                        Unserved::Declaration("opaque representation lost its carrier storage"),
                    )
                })?;
            let mut remapped_record_fields: Vec<semantic_vocabulary::StructuralFieldId> =
                Vec::new();
            match &mut cloned_shape {
                terminal_psi::StructuralTypeShape::Record { fields, .. } => {
                    for field in fields.iter_mut() {
                        field.id = fresh_field_id();
                        remapped_record_fields.push(field.id);
                    }
                }
                terminal_psi::StructuralTypeShape::Sum { cases } => {
                    for case in cases.iter_mut() {
                        case.id = fresh_case_id();
                        for field in case.fields.iter_mut() {
                            field.id = fresh_field_id();
                        }
                    }
                }
                terminal_psi::StructuralTypeShape::Mixed { fields, cases } => {
                    for field in fields.iter_mut() {
                        field.id = fresh_field_id();
                        remapped_record_fields.push(field.id);
                    }
                    for case in cases.iter_mut() {
                        case.id = fresh_case_id();
                        for field in case.fields.iter_mut() {
                            field.id = fresh_field_id();
                        }
                    }
                }
                _ => {}
            }
            let opaque_index = elaboration
                .module
                .types
                .structural_types
                .binary_search_by_key(&opaque, |row| row.id)
                .map_err(|_| {
                    refuse(
                        entry,
                        Construct::Machine,
                        Unserved::Declaration("opaque representation lost its opaque storage"),
                    )
                })?;
            let opaque_storage_identity =
                elaboration.module.types.structural_types[opaque_index].identity;
            elaboration.module.types.structural_types[opaque_index].shape = cloned_shape;
            elaboration.module.types.structural_types[opaque_index].scalar_restriction =
                carrier_restriction;
            let carrier_native_layout = {
                let layouts = &elaboration.module.layouts.native_layouts;
                if let Some(carrier_layout) = layouts.records().find(|row| row.record == carrier) {
                    let fields: Vec<terminal_psi::NativeLayoutFieldIdentity> = layouts
                        .fields(carrier_layout)
                        .map_err(|_| {
                            refuse(
                                entry,
                                Construct::Machine,
                                Unserved::Declaration(
                                    "opaque carrier lost its native layout fields",
                                ),
                            )
                        })?
                        .iter()
                        .zip(remapped_record_fields.iter().copied())
                        .map(|(source_field, remapped_id)| {
                            terminal_psi::NativeLayoutFieldIdentity {
                                field: remapped_id,
                                declaration_identity: source_field.declaration_identity,
                            }
                        })
                        .collect();
                    let realizations: Vec<terminal_psi::NativeLayoutRealization> = layouts
                        .realizations(carrier_layout)
                        .map_err(|_| {
                            refuse(
                                entry,
                                Construct::Machine,
                                Unserved::Declaration(
                                    "opaque carrier lost its native layout realizations",
                                ),
                            )
                        })?
                        .to_vec();
                    Some((
                        carrier_layout.data_identity,
                        carrier_layout.policy_identity,
                        carrier_layout.semantic_identity,
                        fields,
                        realizations,
                    ))
                } else {
                    None
                }
            };
            if let Some((data_identity, policy_identity, semantic_identity, fields, realizations)) =
                carrier_native_layout
            {
                elaboration.module.layouts.native_layouts.insert(
                    opaque,
                    data_identity,
                    policy_identity,
                    semantic_identity,
                    fields,
                    realizations,
                );
            }
            elaboration.module.types.opaque_representations.push(
                terminal_psi::TerminalOpaqueRepresentation {
                    opaque,
                    carrier,
                    opaque_storage_identity,
                    carrier_storage_identity,
                    application,
                },
            );
        }
    }
    // Opaque records acquire their carrier fields after ordinary records
    // have been laid out. Their original type IDs can precede later records.
    // Repack only out-of-order catalogs, retaining every field and target row.
    let layouts = &mut elaboration.module.layouts.native_layouts;
    if !layouts.records().is_sorted_by_key(|layout| layout.record) {
        let mut records: Vec<_> = layouts.records().collect();
        records.sort_unstable_by_key(|layout| layout.record);
        let mut ordered = terminal_psi::NativeLayoutCatalog::default();
        let invalid = |_| {
            refuse(
                entry,
                Construct::Machine,
                Unserved::Declaration("opaque representation has stale native layout storage"),
            )
        };
        for layout in records {
            ordered.insert(
                layout.record,
                layout.data_identity,
                layout.policy_identity,
                layout.semantic_identity,
                layouts.fields(layout).map_err(invalid)?.iter().cloned(),
                layouts
                    .realizations(layout)
                    .map_err(invalid)?
                    .iter()
                    .cloned(),
            );
        }
        *layouts = ordered;
    }
    for &(record, _) in &context.finite_contracts {
        let declarations = &mut elaboration.module.types.structural_types;
        let missing = || {
            refuse(
                entry,
                Construct::Machine,
                Unserved::Declaration("missing finite callable family record"),
            )
        };
        let index = declarations
            .binary_search_by_key(&record, |declaration| declaration.id)
            .map_err(|_| missing())?;
        let terminal_psi::StructuralTypeShape::Record { storage, .. } =
            &mut declarations[index].shape
        else {
            return Err(missing());
        };
        if *storage != terminal_psi::StructuralRecordStorage::Packed {
            return Err(missing());
        }
        *storage = terminal_psi::StructuralRecordStorage::FiniteFamily;
    }
    for layout_row in &context.layout_storage_records {
        let mut matching_entries: Vec<_> = context
            .prepared
            .fixed_layouts
            .iter()
            .filter(|entry| {
                entry.value_symbol_id == layout_row.value_symbol_id
                    && entry.policy_symbol_id == layout_row.policy_symbol_id
                    && entry.policy_const_args == layout_row.policy_const_args
            })
            .collect();
        // On an executable product, uncalled primary-file helpers lowered only for
        // source checking may carry undemanded layouts; do not attach an unclosed
        // `TargetLayoutApplication` that target realization would reject. On a
        // declaration product (entryless library), emit a pending application with
        // empty `target_inputs` and `realizations`.
        if matching_entries.is_empty() && !is_declaration_product {
            continue;
        }
        // Terminal Psi wire validation and `admit_target_layouts` binary search
        // require `target_inputs` and `realizations` in strictly increasing
        // target-profile order.
        matching_entries.sort_by(|left, right| left.target_name.cmp(&right.target_name));
        matching_entries.dedup_by(|left, right| left.target_name == right.target_name);
        let app_id = terminal_psi::LayoutApplicationId(
            (elaboration.module.layouts.target_layout_applications.len() + 1) as u32,
        );
        let (policy_name, plan_name) = if let Some(first) = matching_entries.first() {
            (first.policy_identity.clone(), first.plan_identity.clone())
        } else {
            let alias = context
                .item_for_symbol(layout_row.policy_symbol_id)
                .and_then(|item| {
                    let syntax_trees::item::Item::Conformance(conformance) =
                        context.syntax.items.item(item)
                    else {
                        return None;
                    };
                    conformance
                        .alias
                        .as_ref()
                        .map(|id| id.as_str(context.syntax).to_owned())
                })
                .unwrap_or_else(|| format!("policy@{}", layout_row.policy_symbol_id));
            let plan = format!("{alias}::plan");
            (alias, plan)
        };
        let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
        let policy_identity = identities.intern(policy_name.as_str());
        let plan_identity = identities.intern(plan_name.as_str());
        elaboration.module.identities = identities.build();
        let mut target_inputs = Vec::with_capacity(matching_entries.len());
        let mut realizations = Vec::with_capacity(matching_entries.len());
        for entry in &matching_entries {
            target_inputs.push(terminal_psi::TargetLayoutInput {
                target: entry.target_name.clone(),
                pointer_size: entry.pointer_size,
                pointer_alignment: entry.pointer_alignment,
                case_tag_size: entry.case_tag_size,
                case_tag_alignment: entry.case_tag_alignment,
                little_endian: entry.little_endian,
            });
            let mut schema_fields = Vec::with_capacity(entry.schema_fields.len());
            for sf in &entry.schema_fields {
                let Some(&(record_field, schema_field)) =
                    layout_row.field_pairs.get(sf.declaration_position as usize)
                else {
                    continue;
                };
                let kind = match sf.kind {
                    typed_trees::PlanLaidSchemaFieldKind::Scalar => {
                        terminal_psi::TargetLayoutSchemaFieldKind::Scalar
                    }
                    typed_trees::PlanLaidSchemaFieldKind::Nested => {
                        terminal_psi::TargetLayoutSchemaFieldKind::Nested
                    }
                    typed_trees::PlanLaidSchemaFieldKind::Repeated => {
                        terminal_psi::TargetLayoutSchemaFieldKind::Repeated
                    }
                };
                let layout_source = match sf.layout_source {
                    typed_trees::PlanLaidFieldLayoutSource::Default => {
                        terminal_psi::TargetLayoutFieldLayoutSource::Default
                    }
                    typed_trees::PlanLaidFieldLayoutSource::Scalar => {
                        terminal_psi::TargetLayoutFieldLayoutSource::Scalar
                    }
                    typed_trees::PlanLaidFieldLayoutSource::Explicit => {
                        terminal_psi::TargetLayoutFieldLayoutSource::Explicit
                    }
                };
                schema_fields.push(terminal_psi::TargetLayoutSchemaField {
                    record_field,
                    schema_field,
                    key: sf.key,
                    identity: sf.identity,
                    byte_size: sf.byte_size,
                    byte_alignment: sf.byte_alignment,
                    kind,
                    layout_source,
                });
            }
            let mut fields: Vec<_> = entry
                .field_storages
                .iter()
                .filter_map(|fp| {
                    let &(record_field, _) = layout_row
                        .field_pairs
                        .get(fp.declaration_position as usize)?;
                    Some(terminal_psi::TargetLayoutFieldStorage {
                        field: record_field,
                        storage: fp.storage.clone(),
                    })
                })
                .collect();
            let tagged = entry.tagged.as_ref().map(|prepared_tagged| {
                let mut sum_cases = Vec::with_capacity(prepared_tagged.cases.len());
                for prepared_case in &prepared_tagged.cases {
                    let Some(case_pair) = layout_row.case_pairs.get(prepared_case.ordinal as usize)
                    else {
                        continue;
                    };
                    let mut case_schema_fields = Vec::with_capacity(prepared_case.fields.len());
                    for sf in &prepared_case.fields {
                        let Some(&(record_field, schema_field)) = case_pair
                            .payload_field_pairs
                            .get(sf.declaration_position as usize)
                        else {
                            continue;
                        };
                        let kind = match sf.kind {
                            typed_trees::PlanLaidSchemaFieldKind::Scalar => {
                                terminal_psi::TargetLayoutSchemaFieldKind::Scalar
                            }
                            typed_trees::PlanLaidSchemaFieldKind::Nested => {
                                terminal_psi::TargetLayoutSchemaFieldKind::Nested
                            }
                            typed_trees::PlanLaidSchemaFieldKind::Repeated => {
                                terminal_psi::TargetLayoutSchemaFieldKind::Repeated
                            }
                        };
                        let layout_source = match sf.layout_source {
                            typed_trees::PlanLaidFieldLayoutSource::Default => {
                                terminal_psi::TargetLayoutFieldLayoutSource::Default
                            }
                            typed_trees::PlanLaidFieldLayoutSource::Scalar => {
                                terminal_psi::TargetLayoutFieldLayoutSource::Scalar
                            }
                            typed_trees::PlanLaidFieldLayoutSource::Explicit => {
                                terminal_psi::TargetLayoutFieldLayoutSource::Explicit
                            }
                        };
                        case_schema_fields.push(terminal_psi::TargetLayoutSchemaField {
                            record_field,
                            schema_field,
                            key: sf.key,
                            identity: sf.identity,
                            byte_size: sf.byte_size,
                            byte_alignment: sf.byte_alignment,
                            kind,
                            layout_source,
                        });
                    }
                    for fp in &prepared_case.field_storages {
                        if let Some(&(record_field, _)) = case_pair
                            .payload_field_pairs
                            .get(fp.declaration_position as usize)
                        {
                            fields.push(terminal_psi::TargetLayoutFieldStorage {
                                field: record_field,
                                storage: fp.storage.clone(),
                            });
                        }
                    }
                    sum_cases.push(terminal_psi::TargetSumCase {
                        record_case: case_pair.record_case,
                        schema_case: case_pair.schema_case,
                        key: prepared_case.key,
                        identity: prepared_case.identity,
                        ordinal: prepared_case.ordinal,
                        tag: prepared_case.tag,
                        fields: case_schema_fields,
                        retired_payload_identities: prepared_case
                            .retired_payload_identities
                            .clone(),
                    });
                }
                terminal_psi::TargetTaggedLayout {
                    tag_byte_offset: prepared_tagged.tag_byte_offset,
                    tag_byte_size: prepared_tagged.tag_byte_size,
                    cases: sum_cases,
                }
            });
            fields.sort_unstable_by_key(|field_entry| field_entry.field);
            let mut overlay_members: Vec<_> = entry
                .overlay_members
                .iter()
                .filter_map(|&(field_position, group)| {
                    let &(record_field, _) = layout_row.field_pairs.get(field_position as usize)?;
                    Some(terminal_psi::TargetOverlayMember {
                        field: record_field,
                        group,
                    })
                })
                .collect();
            overlay_members.sort_unstable_by_key(|member| member.field);
            realizations.push(terminal_psi::TargetLayoutRealization {
                schema_argument: terminal_psi::TargetLayoutSchemaArgument {
                    // ABI 4 = plain record, ABI 5 = tagged sum, ABI 6 = overlay record.
                    abi_version: if tagged.is_some() {
                        5
                    } else if !overlay_members.is_empty() {
                        6
                    } else {
                        4
                    },
                    fields: schema_fields,
                    retired_field_identities: entry.retired_field_identities.clone(),
                },
                target: entry.target_name.clone(),
                pointer_size: entry.pointer_size,
                pointer_alignment: entry.pointer_alignment,
                case_tag_size: entry.case_tag_size,
                case_tag_alignment: entry.case_tag_alignment,
                little_endian: entry.little_endian,
                storage: semantic_vocabulary::AuthoredRecordStorage {
                    byte_size: entry.byte_size,
                    byte_alignment: entry.byte_alignment,
                },
                fields,
                tagged,
                overlay_members,
            });
        }
        let all_tagged = !realizations.is_empty()
            && realizations
                .iter()
                .all(|realization| realization.tagged.is_some());
        let declarations = &mut elaboration.module.types.structural_types;
        let attached = if let Ok(index) =
            declarations.binary_search_by_key(&layout_row.record_id, |declaration| declaration.id)
        {
            match &mut declarations[index].shape {
                terminal_psi::StructuralTypeShape::Record { storage, .. }
                    if *storage == terminal_psi::StructuralRecordStorage::Packed =>
                {
                    *storage = terminal_psi::StructuralRecordStorage::TargetLayout(app_id);
                    Some(declarations[index].identity)
                }
                terminal_psi::StructuralTypeShape::Sum { cases } if all_tagged => {
                    let cases = std::mem::take(cases);
                    declarations[index].shape = terminal_psi::StructuralTypeShape::TargetSum {
                        storage: terminal_psi::StructuralSumStorage::Target(app_id),
                        fields: Vec::new(),
                        cases,
                    };
                    Some(declarations[index].identity)
                }
                terminal_psi::StructuralTypeShape::Mixed { fields, cases } if all_tagged => {
                    let fields = std::mem::take(fields);
                    let cases = std::mem::take(cases);
                    declarations[index].shape = terminal_psi::StructuralTypeShape::TargetSum {
                        storage: terminal_psi::StructuralSumStorage::Target(app_id),
                        fields,
                        cases,
                    };
                    Some(declarations[index].identity)
                }
                _ => None,
            }
        } else {
            None
        };
        if let Some(data_identity) = attached {
            if all_tagged
                && let Ok(schema_index) = declarations
                    .binary_search_by_key(&layout_row.schema_record_id, |declaration| {
                        declaration.id
                    })
                && let Ok(record_index) = declarations
                    .binary_search_by_key(&layout_row.record_id, |declaration| declaration.id)
            {
                let schema_case_identities: Vec<(
                    terminal_psi::TerminalIdentityIndex,
                    Vec<terminal_psi::TerminalIdentityIndex>,
                )> = declarations[schema_index]
                    .shape
                    .sum_members()
                    .map(|(_, cases)| {
                        cases
                            .iter()
                            .map(|case| {
                                (
                                    case.declaration_identity,
                                    case.fields
                                        .iter()
                                        .map(|field| field.declaration_identity)
                                        .collect(),
                                )
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                if let terminal_psi::StructuralTypeShape::TargetSum { cases, .. } =
                    &mut declarations[record_index].shape
                {
                    for (case, (case_ident, field_idents)) in
                        cases.iter_mut().zip(&schema_case_identities)
                    {
                        case.declaration_identity = *case_ident;
                        for (field, field_ident) in case.fields.iter_mut().zip(field_idents) {
                            field.declaration_identity = *field_ident;
                        }
                    }
                }
            }
            let native_realizations: Vec<_> = target_inputs
                .iter()
                .zip(&realizations)
                .map(
                    |(target_input, realization)| terminal_psi::NativeLayoutRealization {
                        target: Some(target_input.clone()),
                        report: layout_plans::NativeLayoutPlanReport {
                            layout: layout_plans::LayoutPlanReport {
                                schema_report_fingerprint: 0,
                                entries: Vec::new(),
                                offsets: None,
                                size: Some(realization.storage.byte_size),
                                align: realization.storage.byte_alignment,
                            },
                            private_callback_demands: Vec::new(),
                        },
                    },
                )
                .collect();
            elaboration.module.layouts.native_layouts.set_target_layout(
                layout_row.record_id,
                data_identity,
                policy_identity,
                data_identity,
                native_realizations,
            );
            elaboration.module.layouts.target_layout_applications.push(
                terminal_psi::TargetLayoutApplication {
                    id: app_id,
                    record: layout_row.record_id,
                    schema: layout_row.schema_record_id,
                    policy_identity,
                    plan_identity,
                    target_inputs,
                    realizations,
                },
            );
        }
    }
    for (record, _) in context.records.iter() {
        if let Some(owner) = context
            .record_metadata_for(record)
            .and_then(|metadata| metadata.owner)
            && let Some(handle) = context.item_for_symbol(owner.raw())
            && let syntax_trees::item::Item::Data(definition) = context.syntax.items.item(handle)
        {
            elaboration
                .record_spans
                .push((record, definition.name.source_span()));
            if publication == terminal_codec::TerminalPublication::Invocation
                && context.record_for_symbol(owner.raw()) == Some(record)
            {
                elaboration
                    .build_record_names
                    .push((record, definition.name.as_str(context.syntax).to_owned()));
            }
        }
    }
    elaboration.data_type_requires_origins =
        std::mem::take(&mut context.data_type_requires_origins);
    if publication == terminal_codec::TerminalPublication::Invocation {
        elaboration.build_protocol_boundaries = std::mem::take(&mut context.build_protocols);
        elaboration.build_request_boundaries = context
            .build_requests
            .iter()
            .map(|&(boundary, _, operation)| (boundary, operation))
            .collect();
    }
    if !context.indexed.theorems.is_empty() {
        // Associate a kernel law only with the very contract from which it
        // was built. A routed contract can have different premises or goals.
        for machine in &elaboration.module.machines {
            let id = machine.id;
            context
                .machine_plans
                .get(id.get() as usize - 1)
                .filter(|plan| plan.machine_id == id)
                .ok_or_else(|| {
                    refuse(
                        id,
                        Construct::Machine,
                        Unserved::Machine("missing source plan for indexed law"),
                    )
                })?;
            elaboration.machines.push(indexed::machine_symbol(id));
            if let Some((_, _, _, theorem)) =
                context.indexed.theorems.iter().find(|row| row.0 == id)
            {
                let tables = elaboration.tables.machines.get_mut(id).ok_or_else(|| {
                    refuse(
                        id,
                        Construct::Machine,
                        Unserved::Machine("missing induction tables"),
                    )
                })?;
                tables.has_body_law_contract = machine.contract.requires.is_empty()
                    && machine.contract.source_checked_requires.is_empty()
                    && machine.contract.membership_requires.is_empty()
                    && machine
                        .contract
                        .ensures
                        .iter()
                        .map(|clause| &clause.proposition)
                        .eq(&theorem.ensures);
            }
        }
    }
    // Populate per-machine checked declarations and operational envelopes so Stage 06
    // (`effects/ceilings.rs` and `psi/semantics/invocations/callable_envelopes.rs`)
    // verifies every lowered machine's operational contract.
    // Derive termination for private machines whose CFG is acyclic and whose
    // direct callees all terminate (least fixed point, matching legacy `envelopes.rs`).
    let mut planned_conformance_items: arena::FlatFnvMap<(u32, u32), ()> = arena::FlatFnvMap::new();
    for candidate in &context.machine_plans {
        if let Some(conf_item) = candidate.source.conformance() {
            planned_conformance_items.insert((conf_item.arena_index(), conf_item.generation()), ());
        }
    }
    let mut derived_terminates = arena::IdSet::new();
    for machine in &elaboration.module.machines {
        if machine.contract.termination == semantic_vocabulary::Termination::Terminates {
            derived_terminates.insert(machine.id);
        }
    }
    // Private machines that explicitly opted out of termination (`terminates?` ->
    // `terminates_guarantee == false`, such as `omits_term` or `silent_acyclic`) must NOT
    // be silently promoted to `Terminates`. Only private machines with no authored
    // `terminates?` opt-out (e.g. `terminates_guarantee == true` or nested states)
    // already start in `derived_terminates`; private machines with `terminates?` stay silent.
    let private_eligible: Vec<MachineId> = elaboration
        .module
        .machines
        .iter()
        .filter(|machine| {
            !derived_terminates.contains(machine.id)
                && context
                    .machine_plan(machine.id)
                    .and_then(|plan| context.machine_decl(plan.source))
                    .is_some_and(|decl| {
                        !decl.is_public
                            && !decl.bodyless
                            && !decl.boundary
                            && decl.terminates_guarantee
                    })
                && machine_cfg_is_acyclic(machine)
                && machine_has_only_direct_calls(machine)
        })
        .map(|machine| machine.id)
        .collect();
    loop {
        let mut changed = false;
        for &candidate_id in &private_eligible {
            if derived_terminates.contains(candidate_id) {
                continue;
            }
            let Some(machine) = elaboration.module.machine(candidate_id) else {
                continue;
            };
            let all_callees_terminate = machine_direct_callees(machine).all(|callee_id| {
                callee_id != candidate_id && derived_terminates.contains(callee_id)
            });
            if all_callees_terminate {
                derived_terminates.insert(candidate_id);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let mut machine_envelopes = arena::IdTable::<MachineId, _>::default();
    let mut derived_invokes_machines = arena::IdSet::new();
    let mut inferred_callable_parameters = arena::IdSet::new();
    for (machine_id, signature) in signatures.iter() {
        let machine_slot = elaboration.module.machine_position(machine_id);
        let machine_row = machine_slot.map(|slot| &elaboration.module.machines[slot]);
        let suspends = machine_row.map_or_else(
            || signature.operational.suspension.unwrap_or(false),
            |machine| machine.published_may_suspend,
        );
        let blocks = machine_row.map_or_else(
            || signature.operational.blocking.unwrap_or(false),
            |machine| machine.published_may_block,
        );
        let termination = if derived_terminates.contains(machine_id) {
            let contract = &machine_row
                .ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Machine("missing termination contract"),
                    )
                })?
                .contract;
            terminal_psi::TerminalCallableTermination::Terminates {
                premises: terminal_semantics::callable_envelopes::contract_progress_premises(
                    &contract.parameter_order,
                    &contract.structural_parameters,
                    &contract.termination_premises,
                )
                .map_err(|detail| {
                    refuse(machine_id, Construct::Machine, Unserved::Contract(detail))
                })?,
            }
        } else {
            terminal_psi::TerminalCallableTermination::NotGuaranteed
        };
        let mut invocations = Vec::new();
        if let Some(plan) = context.machine_plan(machine_id)
            && let Some(machine_decl) = context.machine_decl(plan.source)
        {
            if !machine_decl.service_reach_keyword_source_spans.is_empty() {
                let open_conformance = context
                    .syntax
                    .items
                    .type_parameters(machine_decl.type_parameters)
                    .iter()
                    .enumerate()
                    .any(|(ordinal, param)| {
                        let syntax_trees::item::TypeParameterKind::Const { type_reference } =
                            param.kind
                        else {
                            return false;
                        };
                        if !type_reference.is_valid() {
                            return false;
                        }
                        let Some(owner) = context
                            .resolved
                            .type_symbol(context.dense_index, type_reference)
                        else {
                            return false;
                        };
                        let Some(trait_handle) = context.item_for_symbol(owner.raw()) else {
                            return false;
                        };
                        let syntax_trees::item::Item::Trait(trait_def) =
                            context.syntax.items.item(trait_handle)
                        else {
                            return false;
                        };
                        if trait_def.machines.is_empty()
                            && trait_def.parents.is_empty()
                            && trait_def.refines.is_none()
                        {
                            return false;
                        }
                        // A finite ceiling may only consume closed evidence.
                        // Require a unique, monomorphic named implementation of
                        // this very trait and a planned concrete method. Its
                        // ordinary calls retain the declared ceiling at Stage 06.
                        let Some(&argument) = context.plan_type_args(plan).get(ordinal) else {
                            return true;
                        };
                        if context.static_machine_source(argument).is_some() {
                            return false;
                        }
                        let Some(item) = context.service_implementation(argument, type_reference)
                        else {
                            return true;
                        };
                        let syntax_trees::item::Item::Conformance(record) =
                            context.syntax.root_item(item)
                        else {
                            return true;
                        };
                        let conf_symbol = context
                            .resolved
                            .item_symbol(context.dense_index, item)
                            .map(symbol_resolved_trees::side_table::SymbolId::raw);
                        let has_planned_member = planned_conformance_items
                            .contains_key((item.arena_index(), item.generation()))
                            || conf_symbol.is_some_and(|conf_sym| {
                                context
                                    .syntax
                                    .items
                                    .conformance_members(record.members)
                                    .iter()
                                    .enumerate()
                                    .any(|(ord, member)| {
                                        matches!(
                                            member,
                                            syntax_trees::item::ConformanceMember::Selection { .. }
                                        ) && context
                                            .resolved
                                            .conformance_member_symbol(conf_sym, ord)
                                            .and_then(|ms| context.resolved.selected_machine(ms))
                                            .is_some()
                                    })
                            });
                        !record.type_parameters.is_empty()
                            || !context.conformance_satisfies_trait(item, owner)
                            || !has_planned_member
                    });
                if open_conformance {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Contract(
                            "open conformance evidence service reach under finite generic ceiling",
                        ),
                    ));
                }
            }
            // A checked body forwards synchronous entry demands even across a public API.
            // A bodyless requirement with no clause promises no re-entry.
            let infer_entries = machine_decl.invokes.is_empty() && !machine_decl.bodyless;
            let infer_parameters = infer_entries
                && !machine_decl.boundary
                && matches!(plan.source, self::context::MachineSource::Item(_));
            if infer_entries {
                derived_invokes_machines.insert(machine_id);
            }
            if infer_parameters {
                inferred_callable_parameters.insert(machine_id);
            }
            if !machine_decl.invokes.is_empty() {
                let entries = context
                    .machine_state(plan.source, plan.state_index)
                    .map(|state| state.parameters)
                    .and_then(|parameters| {
                        context.authored_invocations(machine_decl.invokes, parameters)
                    })
                    .ok_or_else(|| {
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Contract(
                                "synchronous service invocation entry in invokes clause",
                            ),
                        )
                    })?;
                invocations.extend(
                    context.parameter_invocations(&signature.parameters, entries.parameters),
                );
                invocations.extend(
                    entries
                        .services
                        .into_iter()
                        .map(terminal_psi::TerminalCallableInvocation::Service),
                );
            } else if infer_parameters
                && signature
                    .parameters
                    .iter()
                    .any(|ty| matches!(ty, crate::ValueType::Record(..)))
                && let Some(body) = bodies.get(machine_id)
                && body.has_selected_call
            {
                crate::read::services::projected_invocations(
                    machine_id,
                    signature,
                    body,
                    &context.records,
                    &context.callables,
                    &mut invocations,
                )?;
            }
        }
        let mut service_reach = machine_slot
            .map(|slot| &mut elaboration.module.machines[slot])
            .map(|machine| {
                for invocation in &invocations {
                    if let terminal_psi::TerminalCallableInvocation::Service(service_id) =
                        invocation
                    {
                        // Synchronous re-entry grants no authority to use the service.
                        machine.published_synchronous_entries.push(*service_id);
                    }
                }
                if let Some(ref declared) = machine.declared_service_reach {
                    machine.published_service_ceiling = declared.clone();
                } else {
                    let mut inferred_services = Vec::new();
                    for block in &machine.blocks {
                        for operation in &block.operations {
                            match operation.kind {
                                terminal_psi::OperationKind::PortWrite { service, .. }
                                | terminal_psi::OperationKind::GlobalDescriptorTable {
                                    service,
                                    ..
                                } => inferred_services.push(service),
                                terminal_psi::OperationKind::RegisterAccess {
                                    service: Some(service),
                                    ..
                                } => inferred_services.push(service),
                                _ => {}
                            }
                        }
                        if let terminal_psi::Terminator::PrivilegeExit {
                            machine_control,
                            interrupt_control,
                            ..
                        } = &block.terminator
                        {
                            inferred_services.push(*machine_control);
                            inferred_services.push(*interrupt_control);
                        }
                    }
                    machine.published_service_ceiling.extend(inferred_services);
                }
                machine.published_synchronous_entries.sort_unstable();
                machine.published_synchronous_entries.dedup();
                machine.published_service_ceiling.sort_unstable();
                machine.published_service_ceiling.dedup();
                if let Some(declared_reach) = machine.declared_service_reach.as_mut() {
                    declared_reach.sort_unstable();
                    declared_reach.dedup();
                }
                machine.published_service_ceiling.clone()
            })
            .unwrap_or_default();
        service_reach.sort_unstable();
        service_reach.dedup();
        invocations.sort_unstable();
        invocations.dedup();
        let stored = machine_envelopes.push(Some(terminal_psi::TerminalMachineEnvelope {
            machine: machine_id,
            envelope: terminal_psi::TerminalCallableEnvelope {
                service_reach,
                invocations,
                suspends,
                blocks,
                termination,
            },
        }));
        if stored != machine_id {
            return Err(refuse(
                machine_id,
                Construct::Machine,
                Unserved::Machine("machine envelope order"),
            ));
        }
    }
    // Checked bodies infer transitive service reach even when exported.
    // Keep explicit invocation contracts independent of inferred reach.
    let mut inferred_service_machines = arena::IdSet::new();
    for plan in &context.machine_plans {
        if matches!(plan.source, self::context::MachineSource::Item(_))
            && let Some(decl) = context.machine_decl(plan.source)
            && !decl.bodyless
            && !decl.boundary
            && decl.service_reaches.is_empty()
            && decl.service_reach_keyword_source_spans.is_empty()
        {
            inferred_service_machines.insert(plan.machine_id);
        }
    }
    if !inferred_service_machines.is_empty() {
        // Resolve each edge once. The catalog stays fixed during propagation.
        let mut call_edges = Vec::new();
        for (caller, machine) in elaboration.module.machines.iter().enumerate() {
            if !inferred_service_machines.contains(machine.id) {
                continue;
            }
            let mut add_edge = |callee| {
                if let Some(target) = elaboration.module.machine_position(callee)
                    && target != caller
                {
                    call_edges.push((caller, target));
                }
            };
            for block in &machine.blocks {
                for operation in &block.operations {
                    if let Some(callee) = operation.kind.direct_callee() {
                        add_edge(callee);
                    }
                }
                if let terminal_psi::Terminator::InvokeNoNormal { callee, .. } = &block.terminator {
                    add_edge(*callee);
                }
            }
        }
        loop {
            let mut changed = false;
            for &(source, target) in &call_edges {
                let [caller, callee] = elaboration
                    .module
                    .machines
                    .get_disjoint_mut([source, target])
                    .expect("distinct catalog slots for non-self calls");
                let callee_reach = &callee.published_service_ceiling;
                let callee_sync = &callee.published_synchronous_entries;
                if callee_reach.is_empty() && callee_sync.is_empty() {
                    continue;
                }
                let prev_reach = caller.published_service_ceiling.len();
                let prev_sync = caller.published_synchronous_entries.len();
                for service_id in callee_reach {
                    if !caller.published_service_ceiling.contains(service_id) {
                        caller.published_service_ceiling.push(*service_id);
                    }
                }
                if caller.declared_synchronous_entries.is_none() {
                    for service_id in callee_sync {
                        if !caller.published_synchronous_entries.contains(service_id) {
                            caller.published_synchronous_entries.push(*service_id);
                        }
                    }
                }
                if caller.published_service_ceiling.len() != prev_reach
                    || caller.published_synchronous_entries.len() != prev_sync
                {
                    caller.published_service_ceiling.sort_unstable();
                    caller.published_synchronous_entries.sort_unstable();
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for (_, env_slot) in machine_envelopes.iter_mut() {
            let Some(env) = env_slot.as_mut() else {
                continue;
            };
            if !inferred_service_machines.contains(env.machine) {
                continue;
            }
            if let Some(machine) = elaboration.module.machine(env.machine) {
                env.envelope.service_reach = machine.published_service_ceiling.clone();
                for &service_id in &machine.published_synchronous_entries {
                    let entry = terminal_psi::TerminalCallableInvocation::Service(service_id);
                    if !env.envelope.invocations.contains(&entry) {
                        env.envelope.invocations.push(entry);
                    }
                }
                env.envelope.invocations.sort_unstable();
                env.envelope.invocations.dedup();
            }
        }
    }

    // Propagate authored `reaches` ceilings on boundary requirements (e.g.
    // `boundary trait Mark { machine read() -> u64 reaches Mark; }`) onto their
    // published `BoundaryMachineDeclaration` so Stage 06 enforces caller ceilings.
    let mut updated_boundary_reach = false;
    for (boundary_id, boundary_source) in context.boundaries.rows.iter() {
        // A sealed step executes exactly its specialization's worker. Publish
        // those effects on the step, never on the non-executing preparation.
        let worker = activation_steps
            .iter()
            .find(|(step, _)| *step == boundary_id)
            .map(|(_, worker)| {
                elaboration
                    .module
                    .machine_position(*worker)
                    .expect("activation publication resolved the selected body")
            })
            .map(|index| &elaboration.module.machines[index]);
        let reaches = match (&boundary_source.signature.reaches, worker) {
            (_, Some(body)) => body.published_service_ceiling.as_slice(),
            (crate::body::Ceiling::Authored(services), None) => services.as_slice(),
            (crate::body::Ceiling::Inferred, None) => &[],
        };
        if !reaches.is_empty()
            && let Some(published) = elaboration
                .module
                .interfaces
                .boundary_machines
                .iter_mut()
                .find(|entry| entry.id == boundary_id)
        {
            for &service_id in reaches {
                if !published.service_reach_is_installation_bound
                    && !published.fixed_service_reach.contains(&service_id)
                {
                    published.fixed_service_reach.push(service_id);
                    updated_boundary_reach = true;
                }
                if !published.published_service_ceiling.contains(&service_id) {
                    published.published_service_ceiling.push(service_id);
                    updated_boundary_reach = true;
                }
            }
            published.fixed_service_reach.sort_unstable();
            published.published_service_ceiling.sort_unstable();
            if let Some(boundary_env) = elaboration
                .module
                .execution
                .callables
                .boundary_envelopes
                .iter_mut()
                .flatten()
                .find(|entry| entry.boundary == boundary_id)
            {
                boundary_env.envelope.service_reach = published.published_service_ceiling.clone();
            }
        }
        let invokes = match (&boundary_source.signature.invokes, worker) {
            (_, Some(body)) => body.published_synchronous_entries.as_slice(),
            (crate::body::Ceiling::Authored(entries), None) => entries.as_slice(),
            (crate::body::Ceiling::Inferred, None) => &[],
        };
        if !invokes.is_empty()
            && let Some(published) = elaboration
                .module
                .interfaces
                .boundary_machines
                .iter_mut()
                .find(|entry| entry.id == boundary_id)
        {
            for &service_id in invokes {
                if !published
                    .published_synchronous_entries
                    .contains(&service_id)
                {
                    published.published_synchronous_entries.push(service_id);
                }
            }
            published.published_synchronous_entries.sort_unstable();
            if let Some(boundary_env) = elaboration
                .module
                .execution
                .callables
                .boundary_envelopes
                .iter_mut()
                .flatten()
                .find(|entry| entry.boundary == boundary_id)
            {
                for &service_id in &published.published_synchronous_entries {
                    let invocation = terminal_psi::TerminalCallableInvocation::Service(service_id);
                    if !boundary_env.envelope.invocations.contains(&invocation) {
                        boundary_env.envelope.invocations.push(invocation);
                    }
                }
                boundary_env.envelope.invocations.sort_unstable();
                boundary_env.envelope.invocations.dedup();
            }
        }
    }
    let callback_plans = prepare_callback_plans(&context, &mut elaboration.module);
    if updated_boundary_reach || !derived_invokes_machines.is_empty() {
        propagate_boundary_services(
            &mut elaboration.module,
            updated_boundary_reach,
            &derived_invokes_machines,
        );
    }
    if updated_boundary_reach {
        for machine in &elaboration.module.machines {
            if machine.declared_service_reach.is_none()
                && let Some(Some(entry)) = machine_envelopes.get_mut(machine.id)
            {
                entry.envelope.service_reach = machine.published_service_ceiling.clone();
            }
        }
    }
    if !derived_invokes_machines.is_empty() {
        for machine in &elaboration.module.machines {
            if derived_invokes_machines.contains(machine.id)
                && !machine.published_synchronous_entries.is_empty()
                && let Some(Some(entry)) = machine_envelopes.get_mut(machine.id)
            {
                for &service_id in &machine.published_synchronous_entries {
                    let inv = terminal_psi::TerminalCallableInvocation::Service(service_id);
                    if !entry.envelope.invocations.contains(&inv) {
                        entry.envelope.invocations.push(inv);
                    }
                }
                entry.envelope.invocations.sort_unstable();
                entry.envelope.invocations.dedup();
            }
        }

        // Follow callable parameters through block arguments and direct calls.
        // Public and private bodies publish the same inferred invocation row.
        let mut machine_param_origins: Vec<(
            MachineId,
            Vec<(semantic_vocabulary::ValueId, Vec<u32>)>,
        )> = Vec::new();
        for machine in &elaboration.module.machines {
            if !inferred_callable_parameters.contains(machine.id)
                || !machine.contract.parameters.iter().any(|parameter| {
                    matches!(
                        parameter.scalar_type,
                        semantic_vocabulary::ScalarType::Callable(_)
                    )
                })
            {
                continue;
            }
            let scalar_coords: Vec<u32> = if machine.contract.parameter_order.is_empty() {
                (0..machine.contract.parameters.len() as u32).collect()
            } else {
                machine
                    .contract
                    .parameter_order
                    .iter()
                    .enumerate()
                    .filter_map(|(coord, kind)| {
                        matches!(kind, terminal_psi::BoundaryParameterKind::Scalar)
                            .then_some(coord as u32)
                    })
                    .collect()
            };
            let mut origins: Vec<(semantic_vocabulary::ValueId, Vec<u32>)> = Vec::new();
            for (param, &coord) in machine.contract.parameters.iter().zip(scalar_coords.iter()) {
                if matches!(
                    param.scalar_type,
                    semantic_vocabulary::ScalarType::Callable(_)
                ) {
                    origins.push((param.id, vec![coord]));
                }
            }
            let mut flow_changed = true;
            while flow_changed {
                flow_changed = false;
                for block in &machine.blocks {
                    let mut succs: Vec<(
                        semantic_vocabulary::BlockId,
                        &[semantic_vocabulary::ValueId],
                    )> = Vec::new();
                    match &block.terminator {
                        terminal_psi::Terminator::Jump {
                            target, arguments, ..
                        } => succs.push((*target, arguments.as_slice())),
                        terminal_psi::Terminator::Conditional {
                            when_true,
                            when_false,
                            ..
                        } => {
                            succs.push((when_true.target, when_true.arguments.as_slice()));
                            succs.push((when_false.target, when_false.arguments.as_slice()));
                        }
                        _ => {}
                    }
                    for (target_id, edge_args) in succs {
                        let Some(target_block) = machine.block(&target_id) else {
                            continue;
                        };
                        for (&arg_val, target_param) in
                            edge_args.iter().zip(target_block.parameters.iter())
                        {
                            let Some(src_coords) = origins
                                .iter()
                                .find(|(value_id, _)| *value_id == arg_val)
                                .map(|(_, coords)| coords.clone())
                            else {
                                continue;
                            };
                            if let Some((_, dst_coords)) = origins
                                .iter_mut()
                                .find(|(value_id, _)| *value_id == target_param.id)
                            {
                                for coord in src_coords {
                                    if !dst_coords.contains(&coord) {
                                        dst_coords.push(coord);
                                        flow_changed = true;
                                    }
                                }
                            } else {
                                origins.push((target_param.id, src_coords));
                                flow_changed = true;
                            }
                        }
                    }
                }
            }
            machine_param_origins.push((machine.id, origins));
        }

        let mut param_inv_changed = true;
        while param_inv_changed {
            param_inv_changed = false;
            let snapshot_envelopes = machine_envelopes.map(|_, entry| {
                entry
                    .as_ref()
                    .into_iter()
                    .flat_map(|entry| &entry.envelope.invocations)
                    .filter_map(|inv| match inv {
                        terminal_psi::TerminalCallableInvocation::Parameter(coord) => Some(*coord),
                        _ => None,
                    })
                    .collect::<Vec<_>>()
            });
            for (machine_id, origins) in &machine_param_origins {
                let Some(machine) = elaboration.module.machine(*machine_id) else {
                    continue;
                };
                let mut added_coords: Vec<u32> = Vec::new();
                let mut record_val = |value_id: semantic_vocabulary::ValueId| {
                    if let Some((_, coords)) = origins.iter().find(|(id, _)| *id == value_id) {
                        for &coord in coords {
                            if !added_coords.contains(&coord) {
                                added_coords.push(coord);
                            }
                        }
                    }
                };
                for block in &machine.blocks {
                    for operation in &block.operations {
                        match &operation.kind {
                            terminal_psi::OperationKind::CallMachine { callee, .. } => {
                                record_val(*callee);
                            }
                            terminal_psi::OperationKind::Call {
                                callee, arguments, ..
                            }
                            | terminal_psi::OperationKind::CallUnit {
                                callee, arguments, ..
                            }
                            | terminal_psi::OperationKind::CallStructuralScalar {
                                callee,
                                arguments,
                                ..
                            }
                            | terminal_psi::OperationKind::CallStructuralWithScalarArguments {
                                callee,
                                arguments,
                                ..
                            } => {
                                if let Some(callee_coords) = snapshot_envelopes.get(*callee)
                                    && !callee_coords.is_empty()
                                    && let Some(callee_machine) =
                                        elaboration.module.machine(*callee)
                                {
                                    for &callee_coord in callee_coords {
                                        let scalar_pos = callee_machine
                                            .contract
                                            .parameter_order
                                            .iter()
                                            .take(callee_coord as usize)
                                            .filter(|kind| {
                                                matches!(
                                                    kind,
                                                    terminal_psi::BoundaryParameterKind::Scalar
                                                )
                                            })
                                            .count();
                                        if let Some(&arg_val) = arguments.get(scalar_pos) {
                                            record_val(arg_val);
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
                if !added_coords.is_empty()
                    && let Some(Some(entry)) = machine_envelopes.get_mut(machine.id)
                {
                    let before = entry.envelope.invocations.len();
                    for coord in added_coords {
                        let inv = terminal_psi::TerminalCallableInvocation::Parameter(coord);
                        if !entry.envelope.invocations.contains(&inv) {
                            entry.envelope.invocations.push(inv);
                        }
                    }
                    if entry.envelope.invocations.len() != before {
                        entry.envelope.invocations.sort_unstable();
                        entry.envelope.invocations.dedup();
                        param_inv_changed = true;
                    }
                }
            }
        }
    }

    // Register a canonical `ServiceDeclaration` for every `ServiceId` referenced
    // in machine ceilings, boundary ceilings, or callable envelopes so Stage 06
    // (`callable_envelopes.rs`) validates every service authority without returning
    // "unknown authority".
    let mut required_services: Vec<semantic_vocabulary::ServiceId> = elaboration
        .module
        .machines
        .iter()
        .flat_map(|machine| {
            machine
                .published_service_ceiling
                .iter()
                .chain(machine.published_synchronous_entries.iter())
                .chain(
                    machine
                        .declared_service_reach
                        .iter()
                        .flat_map(|reach| reach.iter()),
                )
                .chain(
                    machine
                        .declared_synchronous_entries
                        .iter()
                        .flat_map(|entries| entries.iter()),
                )
                .copied()
        })
        .chain(
            elaboration
                .module
                .interfaces
                .boundary_machines
                .iter()
                .flat_map(|boundary| {
                    boundary
                        .published_service_ceiling
                        .iter()
                        .chain(boundary.published_synchronous_entries.iter())
                        .copied()
                        .chain(boundary.owning_service)
                }),
        )
        .chain(
            elaboration
                .module
                .execution
                .callables
                .contracts
                .iter()
                .flat_map(|contract| contract.envelope.service_reach.iter().copied()),
        )
        .chain(
            machine_envelopes
                .values()
                .flatten()
                .flat_map(|entry| entry.envelope.service_reach.iter().copied()),
        )
        .chain(
            machine_envelopes
                .values()
                .flatten()
                .flat_map(|entry| entry.envelope.invocations.iter())
                .filter_map(|invocation| match invocation {
                    terminal_psi::TerminalCallableInvocation::Service(service_id) => {
                        Some(*service_id)
                    }
                    _ => None,
                }),
        )
        .collect();
    // An untaken readiness call can be the service's only use.
    required_services.extend(context.build_selections.iter().filter_map(|selection| {
        if let terminal_check_tables::program::LoweredBuildSelection::Declaration {
            readiness_service,
            ..
        } = selection
        {
            *readiness_service
        } else {
            None
        }
    }));
    required_services.sort_unstable();
    required_services.dedup();
    let mut service_queue = required_services;
    let mut service_cursor = 0usize;
    while service_cursor < service_queue.len() {
        let service_id = service_queue[service_cursor];
        service_cursor += 1;
        if !elaboration
            .module
            .interfaces
            .services
            .iter()
            .any(|decl| decl.id == service_id)
        {
            let service_decl_info = context
                .service_keys
                .get((service_id.get() as usize).saturating_sub(1))
                .and_then(|key| match key {
                    context::ServiceKey::Declaration(owner) => {
                        let item = context.item_for_symbol(owner.raw())?;
                        match context.syntax.items.item(item) {
                            syntax_trees::item::Item::Trait(definition) => {
                                let name = definition.name.as_str(context.syntax).to_owned();
                                let revision = context.sources.and_then(|sources| {
                                    core_marker_revision(
                                        sources,
                                        definition.name.source_span().source_id,
                                        &name,
                                    )
                                });
                                let trait_param_names: Vec<&str> = context
                                    .syntax
                                    .items
                                    .type_parameters(definition.type_parameters)
                                    .iter()
                                    .map(|param| param.name.as_str(context.syntax))
                                    .collect();
                                let parent_keys: Vec<_> = context
                                    .syntax
                                    .type_references
                                    .type_reference_handles(definition.parents)
                                    .iter()
                                    .filter_map(|&parent_ref| {
                                        context.parent_service_key(
                                            parent_ref,
                                            &trait_param_names,
                                            &[],
                                        )
                                    })
                                    .collect();
                                let package_owner = context
                                    .sources
                                    .and_then(|sources| {
                                        sources.get(definition.name.source_span().source_id)
                                    })
                                    .and_then(|file| file.package_identity);
                                let core_revision = context
                                    .sources
                                    .and_then(|sources| {
                                        sources.bundled_core_file(
                                            definition.name.source_span().source_id,
                                        )
                                    })
                                    .and_then(|file| file.core_revision_digest());
                                let build_companion = context.sources.is_some_and(|sources| {
                                    sources
                                        .build_companion_file(
                                            definition.name.source_span().source_id,
                                        )
                                        .is_some()
                                });
                                Some((
                                    name,
                                    revision,
                                    parent_keys,
                                    package_owner,
                                    core_revision,
                                    build_companion,
                                ))
                            }
                            _ => None,
                        }
                    }
                    context::ServiceKey::Applied(owner, type_args) => {
                        let item = context.item_for_symbol(owner.raw())?;
                        match context.syntax.items.item(item) {
                            syntax_trees::item::Item::Trait(definition) => {
                                let base_name = definition.name.as_str(context.syntax);
                                let args_suffix = type_args
                                    .iter()
                                    .map(|arg| arg.identity_fragment())
                                    .collect::<Vec<_>>()
                                    .join(",");
                                let name = format!("{base_name}<{args_suffix}>");
                                let trait_param_names: Vec<&str> = context
                                    .syntax
                                    .items
                                    .type_parameters(definition.type_parameters)
                                    .iter()
                                    .map(|param| param.name.as_str(context.syntax))
                                    .collect();
                                let parent_keys: Vec<_> = context
                                    .syntax
                                    .type_references
                                    .type_reference_handles(definition.parents)
                                    .iter()
                                    .filter_map(|&parent_ref| {
                                        context.parent_service_key(
                                            parent_ref,
                                            &trait_param_names,
                                            type_args,
                                        )
                                    })
                                    .collect();
                                let package_owner = context
                                    .sources
                                    .and_then(|sources| {
                                        sources.get(definition.name.source_span().source_id)
                                    })
                                    .and_then(|file| file.package_identity);
                                Some((name, None, parent_keys, package_owner, None, false))
                            }
                            _ => None,
                        }
                    }
                    context::ServiceKey::Intrinsic(service) => Some((
                        service.name().to_owned(),
                        language_core::bundled_files::BundledFile::CoreAssembly
                            .core_revision_digest(),
                        Vec::new(),
                        None,
                        None,
                        false,
                    )),
                    context::ServiceKey::Unresolved(_) => None,
                });
            let is_core_assembly_service = matches!(
                service_decl_info
                    .as_ref()
                    .map(|(name, revision, _, _, _, _)| (name.as_str(), revision.is_some())),
                Some((
                    "MachineControl"
                        | "PortIo"
                        | "InterruptControl"
                        | "InterruptEntry"
                        | "RootMemoryAccess",
                    false
                ))
            );
            if let Some((ref name, revision_opt, ref parent_keys, _, _, _)) = service_decl_info
                && (revision_opt.is_some() || is_core_assembly_service)
            {
                use application_identity::type_identity::encoding::{
                    CoordinateTag, atom, byte_atom, compound,
                };
                use application_identity::type_identity::vocabulary::{NameForm, OwnerForm};
                let app_str = terminal_psi::core_marker_service_application(name.as_str());
                let decl_str = if let Some(revision) = revision_opt {
                    compound(
                        NameForm::Nominal,
                        [
                            byte_atom(OwnerForm::ToolchainSource, revision),
                            atom(CoordinateTag::Path, name.as_str()),
                        ],
                    )
                } else {
                    compound(
                        NameForm::Nominal,
                        [atom(CoordinateTag::Path, name.as_str())],
                    )
                };
                let identity = identities.intern(&app_str);
                let declaration_id = identities.intern(&decl_str);
                let mut parents = Vec::new();
                let mut parent_names: Vec<String> = Vec::new();
                for (parent_sym, parent_key) in parent_keys {
                    let parent_id = context.intern_service_key(parent_key.clone());
                    parents.push(parent_id);
                    if !service_queue.contains(&parent_id) {
                        service_queue.push(parent_id);
                    }
                    if let Some(parent_item) = context.item_for_symbol(parent_sym.raw())
                        && let syntax_trees::item::Item::Trait(parent_trait) =
                            context.syntax.items.item(parent_item)
                    {
                        parent_names.push(parent_trait.name.as_str(context.syntax).to_owned());
                    }
                }
                parents.sort_unstable();
                parents.dedup();
                elaboration
                    .module
                    .interfaces
                    .services
                    .push(terminal_psi::ServiceDeclaration {
                        id: service_id,
                        identity,
                        parents,
                    });
                if !elaboration
                    .module
                    .interfaces
                    .service_schemas
                    .iter()
                    .any(|schema| schema.application == identity)
                {
                    let mut surface = service_surface::ServiceSurface::default();
                    let app_surface_id = surface.identities.intern(&app_str);
                    let trait_name_id = surface.identities.intern(name.as_str());
                    surface.trait_name = trait_name_id;
                    surface.receiver_applications.push(
                        service_surface::ServiceReceiverApplication {
                            application: app_surface_id,
                            trait_name: trait_name_id,
                            trait_package_identity: None,
                            argument_identities: Vec::new(),
                            lifetime_argument_identities: Vec::new(),
                            requirement_identities: Vec::new(),
                        },
                    );
                    for parent_name in parent_names {
                        let parent_app_str =
                            terminal_psi::core_marker_service_application(parent_name.as_str());
                        let parent_app_id = surface.identities.intern(&parent_app_str);
                        let parent_trait_id = surface.identities.intern(parent_name.as_str());
                        surface.receiver_applications.push(
                            service_surface::ServiceReceiverApplication {
                                application: parent_app_id,
                                trait_name: parent_trait_id,
                                trait_package_identity: None,
                                argument_identities: Vec::new(),
                                lifetime_argument_identities: Vec::new(),
                                requirement_identities: Vec::new(),
                            },
                        );
                    }
                    elaboration.module.interfaces.service_schemas.push(
                        terminal_psi::TerminalServiceSchema {
                            declaration: declaration_id,
                            application: identity,
                            surface: std::sync::Arc::new(surface),
                        },
                    );
                }
            } else {
                let service_name = service_decl_info
                    .as_ref()
                    .map(|(name, _, _, _, _, _)| name.as_str());
                let package_owner = service_decl_info
                    .as_ref()
                    .and_then(|(_, _, _, pkg, _, _)| *pkg);
                let identity = service_name
                    .map(|name| identities.intern(name))
                    .filter(|&candidate| {
                        !elaboration
                            .module
                            .interfaces
                            .services
                            .iter()
                            .any(|decl| decl.identity == candidate)
                    })
                    .unwrap_or_else(|| {
                        identities.intern(&format!("side_table::service#{}", service_id.get()))
                    });
                let mut parents = Vec::new();
                if let Some((_, _, ref parent_keys, _, _, _)) = service_decl_info {
                    for (_, parent_key) in parent_keys {
                        let parent_id = context.intern_service_key(parent_key.clone());
                        parents.push(parent_id);
                        if !service_queue.contains(&parent_id) {
                            service_queue.push(parent_id);
                        }
                    }
                }
                parents.sort_unstable();
                parents.dedup();
                elaboration
                    .module
                    .interfaces
                    .services
                    .push(terminal_psi::ServiceDeclaration {
                        id: service_id,
                        identity,
                        parents,
                    });
                let core_revision = service_decl_info
                    .as_ref()
                    .and_then(|(_, _, _, _, revision, _)| *revision);
                let is_build_companion = service_decl_info
                    .as_ref()
                    .is_some_and(|(_, _, _, _, _, companion)| *companion);
                if let Some(name) = service_name
                    && (package_owner.is_some() || core_revision.is_some() || is_build_companion)
                {
                    use application_identity::type_identity::encoding::{
                        CoordinateTag, atom, byte_atom, compound,
                    };
                    use application_identity::type_identity::vocabulary::{NameForm, OwnerForm};
                    let declaration_id = match (package_owner, core_revision) {
                        (Some(package), _) => {
                            let decl_str = compound(
                                NameForm::Nominal,
                                [
                                    byte_atom(OwnerForm::Package, &package.digest()),
                                    atom(CoordinateTag::Path, name),
                                ],
                            );
                            identities.intern(&decl_str)
                        }
                        (None, Some(digest)) => {
                            let decl_str = compound(
                                NameForm::Nominal,
                                [
                                    byte_atom(OwnerForm::ToolchainSource, digest),
                                    atom(CoordinateTag::Path, name),
                                ],
                            );
                            identities.intern(&decl_str)
                        }
                        (None, None) => identities.intern(name),
                    };
                    let app_text = identities.text(identity).unwrap_or(name).to_owned();
                    if !elaboration
                        .module
                        .interfaces
                        .service_schemas
                        .iter()
                        .any(|schema| {
                            schema.declaration == declaration_id && schema.application == identity
                        })
                    {
                        let mut surface = service_surface::ServiceSurface::default();
                        let app_surface_id = surface.identities.intern(&app_text);
                        let trait_name_id = surface.identities.intern(name);
                        surface.trait_name = trait_name_id;
                        surface.trait_package_identity = package_owner;
                        surface.receiver_applications.push(
                            service_surface::ServiceReceiverApplication {
                                application: app_surface_id,
                                trait_name: trait_name_id,
                                trait_package_identity: package_owner,
                                argument_identities: Vec::new(),
                                lifetime_argument_identities: Vec::new(),
                                requirement_identities: Vec::new(),
                            },
                        );
                        elaboration.module.interfaces.service_schemas.push(
                            terminal_psi::TerminalServiceSchema {
                                declaration: declaration_id,
                                application: identity,
                                surface: std::sync::Arc::new(surface),
                            },
                        );
                    }
                }
            }
        }
    }
    elaboration
        .module
        .interfaces
        .services
        .sort_unstable_by_key(|decl| decl.id);
    // Close service parent lists transitively (`WallClock -> ExtendedClock -> BaseClock`)
    // so Psi foundation validation sees the complete ancestor closure.
    loop {
        let mut changed = false;
        let snapshot: Vec<(
            semantic_vocabulary::ServiceId,
            Vec<semantic_vocabulary::ServiceId>,
        )> = elaboration
            .module
            .interfaces
            .services
            .iter()
            .map(|decl| (decl.id, decl.parents.clone()))
            .collect();
        for decl in &mut elaboration.module.interfaces.services {
            let mut added = Vec::new();
            for &parent in &decl.parents {
                if let Some((_, ancestors)) = snapshot.iter().find(|(id, _)| *id == parent) {
                    for &ancestor in ancestors {
                        if ancestor != decl.id
                            && !decl.parents.contains(&ancestor)
                            && !added.contains(&ancestor)
                        {
                            added.push(ancestor);
                        }
                    }
                }
            }
            if !added.is_empty() {
                decl.parents.extend(added);
                decl.parents.sort_unstable();
                decl.parents.dedup();
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    // The callable identity includes the dispatch policy. Identify a primitive
    // by the original, authenticated declaration and its checked scalar types.
    let mut float_boundaries: Vec<(usize, numerics::intrinsics::NumericIntrinsic)> = Vec::new();
    for (index, boundary) in elaboration
        .module
        .interfaces
        .boundary_machines
        .iter()
        .enumerate()
    {
        if boundary.numeric_intrinsic.is_some() {
            continue;
        }
        let Some(source) = context.boundaries.row(boundary.id) else {
            continue;
        };
        let Some(&(_, declaration)) = context
            .numeric_boundaries
            .iter()
            .find(|(id, _)| *id == boundary.id)
        else {
            continue;
        };
        // The module's domain identities are not published yet. Read the
        // selected overload's policy from its resolved result type.
        let result_policy = source
            .signature
            .result
            .and_then(|result| result.qualification().policy);
        if let Some(meaning) =
            resolve_side_table_numeric_intrinsic(result_policy, declaration, boundary)
        {
            float_boundaries.push((index, meaning));
        }
    }
    for (index, meaning) in float_boundaries {
        let boundary = &mut elaboration.module.interfaces.boundary_machines[index];
        let saved_result_qualifications = match &boundary.result {
            terminal_psi::BoundaryMachineResult::Scalar(qualified) => {
                Some(qualified.qualifications)
            }
            _ => None,
        };
        if terminal_semantics::numeric_primitives::populate_canonical_boundary(
            meaning,
            boundary,
            &mut identities,
        )
        .is_ok()
            && let Some(qual) = saved_result_qualifications
            && qual != semantic_vocabulary::ScalarQualificationSetId::ZERO
            && let terminal_psi::BoundaryMachineResult::Scalar(ref mut qualified) = boundary.result
        {
            qualified.qualifications = qual;
        }
    }
    queue_checked_numeric(&context, &mut elaboration, &mut identities)
        .map_err(|reason| refuse(entry, Construct::Machine, Unserved::Declaration(reason)))?;
    attach_side_table_hosted_process_exit_primitive(
        &context,
        &mut elaboration.module,
        &mut identities,
    );
    access::publish_conformers(&context, &mut elaboration.module, &mut identities, &domains)?;
    elaboration.module.identities = identities.build();
    views::publish(&context, entry, &signatures, &mut elaboration.module)?;
    // The initial outcome predates assembly and boundary reach propagation.
    // Publish the final inferred entry row for closed roots. Open installation
    // dependencies retain their separate bounds.
    if let Some(terminal_psi::TargetMachineCallable::Machine(root)) = elaboration.module.entry
        && elaboration
            .module
            .interfaces
            .root_service_reach
            .installation_dependencies
            .is_empty()
        && let Some(machine_pos) = elaboration.module.machine_position(root)
        && elaboration.module.machines[machine_pos]
            .declared_service_reach
            .is_none()
    {
        elaboration
            .module
            .interfaces
            .root_service_reach
            .concrete
            .clone_from(&elaboration.module.machines[machine_pos].published_service_ceiling);
    }
    elaboration.module.execution.callables.machine_envelopes = machine_envelopes.into_values();
    publish_boundary_declaration_contracts(&mut elaboration.module)?;
    // Write frames and suspension crossings are published unconditionally
    // inside `attach_prepared_providers` -> `finish_side_table_storage` once
    // storage planning and claim publication complete.
    let extra_root_machines: Vec<(u32, MachineId)> = extra_root_symbols
        .iter()
        .copied()
        .filter_map(|symbol_id| {
            let source = context.machine_source_for_symbol(symbol_id)?;
            context
                .plans_for_source(source)
                .find(|plan| plan.state_index == 0)
                .map(|plan| (symbol_id, plan.machine_id))
        })
        .collect();

    let policy_machines: Vec<(
        u32,
        MachineId,
        Option<terminal_check_tables::program::CallingOrigin>,
    )> = calling_policy_specs
        .iter()
        .filter_map(|spec| {
            let source = context.machine_source_for_symbol(spec.policy_member_symbol.raw())?;
            let specialized = context.plans_for_source(source).find(|plan| {
                plan.state_index == 0
                    && plan.synthetic_spec.is_some_and(|spec_index| {
                        context
                            .synthetic_conformance_specs
                            .get(spec_index)
                            .is_some_and(|synth| {
                                synth.calling_policy_owner_trait == Some(spec.owner_trait_symbol)
                            })
                    })
            });
            let matched = specialized.or_else(|| {
                context
                    .plans_for_source(source)
                    .find(|plan| plan.state_index == 0)
            })?;
            Some((
                spec.owner_trait_symbol,
                matched.machine_id,
                sources.and_then(|files| spec.origin(files)),
            ))
        })
        .collect();

    let mut machine_sources: arena::IdTable<MachineId, _> = arena::IdTable::default();
    if sources.is_some() || !extra_root_machines.is_empty() || !policy_machines.is_empty() {
        for plan in &context.machine_plans {
            let source = context
                .machine_decl(plan.source)
                .map(|declaration| declaration.name.source_span().source_id);
            let stored = machine_sources.push(source);
            if stored != plan.machine_id {
                return Err(refuse(
                    entry,
                    Construct::Machine,
                    Unserved::Machine("policy declaration source order"),
                ));
            }
        }
    }
    let boundary_sources: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        source_text::SourceId,
    )> = context
        .lowered_requirements
        .iter()
        .map(|row| {
            let source_id = context
                .syntax
                .items
                .state_signature(row.requirement.signature)
                .name
                .source_span()
                .source_id;
            (row.boundary, source_id)
        })
        .collect();
    if let Some(files) = sources {
        elaboration.boundary_files = boundary_sources
            .iter()
            .filter_map(|&(boundary, source)| {
                let file = files.get(source)?;
                if file.origin.is_toolchain() {
                    return None;
                }
                Some((boundary, file.logical_filename().ok()?.to_owned()))
            })
            .collect();
    }

    let mut conformance_members: Vec<SideTableLoweredConformanceMember> = context
        .machine_plans
        .iter()
        .filter(|plan| plan.state_index == 0)
        .filter_map(|plan| {
            let conformance_item = plan.source.conformance()?;
            let conformance_symbol = context
                .resolved
                .item_symbol(context.dense_index, conformance_item)?;
            let method_name = context
                .machine_decl(plan.source)?
                .name
                .as_str(context.syntax);
            let requirement = match plan.source {
                context::MachineSource::ConformanceMember { member_index, .. } => context
                    .boundary_requirement_for_member(
                        conformance_item,
                        conformance_symbol.raw(),
                        member_index,
                        method_name,
                    ),
                context::MachineSource::Item(_) | context::MachineSource::TraitDefault { .. } => {
                    context.boundary_requirement(conformance_item, method_name)
                }
            };
            if plan.synthetic_spec.is_some_and(|spec_index| {
                context
                    .synthetic_conformance_specs
                    .get(spec_index)
                    .is_some_and(|spec| !spec.symbolic_const_params.is_empty())
            }) {
                return None;
            }
            let boundary_id = plan.synthetic_spec.and_then(|spec_index| {
                context
                    .synthetic_conformance_specs
                    .get(spec_index)
                    .and_then(|spec| spec.boundary_id)
            });
            Some(SideTableLoweredConformanceMember {
                conformance_symbol_id: conformance_symbol.raw(),
                requirement,
                machine_id: plan.machine_id,
                boundary_id,
            })
        })
        .collect();

    for method in &context.selected_provider_methods {
        let mut added_specialized = false;
        for plan in context.plans_for_source(context::MachineSource::Item(method.implementation)) {
            if plan.state_index == 0
                && let Some(spec_index) = plan.synthetic_spec
                && let Some(spec) = context.synthetic_conformance_specs.get(spec_index)
                && spec.symbolic_const_params.is_empty()
                && let Some(boundary_id) = spec.boundary_id
            {
                conformance_members.push(SideTableLoweredConformanceMember {
                    conformance_symbol_id: method.conformance.raw(),
                    requirement: Some(method.requirement),
                    machine_id: plan.machine_id,
                    boundary_id: Some(boundary_id),
                });
                added_specialized = true;
            }
        }
        // Unreached defaults have no machine in this Product.
        if !added_specialized
            && let Some(machine_id) = context.machine_for_item_handle(method.implementation)
        {
            conformance_members.push(SideTableLoweredConformanceMember {
                conformance_symbol_id: method.conformance.raw(),
                requirement: Some(method.requirement),
                machine_id,
                boundary_id: None,
            });
        }
    }

    for sel in context.prepared_provider_selections {
        if sel.member_overrides.is_empty() {
            continue;
        }
        for (method_name, target_sym) in &sel.member_overrides {
            let Some(source) = context.machine_source_for_symbol(*target_sym) else {
                continue;
            };
            let Some(machine_id) = context
                .plans_for_source(source)
                .find_map(|plan| (plan.state_index == 0).then_some(plan.machine_id))
            else {
                continue;
            };
            for method in &sel.methods {
                if method.method_name == *method_name {
                    conformance_members.push(SideTableLoweredConformanceMember {
                        conformance_symbol_id: sel.conformance_symbol_id,
                        requirement: Some(method.requirement),
                        machine_id,
                        boundary_id: None,
                    });
                }
            }
        }
    }

    let specialized_boundary_operands = context
        .specialized_boundary_methods
        .iter()
        .filter_map(|method| {
            let operands = boundary_method_operands(
                &context.typed.type_pool,
                &method.type_args,
                &method.const_overrides,
            )?
            .into_iter()
            .map(|(kind, text)| (kind, std::sync::Arc::from(text)))
            .collect();
            Some((method.boundary_id, operands))
        })
        .collect();

    let mut native_callbacks = Vec::new();
    for method in &context.specialized_boundary_methods {
        let state_sig = context
            .syntax
            .items
            .state_signature(method.requirement.signature);
        if state_sig.native_callback_parameters.is_empty() {
            continue;
        }
        let (registrar_owner_name, trait_param_count) = context
            .item_for_symbol(method.requirement.owner.raw())
            .and_then(|item| match context.syntax.items.item(item) {
                syntax_trees::item::Item::Trait(trait_def) => Some((
                    trait_def.name.as_str(context.syntax).to_owned(),
                    trait_def.type_parameters.len(),
                )),
                _ => None,
            })
            .unwrap_or_else(|| (String::new(), 0));
        let mut static_machine_ordinal = 0u32;
        for (method_param_index, parameter) in context
            .syntax
            .items
            .type_parameters(state_sig.type_parameters)
            .iter()
            .enumerate()
        {
            let binder_name = parameter.name.as_str(context.syntax);
            let inbound_member_symbol = match parameter.kind {
                syntax_trees::item::TypeParameterKind::Const { type_reference } => context
                    .resolved
                    .type_symbol(context.dense_index, type_reference)
                    .filter(|symbol| context.resolved.trait_method(*symbol).is_some()),
                syntax_trees::item::TypeParameterKind::Machine {
                    contract: Some(syntax_trees::item::MachineParameterContract::Nominal { .. }),
                } => context
                    .resolved
                    .parameter_symbol(parameter.name.source_span())
                    .and_then(|param_symbol| {
                        context
                            .resolved
                            .nominal_contracts
                            .iter()
                            .find(|&&(candidate, _)| candidate == param_symbol)
                            .map(|&(_, target)| target)
                    }),
                _ => None,
            };
            let Some(inbound_member_symbol) = inbound_member_symbol else {
                continue;
            };
            let ordinal = static_machine_ordinal;
            static_machine_ordinal = static_machine_ordinal.saturating_add(1);
            let Some(native_callback) = state_sig
                .native_callback_parameters
                .iter()
                .find(|candidate| candidate.binder.as_str(context.syntax) == binder_name)
            else {
                continue;
            };
            let Some(inbound_boundary) = context.boundary_for_symbol(inbound_member_symbol.raw())
            else {
                continue;
            };
            let Some((inbound_trait_symbol, inbound_owner_name, inbound_method_name)) = context
                .syntax
                .root_item_handles()
                .iter()
                .find_map(|&item_handle| {
                    let syntax_trees::item::Item::Trait(trait_def) =
                        context.syntax.items.item(item_handle)
                    else {
                        return None;
                    };
                    let owner_sym = context
                        .resolved
                        .item_symbol(context.dense_index, item_handle)?;
                    let sig_handle = context
                        .syntax
                        .items
                        .state_signatures(trait_def.machines)
                        .iter()
                        .copied()
                        .find(|&sig| {
                            context.resolved.boundary_member(sig) == Some(inbound_member_symbol)
                        })?;
                    let method_name = context
                        .syntax
                        .items
                        .state_signature(sig_handle)
                        .name
                        .as_str(context.syntax)
                        .to_owned();
                    Some((
                        owner_sym.raw(),
                        trait_def.name.as_str(context.syntax).to_owned(),
                        method_name,
                    ))
                })
            else {
                continue;
            };
            let arg_slot = trait_param_count + method_param_index;
            let Some(&raw_arg) = method.type_args.get(arg_slot) else {
                continue;
            };
            let Some(body_machine) = context.callback_machine(raw_arg, &method.type_args) else {
                continue;
            };
            let binder_id = semantic_vocabulary::nominal_callback_binder_id(
                &registrar_owner_name,
                ordinal,
                binder_name,
            );
            let body_span = context
                .machine_plan(body_machine)
                .filter(|plan| plan.state_index == 0)
                .and_then(|plan| context.machine_decl(plan.source))
                .map(|decl| decl.name.source_span());
            native_callbacks.push(context::LoweredNativeCallback {
                registrar_boundary: method.boundary_id,
                generic_formal_ordinal: method_param_index as u32,
                static_machine_ordinal: ordinal,
                binder_id,
                native_ordinal: native_callback.native_ordinal,
                inbound_boundary,
                inbound_trait_symbol,
                inbound_owner_name: std::sync::Arc::from(inbound_owner_name),
                inbound_method_name: std::sync::Arc::from(inbound_method_name),
                body_machine,
                body_span,
            });
        }
    }

    for row in &mut context.lowered_requirements {
        if let Some(method) = context
            .specialized_boundary_methods
            .iter()
            .find(|method| method.boundary_id == row.boundary)
        {
            row.constants.clone_from(&method.const_overrides);
            for (slot, &argument) in method.type_args.iter().enumerate() {
                if !row.constants.iter().any(|&(index, _)| index == slot)
                    && let Some(ty) = typed_trees::side_table::TypeId::new(argument)
                    && let Some(value) = context.typed.type_pool.const_u64_value(ty)
                {
                    row.constants.push((slot, value));
                }
            }
        }
        for callback in &native_callbacks {
            if callback.registrar_boundary == row.boundary
                && let Some(span) = callback.body_span
            {
                row.callbacks
                    .push((callback.generic_formal_ordinal as usize, span));
            }
        }
    }

    let mut conformance_member_machines = arena::IdSet::new();
    for member in &conformance_members {
        conformance_member_machines.insert(member.machine_id);
    }
    let mut roots = SideTableLoweredRoots {
        service_aliases: context.service_aliases.clone(),
        private_helpers: context
            .machine_plans
            .iter()
            .filter_map(|plan| {
                let context::MachineSource::Item(_) = plan.source else {
                    return None;
                };
                let declaration = context.machine_decl(plan.source)?;
                (!declaration.is_public
                    && !declaration.boundary
                    && !declaration.bodyless
                    && !conformance_member_machines.contains(plan.machine_id))
                .then_some(plan.machine_id)
            })
            .collect(),
        service_owners: context
            .service_keys
            .iter()
            .map(|key| match key {
                context::ServiceKey::Declaration(owner)
                | context::ServiceKey::Applied(owner, _) => Some(*owner),
                context::ServiceKey::Unresolved(_) | context::ServiceKey::Intrinsic(_) => None,
            })
            .collect(),
        indexed_helpers: indexed_helpers(&context),
        erased_private_machines: std::mem::take(&mut context.erased_private_machines),
        specializations: Vec::new(),
        machines: extra_root_machines,
        policy_machines,
        machine_sources,
        boundary_sources,
        specialized_boundary_operands,
        native_callbacks,
        specialized_boundary_methods: context.specialized_boundary_methods.clone(),
    };
    let frozen_tail_commit = pending_tail_plan.take().and_then(|pending| {
        let (pre_id, added_id) = captured_tail_identities.take()?;
        let snapshot = matched_prelude_declarations?;
        if captured_tail_names.len()
            != (pending.last_machine_id.get() - pending.first_machine_id.get() + 1) as usize
        {
            return None;
        }
        Some((
            snapshot,
            pending,
            captured_tail_names,
            captured_tail_calls,
            pre_id,
            added_id,
        ))
    });
    attach_prepared_providers_with_tail(
        entry,
        &mut elaboration,
        prepared_provider_selections,
        &conformance_members,
        &context.lowered_requirements,
        target.native_services,
        &roots,
        sources,
        prelude_reuse.finished_storage,
        frozen_tail_hit
            .as_ref()
            .map(|tail| tail.elaboration.as_ref()),
        frozen_tail_commit,
    )?;
    wasm_providers::attach(
        &mut elaboration,
        prepared_provider_selections,
        &wasm_members,
    )
    .map_err(|reason| refuse(entry, Construct::Machine, Unserved::Declaration(reason)))?;
    queue_native_callback_conformances(
        entry,
        &mut elaboration,
        &context,
        &roots.native_callbacks,
        &conformance_members,
        sources,
    )?;
    // The callback template commits to the final contract, including the write frame inferred during storage planning.
    attach_static_callback_conformance_questions(&callback_plans, &context, &mut elaboration);
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    attach_side_table_closed_reach_applications(
        callback_plans,
        &context,
        &mut elaboration.module,
        &mut identities,
    )?;
    attach_boundary_slot_specialization_identities(
        &context,
        &mut elaboration.module,
        &mut identities,
    );
    elaboration.module.identities = identities.build();
    elaboration.private_helpers = roots
        .private_helpers
        .iter()
        .copied()
        .filter(|machine| *machine != entry || input.entry_specialization.is_none())
        .collect();
    roots.specializations = context.spec_to_machine;
    if publication == terminal_codec::TerminalPublication::Invocation
        && let Some(files) = sources
    {
        populate_side_table_proof_scope(
            &mut elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
            Some((&roots, files)),
        );
    }
    Ok((
        elaboration,
        collected_calls,
        scratch_stats,
        roots,
        context.lowered_requirements,
    ))
}

/// Boundary facts are fixed. Resolve direct edges once and propagate the two
/// independent sets to their least fixed points, preserving authored limits.
pub(in crate::side_table_lowering) fn propagate_boundary_services(
    module: &mut terminal_psi::TerminalModule,
    updated_reach: bool,
    derived_invokes: &arena::IdSet<MachineId>,
) {
    fn merge(
        target: &mut Vec<semantic_vocabulary::ServiceId>,
        source: &[semantic_vocabulary::ServiceId],
    ) -> bool {
        if source.iter().all(|service| target.contains(service)) {
            return false;
        }
        target.extend_from_slice(source);
        target.sort_unstable();
        target.dedup();
        true
    }
    let mut edges = Vec::new();
    for slot in 0..module.machines.len() {
        let machine = &module.machines[slot];
        let reach = updated_reach && machine.declared_service_reach.is_none();
        let invokes = derived_invokes.contains(machine.id);
        if !reach && !invokes {
            continue;
        }
        let mut services = Vec::new();
        let mut entries = Vec::new();
        let mut record = |callee| {
            if let Some(target) = module.machine_position(callee)
                && slot != target
            {
                edges.push((slot, target, reach, invokes));
            }
        };
        for block in &machine.blocks {
            for operation in &block.operations {
                if let Some(callee) = operation.kind.direct_callee() {
                    record(callee);
                } else if let terminal_psi::OperationKind::BoundaryCall { boundary, .. } =
                    &operation.kind
                    && let Some(row) = module.boundary_machine(*boundary)
                {
                    if reach {
                        services.extend_from_slice(&row.published_service_ceiling);
                    }
                    if invokes {
                        entries.extend_from_slice(&row.published_synchronous_entries);
                    }
                }
            }
            if let terminal_psi::Terminator::InvokeNoNormal { callee, .. } = &block.terminator {
                record(*callee);
            } else if reach
                && let terminal_psi::Terminator::ExternalCompletion { boundary, .. } =
                    &block.terminator
                && let Some(row) = module.boundary_machine(*boundary)
            {
                // External completion has no synchronous return.
                services.extend_from_slice(&row.published_service_ceiling);
            }
        }
        let machine = &mut module.machines[slot];
        merge(&mut machine.published_service_ceiling, &services);
        merge(&mut machine.published_synchronous_entries, &entries);
    }
    loop {
        let mut changed = false;
        for &(slot, target, reach, invokes) in &edges {
            let [caller, callee] = module
                .machines
                .get_disjoint_mut([slot, target])
                .expect("distinct slots in the fixed machine catalog");
            if reach {
                changed |= merge(
                    &mut caller.published_service_ceiling,
                    &callee.published_service_ceiling,
                );
            }
            if invokes {
                changed |= merge(
                    &mut caller.published_synchronous_entries,
                    &callee.published_synchronous_entries,
                );
            }
        }
        if !changed {
            break;
        }
    }
}

pub(in crate::side_table_lowering) fn queue_native_callback_conformances(
    entry: MachineId,
    elaboration: &mut Elaboration,
    context: &context::SideTableContext<'_>,
    callbacks: &[context::LoweredNativeCallback],
    conformance_members: &[SideTableLoweredConformanceMember],
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
) -> Checked<()> {
    if callbacks.is_empty() {
        return Ok(());
    }
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    for callback in callbacks {
        let boundary_id = callback.inbound_boundary;
        let Some(boundary) = elaboration.module.boundary_machine(boundary_id) else {
            continue;
        };
        let member_info = conformance_members
            .iter()
            .find(|member| member.machine_id == callback.body_machine);
        let (conformance_symbol_id, provider_name, package): (
            u32,
            String,
            Option<semantic_vocabulary::PackageKeyIdentity>,
        ) = if let Some(member) = member_info {
            let conformance_name = context
                .item_for_symbol(member.conformance_symbol_id)
                .and_then(|handle| match context.syntax.items.item(handle) {
                    syntax_trees::item::Item::Conformance(conformance) => conformance
                        .alias
                        .as_ref()
                        .map(|alias| alias.as_str(context.syntax).to_owned()),
                    _ => None,
                })
                .unwrap_or_else(|| format!("{}Provider", callback.inbound_owner_name));
            let package = context
                .item_for_symbol(member.conformance_symbol_id)
                .and_then(|handle| match context.syntax.items.item(handle) {
                    syntax_trees::item::Item::Conformance(conformance) => {
                        let source_id = conformance
                            .alias
                            .as_ref()
                            .unwrap_or(&conformance.trait_name)
                            .source_span()
                            .source_id;
                        sources
                            .and_then(|map| map.get(source_id))
                            .and_then(|file| file.package_identity)
                    }
                    _ => None,
                });
            (member.conformance_symbol_id, conformance_name, package)
        } else {
            (
                callback.body_machine.get() as u32,
                format!("{}Provider", callback.inbound_owner_name),
                None,
            )
        };
        let provider_declaration = identities.intern(&provider_name);
        let already_queued = elaboration.static_conformances.iter().any(|question| {
            question.implementation
                == terminal_check_tables::contracts::StaticImplementation::Machine(
                    callback.body_machine,
                )
                && question
                    .provider
                    .as_ref()
                    .is_some_and(|provider| provider.boundary == boundary_id)
        });
        if already_queued {
            continue;
        }
        let scalar_parameters: Vec<terminal_psi::ValueDeclaration> = boundary
            .scalar_parameters
            .iter()
            .enumerate()
            .map(|(index, &scalar_type)| terminal_psi::ValueDeclaration {
                id: semantic_vocabulary::ValueId::new((index as u64) + 1)
                    .expect("nonzero value id"),
                scalar_type,
                qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
            })
            .collect();
        let result = match &boundary.result {
            terminal_psi::BoundaryMachineResult::Unit => terminal_psi::TerminalMachineResult::Unit,
            terminal_psi::BoundaryMachineResult::Scalar(qualified_scalar) => {
                terminal_psi::TerminalMachineResult::Scalar(terminal_psi::ValueDeclaration {
                    id: semantic_vocabulary::ValueId::new((scalar_parameters.len() as u64) + 1)
                        .expect("nonzero result value id"),
                    scalar_type: qualified_scalar.scalar_type,
                    qualifications: qualified_scalar.qualifications,
                })
            }
            terminal_psi::BoundaryMachineResult::Structural(structural) => {
                terminal_psi::TerminalMachineResult::Structural(
                    terminal_psi::StructuralResultDeclaration {
                        place: semantic_vocabulary::PlaceId::new(
                            (boundary.structural_parameters.len() as u64) + 1,
                        )
                        .expect("nonzero result place id"),
                        structural_type: structural.structural_type,
                        multiplicity: structural.multiplicity,
                        qualifications: structural.qualifications.clone(),
                        projected_qualifications: structural.projected_qualifications.clone(),
                        reference_sources: Vec::new(),
                    },
                )
            }
        };
        let mut ensures: Vec<terminal_psi::ContractClause> = boundary
            .scalar_ensures
            .iter()
            .enumerate()
            .map(|(index, proposition)| terminal_psi::ContractClause {
                obligation: semantic_vocabulary::ObligationId::new((index as u64) + 1)
                    .expect("nonzero obligation id"),
                proposition: proposition.clone(),
            })
            .collect();
        for guarantee in &boundary.content_guarantees {
            if let terminal_psi::BoundaryContentGuarantee::Conservation(conservation) = guarantee {
                let next_id = (ensures.len() as u64) + 1;
                ensures.push(terminal_psi::ContractClause {
                    obligation: semantic_vocabulary::ObligationId::new(next_id)
                        .expect("nonzero obligation id"),
                    proposition: semantic_vocabulary::Proposition::ContentConservation(
                        conservation.conservation.clone(),
                    ),
                });
            }
        }
        let proof = terminal_psi::MachineContract {
            id: semantic_vocabulary::ContractId::new(1).expect("nonzero contract id"),
            declaration: None,
            selected_application: None,
            parameters: scalar_parameters.clone(),
            parameter_order: boundary.parameter_order.clone(),
            structural_parameters: boundary.structural_parameters.clone(),
            result: result.clone(),
            result_lifetimes: None,
            entry_claims: Vec::new(),
            declared_service_reach: None,
            declared_synchronous_entries: None,
            declared_crash_routes: None,
            declared_suspension: None,
            declared_blocking: None,
            declared_must_suspend: false,
            declared_must_block: false,
            declared_must_crash: false,
            published_may_suspend: boundary
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.source.published_may_suspend),
            published_may_block: boundary
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.source.published_may_block),
            closed_reach_application: None,
            published_service_ceiling: boundary.published_service_ceiling.clone(),
            published_synchronous_entries: boundary.published_synchronous_entries.clone(),
            published_writes: None,
            termination: if boundary.unconditional_termination {
                semantic_vocabulary::Termination::Terminates
            } else {
                semantic_vocabulary::Termination::NoGuarantee
            },
            content_entry_claims: Vec::new(),
            crash_routes: boundary.crash_routes.clone(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            membership_requires: boundary.membership_requires.clone(),
            membership_ensures: boundary.membership_ensures.clone(),
            termination_premises: Vec::new(),
            requires: boundary.scalar_requires.clone(),
            source_checked_requires: Vec::new(),
            ensures,
            outcome_specific_ensures: Vec::new(),
        };
        let required = terminal_check_tables::contracts::CallableHeader {
            scalar_parameters,
            parameter_order: boundary.parameter_order.clone(),
            structural_parameters: boundary.structural_parameters.clone(),
            result,
            proof,
            crash_policy: semantic_vocabulary::CallableCrashPolicy::Closed,
        };
        let invocations = elaboration
            .module
            .execution
            .callables
            .boundary_envelope(boundary_id)
            .map(|envelope| envelope.invocations.clone())
            .unwrap_or_else(|| {
                boundary
                    .published_synchronous_entries
                    .iter()
                    .copied()
                    .map(terminal_psi::TerminalCallableInvocation::Service)
                    .collect()
            });
        let envelope = terminal_check_tables::contracts::StaticCallableEnvelope {
            service_reach: terminal_check_tables::contracts::StaticServiceCeiling::Closed(
                boundary.published_service_ceiling.clone(),
            ),
            invocations,
            suspends: boundary
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.source.published_may_suspend),
            blocks: boundary
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.source.published_may_block),
            termination: if boundary.unconditional_termination {
                terminal_psi::TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                }
            } else {
                terminal_psi::TerminalCallableTermination::NotGuaranteed
            },
        };
        let declaration_handle = symbols::SymbolHandle::from_parts(conformance_symbol_id.max(1), 1);
        let requirement_handle =
            symbols::SymbolHandle::from_parts(callback.inbound_trait_symbol.max(1), 1);
        let source_requirement = format!(
            "{}::{}",
            callback.inbound_owner_name, callback.inbound_method_name
        );
        let source_candidate = format!("{provider_name}::{}", callback.inbound_method_name);
        elaboration.static_conformances.push(
            terminal_check_tables::contracts::StaticConformanceQuestion {
                declaration: declaration_handle,
                requirement: requirement_handle,
                application: callback.inbound_owner_name.as_ref().to_owned(),
                implementation: terminal_check_tables::contracts::StaticImplementation::Machine(
                    callback.body_machine,
                ),
                captured_scalars: Vec::new(),
                required,
                envelope,
                provider: Some(terminal_check_tables::contracts::StaticProviderCandidate {
                    boundary: boundary_id,
                    declaration: terminal_psi::NominalDeclarationIdentity::new(
                        provider_declaration,
                    ),
                    provider_identity: provider_name,
                    source_requirement,
                    source_candidate,
                    package,
                }),
            },
        );
    }
    elaboration.module.identities = identities.build();
    let _ = entry;
    Ok(())
}
