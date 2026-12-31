// Core side-table lowering driver and post-emission publication orchestration.
//
// Directory map:
// - `roots_lowering.rs`: entry point, boundary operand helpers, and Stage 05 lowering driver.
// - `layouts_and_theorems.rs`: activation steps, specialized boundaries, opaque carriers, target layouts, and indexed theorems.
// - `envelopes_and_reach.rs`: checked machine declarations, operational envelopes, termination fixed-point, and transitive reach.
// - `services_and_primitives.rs`: canonical service declarations, ancestor closure, numeric/hosted primitives, and boundary service propagation.
// - `provider_roots.rs`: provider selection attachment, lowered roots assembly, and native/static callback conformances.

use super::*;

mod envelopes_and_reach;
mod layouts_and_theorems;
mod pre_extract;
mod provider_roots;
mod services_and_primitives;

pub(in crate::side_table_lowering) use services_and_primitives::propagate_boundary_services;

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
            ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) | ScalarType::Callable(_) => {
                None
            }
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
                ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) => {
                    Some(NumericResult::Boolean)
                }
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
    type_id: typed_trees::side_table::TypeId,
) -> Option<String> {
    if pool.kind(type_id)? != typed_trees::side_table::TypeKind::Bool {
        return None;
    }
    Some(application_identity::type_identity::compiler_type_identity(
        &pool.scalar_name(type_id)?,
    ))
}

pub(in crate::side_table_lowering) fn boundary_method_operands(
    pool: &typed_trees::side_table::TypePool,
    type_arguments: &[u32],
    const_overrides: &[(usize, u64)],
) -> Option<Vec<(semantic_vocabulary::CallingOperandKind, String)>> {
    use application_identity::type_identity::{
        compiler_type_identity,
        encoding::{atom, compound},
        vocabulary::{IndexForm, TypeForm},
    };
    use semantic_vocabulary::CallingOperandKind;
    use typed_trees::side_table::TypeId;

    let total = type_arguments.len().max(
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
        let ty = type_arguments.get(slot).copied().and_then(TypeId::new);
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

pub(in crate::side_table_lowering) struct SideTableLoweringContext<'a> {
    pub sources: Option<&'a source_symbol_table::source_inputs::SourceMap>,
    pub target: SideTableTarget<'a>,
    pub publication: terminal_codec::TerminalPublication,
    pub scope: EntryScope,
    pub prelude_reuse: BuildPreludeLoweringReuse<'a>,
}

#[derive(Clone, Copy, Default)]
pub(in crate::side_table_lowering) struct SideTableRootSelections<'a> {
    pub extra_root_symbols: &'a [u32],
    pub provider_conformance_symbols: &'a [(u32, bool)],
    pub calling_policy_specs: &'a [SideTableCallingPolicySpec],
    pub prepared_provider_selections: &'a [PreparedProviderSelection],
    pub closed_native_specializations: &'a [ClosedNativeSpecialization],
    pub selected_mathematical_exports:
        &'a [terminal_check_tables::mathematics::MathematicalExportSelection],
}

/// Frontend-borrow-free handoff between body extraction and canonical
/// `TerminalModule` / `CheckTables` elaboration.
///
/// Returning this value releases all borrows of `SyntaxTrees` and Stages 02–04
/// side-tables so the product driver can drop expression/statement body arenas
/// before `lower_side_table_program` allocates the lowered IR.
pub struct ExtractedSideTableBodies {
    context: context::DetachedSideTableContext,
    pre_extracted: pre_extract::PreExtractedPostElaboration,
    has_prelude_snapshot: bool,
    bodies: arena::IdTable<MachineId, crate::body::Body>,
    signatures: arena::IdTable<MachineId, crate::body::Signature>,
    declarations: Vec<PlannedDeclaration>,
    binder_crash_relaxations: arena::IdTable<MachineId, [bool; 2]>,
    record_declarations: Vec<RecordDeclarationIdentity>,
    projected_record_invocations: Vec<(
        MachineId,
        Checked<Vec<terminal_psi::TerminalCallableInvocation>>,
    )>,
    written_callback_binders: Vec<(MachineId, std::sync::Arc<[u32]>)>,
    names: terminal_check_tables::CheckingRows<MachineId, crate::MachineNames>,
    domains: Vec<access::IssuedDomain>,
    mathematics: MathematicalSignature,
    wasm_members: Vec<wasm_providers::Member>,
    collected_calls: Vec<SideTableCallSite>,
    scratch_stats: SideTableScratchStats,
    program_entry_present: bool,
    entry: MachineId,
    publication: terminal_codec::TerminalPublication,
    frozen_tail_hit: Option<std::sync::Arc<prelude_declarations::FrozenPreludeTail>>,
    pending_tail_plan: Option<prelude_declarations::PendingTailPlanRecord>,
    captured_tail_names: Vec<crate::MachineNames>,
    captured_tail_calls: Vec<SideTableCallSite>,
}

impl ExtractedSideTableBodies {
    pub fn service_for_symbol(
        &self,
        symbol: symbol_resolved_trees::side_table::SymbolId,
    ) -> Option<semantic_vocabulary::ServiceId> {
        if let Some((_, service_id)) = self
            .context
            .service_aliases
            .iter()
            .find(|(alias, _)| *alias == symbol)
        {
            return Some(*service_id);
        }
        let index = self.context.service_keys.iter().position(|key| match key {
            context::ServiceKey::Declaration(owner) | context::ServiceKey::Applied(owner, _) => {
                *owner == symbol
            }
            context::ServiceKey::Unresolved(_) | context::ServiceKey::Intrinsic(_) => false,
        })?;
        semantic_vocabulary::ServiceId::new(index as u64 + 1)
    }

    pub fn service_owners(&self) -> Vec<Option<symbol_resolved_trees::side_table::SymbolId>> {
        self.context
            .service_keys
            .iter()
            .map(|key| match key {
                context::ServiceKey::Declaration(owner)
                | context::ServiceKey::Applied(owner, _) => Some(*owner),
                context::ServiceKey::Unresolved(_) | context::ServiceKey::Intrinsic(_) => None,
            })
            .collect()
    }

    pub fn machine_for_symbol(&self, symbol_id: u32) -> Option<MachineId> {
        let mut targets = self
            .pre_extracted
            .provider_roots
            .extra_root_machines
            .iter()
            .filter_map(|&(symbol, machine_id)| (symbol == symbol_id).then_some(machine_id));
        let selected = targets.next()?;
        targets.all(|other| other == selected).then_some(selected)
    }
}

pub(in crate::side_table_lowering) fn extract_side_table_bodies_internal(
    input: SideTableLoweringInput<'_>,
    lowering_context: SideTableLoweringContext<'_>,
    selections: SideTableRootSelections<'_>,
    collect_mathematics: bool,
) -> Checked<ExtractedSideTableBodies> {
    let mut mathematics = MathematicalSignature::default();
    let SideTableLoweringContext {
        sources,
        target,
        publication,
        scope,
        prelude_reuse,
    } = lowering_context;
    let SideTableRootSelections {
        extra_root_symbols,
        provider_conformance_symbols,
        calling_policy_specs,
        prepared_provider_selections,
        closed_native_specializations,
        selected_mathematical_exports,
    } = selections;
    let entry_fallback = MachineId::new(1).expect("entry machine id");

    // Fail closed if any upstream stage recorded a refusal.
    if !input.resolved.is_ok() {
        return Err(
            Unserved::Declaration("upstream Stage 02 ResolvedSideTable contains refusals")
                .at_machine(entry_fallback),
        );
    }
    if !input.typed.is_ok() {
        return Err(
            Unserved::Typing("upstream Stage 03 TypedSideTable contains refusals")
                .at_machine(entry_fallback),
        );
    }
    if !input.prepared.is_ok() {
        return Err(
            Unserved::Declaration("upstream Stage 04 PreparedSideTable contains refusals")
                .at_machine(entry_fallback),
        );
    }

    let matched_prelude_declarations = prelude_reuse.declarations.filter(|snapshot| {
        snapshot.matches_appended_prefix(input.syntax, input.dense_index, input.resolved)
    });
    let owned_defaults = if matched_prelude_declarations.is_some() {
        Vec::new()
    } else {
        self::context::trait_defaults(input.syntax, input.dense_index, input.resolved, input.typed)
    };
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
    let (mut signatures, tail_plan_outcome) = declarations::lower_declarations_and_signatures(
        &mut context,
        declarations::DeclarationLoweringOptions {
            entry_specialization: input.entry_specialization,
            extra_root_symbols,
            provider_conformance_symbols,
            calling_policy_specs,
            closed_native_specializations,
            seed_primary_file: matches!(scope, EntryScope::PrimaryFile),
            seed_core_runtime: matches!(scope, EntryScope::StdlibInventory),
            prelude_snapshot: matched_prelude_declarations,
            allow_frozen_tail,
        },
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
            || !selected_mathematical_exports.is_empty()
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
        return Err(
            Unserved::Machine("no machines available to lower from side-tables")
                .at_machine(entry_fallback),
        );
    }

    let program_entry = if let Some(entry_spec) = input.entry_specialization {
        Some(context.machine_for_spec(entry_spec).ok_or_else(|| {
            Unserved::Machine("requested entry specialization was not lowered")
                .at_machine(entry_fallback)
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
            return Err(
                Unserved::Machine("no free machine available as a program entry")
                    .at_machine(entry_fallback),
            );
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
    if let Some(table) = names.get_mut_if_unique() {
        for wave in table.values_mut().chunks_mut(crate::MACHINE_WAVE) {
            crate::MachineNames::pack_wave(wave);
        }
    }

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
            machine: Box::from(name),
            state: Box::from("initializer"),
            declared: Some(constant.name.source_span()),
            ..Default::default()
        });
        if let Some(slot) = context.layout_observations.get_mut(obs_index) {
            *slot = context::ScalarAppEntry::Evaluate(init_id);
        }
        deferred_const_declarations.push((
            init_id,
            std::sync::Arc::<str>::from(name),
            constant.name.source_span(),
        ));
    }

    let (entry, initializer_name) = if let EntryScope::Initializer(item) = scope {
        use crate::body::{Ceiling, CrashCeiling, Signature, Termination};
        let syntax_trees::item::Item::Const(constant) = input.syntax.items.item(item) else {
            return Err(Unserved::Machine("expected a constant initializer").at_machine(entry));
        };
        // A nested helper can return only one part of an aggregate. The
        // initializer's caller returns the type of the entire constant.
        let result_type = context
            .type_reference_type(constant.type_reference)
            .or_else(|| context.effective_expression_type(None, constant.value()))
            .ok_or_else(|| Unserved::Type("missing constant type").at_machine(entry))?;
        let result = context
            .lower_type_for_reference(entry, constant.type_reference, result_type, &[])?
            .ok_or_else(|| Unserved::Type("constant has no result type").at_machine(entry))?;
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
            machine: Box::from(name),
            declared: Some(constant.name.source_span()),
            ..Default::default()
        });
        (caller, Some(std::sync::Arc::<str>::from(name)))
    } else {
        (entry, None)
    };

    if !context.indexed.records.is_empty() || !context.structural_laws.is_empty() {
        if !collect_mathematics {
            return Err(Unserved::Type(
                "indexed evidence requires a compilation-wide mathematical signature",
            )
            .at_machine(entry));
        }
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
            context
                .indexed
                .append_to_signature(entry, &mut mathematics)?;
        }
    }
    // Mathematical definitions need a judgment even with no law or runtime caller.
    structural_laws::implications::append(
        &context,
        selected_mathematical_exports,
        &mut mathematics,
        entry,
        collect_mathematics,
    )?;
    if !context.structural_laws.is_empty() {
        structural_laws::append(&context, sources, &mut mathematics)?;
    }

    // Translation cliff: emit canonical Terminal Psi and drop all frontend side-tables.
    let domains = access::declarations(&mut context, &signatures, entry)?;
    if context.sources.is_some() {
        declarations::qualify_cleanup_owners(&mut context, entry)?;
    }
    access::separate_boundary_grants(&context, &domains, &mut signatures)?;
    let mut unused_domain_checks: Vec<(MachineId, std::sync::Arc<str>, source_text::SourceSpan)> =
        Vec::new();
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
        let type_parameters = input
            .syntax
            .items
            .type_parameters(domain_def.type_parameters);
        if type_parameters.len() != 1
            || !matches!(
                type_parameters[0].kind,
                syntax_trees::item::TypeParameterKind::Type
            )
        {
            continue;
        }
        let parameter_name = type_parameters[0].name.as_str(input.syntax);
        let is_carrier_generic = matches!(
            input.syntax.type_references.type_reference(domain_def.target_type),
            syntax_trees::types::TypeReferenceNode::Named(ident)
                if ident.as_str(input.syntax) == parameter_name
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
            signature.requires = std::sync::Arc::from(clauses);
            signature.crashes = crate::body::CrashCeiling::DeclaredNone;
            signature.reaches = crate::Ceiling::Authored(Vec::new());
            signature.invokes = crate::Ceiling::Authored(Vec::new());
            signature.operational.suspension = Some(false);
            signature.operational.blocking = Some(false);
            signature.termination = crate::Termination::Promised;
            let check_id = signatures.push(signature);
            bodies.push(crate::body::Body {
                assembly_target_requirement: Default::default(),
                assembly_verbatim: false,
                slots: std::sync::Arc::from([]),
                statements: std::sync::Arc::from([]),
                has_selected_call: false,
            });
            let short_name = input
                .resolved
                .item_symbol(input.dense_index, item_handle)
                .and_then(|symbol| input.resolved.domain_name(symbol.raw()))
                .unwrap_or_else(|| domain_def.name.as_str(input.syntax));
            names.push(crate::MachineNames {
                machine: Box::from(short_name),
                state: Box::from("entry"),
                declared: Some(domain_def.name.source_span()),
                ..Default::default()
            });
            unused_domain_checks.push((
                check_id,
                std::sync::Arc::<str>::from(short_name),
                domain_def.name.source_span(),
            ));
        }
    }

    let mut root_item_set: arena::FlatFnvMap<(u32, u32), ()> =
        arena::FlatFnvMap::with_capacity(context.syntax.root_item_handles().len());
    for &handle in context.syntax.root_item_handles() {
        root_item_set.insert((handle.arena_index(), handle.generation()), ());
    }
    let mut declarations = Vec::with_capacity(signatures.len());
    let declare = |member_path_scratch: &mut String,
                   plan: &context::LoweredMachinePlan|
     -> Checked<PlannedDeclaration> {
        let machine = context.machine_decl(plan.source).ok_or_else(|| {
            Unserved::Machine("planned machine has no source declaration")
                .at_machine(plan.machine_id)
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

        let member_path = match (&nominal, plan.source) {
            (
                Some(owner),
                context::MachineSource::ConformanceMember { .. } | context::MachineSource::Item(_),
            ) if machine.type_parameters.is_empty()
                && context.plan_type_args(plan).is_empty()
                && context.plan_type_arg_refs(Some(*plan)).is_empty()
                && context.plan_const_overrides(plan).is_empty() =>
            {
                use std::fmt::Write;
                member_path_scratch.clear();
                let _ = write!(
                    member_path_scratch,
                    "side_table::{}#{}",
                    owner.identity(Some(state)),
                    machine.name.source_span().span.start
                );
                Some(std::sync::Arc::from(member_path_scratch.as_str()))
            }
            (Some(owner), context::MachineSource::Item(_))
                if !machine.type_parameters.is_empty()
                    && machine.type_parameters.len() == context.plan_type_args(plan).len()
                    && context.plan_const_overrides(plan).is_empty() =>
            {
                access::scalar_application(&context, context.plan_type_args(plan)).map(
                    |arguments| {
                        use std::fmt::Write;
                        member_path_scratch.clear();
                        let _ = write!(
                            member_path_scratch,
                            "side_table::{}#{}",
                            owner.identity(Some(state)),
                            machine.name.source_span().span.start
                        );
                        std::sync::Arc::from(access::applied_path(member_path_scratch, &arguments))
                    },
                )
            }
            _ => None,
        };

        Ok(PlannedDeclaration {
            // A separately compiled provider has different local MachineIds.
            // Use the qualified declaration and source position for a concrete
            // member. Instantiations still require their specialization identity.
            member_path,
            scalar,
            origin: Some(crate::SourceOrigin::of(machine.name.source_span())),
            machine: plan.machine_id,
            name: std::sync::Arc::from(name),
            state: std::sync::Arc::from(state),
            nominal,
        })
    };
    let workers = worker_budget::current_workers();
    if workers > 1 && context.machine_plans.len() >= 256 {
        use worker_budget::prelude::*;
        // Resolve refusals only after indexed collection restores plan order.
        let results: Vec<Checked<PlannedDeclaration>> = context
            .machine_plans
            .par_iter()
            .map_init(|| String::with_capacity(128), declare)
            .collect();
        for result in results {
            declarations.push(result?);
        }
    } else {
        let mut scratch = String::with_capacity(128);
        for plan in &context.machine_plans {
            declarations.push(declare(&mut scratch, plan)?);
        }
    }
    for (init_id, name, span) in deferred_const_declarations {
        declarations.push(PlannedDeclaration {
            member_path: None,
            machine: init_id,
            origin: Some(crate::SourceOrigin::of(span)),
            name,
            state: std::sync::Arc::from("initializer"),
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
            state: std::sync::Arc::from("initializer"),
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
            state: std::sync::Arc::from("entry"),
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
    let record_declarations = collect_record_declaration_identities(&context);
    // Precompute projected record-parameter invocations before `lower_side_table_program`
    // streams and frees each `Body`'s `slots` and `statements` arenas.
    let candidates: Vec<_> = bodies
        .iter()
        .filter_map(|(machine_id, body)| {
            if !body.has_selected_call {
                return None;
            }
            let signature = signatures.get(machine_id)?;
            if !signature
                .parameters
                .iter()
                .any(|value_type| matches!(value_type, crate::ValueType::Record(..)))
            {
                return None;
            }
            Some((machine_id, signature, body))
        })
        .collect();
    let project = |(machine_id, signature, body)| {
        let mut projected = Vec::new();
        let result = crate::read::services::projected_invocations(
            machine_id,
            signature,
            body,
            &context.records,
            &context.callables,
            &mut projected,
        )
        .map(|()| projected);
        (machine_id, result)
    };
    let projected_record_invocations: Vec<(
        MachineId,
        Checked<Vec<terminal_psi::TerminalCallableInvocation>>,
    )> = if candidates.len() >= 32 && worker_budget::current_workers() > 1 {
        use worker_budget::prelude::*;
        candidates.into_par_iter().map(project).collect()
    } else {
        candidates.into_iter().map(project).collect()
    };
    let written_callback_binders =
        callbacks_and_closed_reach::pre_extract_written_callback_binders(&context);
    let pre_extracted = pre_extract::pre_extract_post_elaboration(
        &mut context,
        &signatures,
        input,
        sources,
        &selections,
        entry,
        is_declaration_product,
        publication,
    )?;
    let detached = context.into_detached();
    drop(owned_defaults);
    Ok(ExtractedSideTableBodies {
        context: detached,
        pre_extracted,
        has_prelude_snapshot: matched_prelude_declarations.is_some(),
        bodies,
        signatures,
        declarations,
        binder_crash_relaxations,
        record_declarations,
        projected_record_invocations,
        written_callback_binders,
        names,
        domains,
        mathematics,
        wasm_members,
        collected_calls,
        scratch_stats,
        program_entry_present: program_entry.is_some()
            || matches!(scope, EntryScope::Initializer(_)),
        entry,
        publication,
        frozen_tail_hit,
        pending_tail_plan,
        captured_tail_names,
        captured_tail_calls,
    })
}

pub(in crate::side_table_lowering) fn finish_extracted_side_table_bodies_internal(
    extracted: ExtractedSideTableBodies,
    lowering_context: SideTableLoweringContext<'_>,
    selections: SideTableRootSelections<'_>,
) -> Checked<LoweredSideTableBodies> {
    let ExtractedSideTableBodies {
        context: mut detached,
        mut pre_extracted,
        has_prelude_snapshot,
        mut bodies,
        mut signatures,
        mut declarations,
        binder_crash_relaxations,
        record_declarations,
        projected_record_invocations,
        written_callback_binders,
        names,
        domains,
        mathematics,
        wasm_members,
        collected_calls,
        scratch_stats,
        program_entry_present,
        entry,
        publication,
        frozen_tail_hit,
        pending_tail_plan,
        captured_tail_names,
        captured_tail_calls,
    } = extracted;
    let SideTableLoweringContext {
        sources,
        target,
        prelude_reuse,
        ..
    } = lowering_context;
    let SideTableRootSelections {
        prepared_provider_selections,
        ..
    } = selections;
    let mut captured_tail_identities: Option<(
        terminal_psi::TerminalIdentityTable,
        Vec<std::sync::Arc<str>>,
    )> = None;
    let mut elaboration = crate::elaboration::lower_side_table_program(
        &mut bodies,
        &mut signatures,
        crate::elaboration::SideTableProgramOptions {
            entry: program_entry_present.then_some(entry),
            declarations: &mut declarations,
            domains: &detached.scalar_applications,
            theorems: &detached.theorem_parameters,
            records: Some(&detached.records),
            binder_crash_relaxations: Some(&binder_crash_relaxations),
            callables: Some(&detached.callables),
            boundaries: Some(&detached.boundaries),
            field_openings: Some(&detached.field_openings),
            schemas: &detached.package_schemas,
            nominal: &detached.nominal,
            issued_domains: &domains,
            build_selections: &detached.build_selections,
            record_declarations: &record_declarations,
            publication,
            prelude_ledger: prelude_reuse.finished_storage,
            frozen_tail: frozen_tail_hit
                .as_ref()
                .map(|tail| tail.elaboration.as_ref()),
            capture_tail: pending_tail_plan.as_ref().map(|pending| {
                (
                    pending.first_machine_id,
                    pending.last_machine_id,
                    &mut captured_tail_identities,
                )
            }),
            ..Default::default()
        },
    )?;

    drop(bodies);
    drop(record_declarations);
    drop(declarations);
    drop(binder_crash_relaxations);
    elaboration.names = names;
    for group in detached.clause_calls.chunk_by(|a, b| a.0 == b.0) {
        let machine_id = group[0].0;
        if let Some(machine) = elaboration.module.machine(machine_id) {
            elaboration.clause_applications.push(
                terminal_check_tables::program::ClauseApplications {
                    diagnostic: machine_id,
                    inputs: machine.parameters.clone(),
                    places: machine.structural_parameters.clone(),
                    result: machine.result.clone(),
                    calls: group.iter().map(|(_, call)| call.clone()).collect(),
                },
            );
        }
    }

    let activation_steps = layouts_and_theorems::publish_layouts_and_theorems(
        &mut detached,
        &mut pre_extracted,
        entry,
        publication,
        &mut elaboration,
    )?;
    let identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let (machine_envelopes, callback_plans) = envelopes_and_reach::publish_envelopes_and_reach(
        &detached,
        &mut pre_extracted,
        &projected_record_invocations,
        &written_callback_binders,
        &signatures,
        &activation_steps,
        &mut elaboration,
    )?;
    drop(projected_record_invocations);
    drop(activation_steps);
    services_and_primitives::publish_services_and_primitives(
        &detached,
        &pre_extracted,
        entry,
        &signatures,
        &domains,
        identities,
        machine_envelopes,
        &mut elaboration,
    )?;
    drop(signatures);
    drop(domains);
    provider_roots::prepare_provider_roots(
        provider_roots::ProviderRootsConfig {
            sources,
            target,
            prepared_provider_selections,
            publication,
            entry,
            has_prelude_snapshot,
            frozen_tail_hit,
        },
        detached,
        pre_extracted.provider_roots,
        pre_extracted.post_storage_sources,
        elaboration,
        mathematics,
        callback_plans,
        wasm_members,
        collected_calls,
        scratch_stats,
        (
            pending_tail_plan,
            captured_tail_names,
            captured_tail_calls,
            captured_tail_identities,
        ),
    )
}

pub(in crate::side_table_lowering) use provider_roots::finish_provider_roots;
