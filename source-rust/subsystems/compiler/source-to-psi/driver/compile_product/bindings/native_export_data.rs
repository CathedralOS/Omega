//! Materialize exported immutable `CLayout`/`LayoutStorage` constants,
//! validate `PrivateCallbackSlot` bindings (`Build::bind` and
//! `Build::select_provider`), enforce foreign-entry crash/suspension rules,
//! and synthesize the unexported anchor machine for pure-data shared libraries.

use application_identity::callback_declarations::PrivateCallbackSlotSelection;
use application_identity::const_value::{DecodedCanonicalConstValue, decode_declaration_value};
use checked_program_to_psi::AcceptedTerminalSource;
use diagnostics::{Diagnostic, DriverRefusalKind};
use language_core::core_vocabulary::CoreVocabulary;
use layout_plans::{
    IntegerInterpretation, LayoutPlacementReport, LayoutTargetFacts, StorageGeometry,
};
use lowered_source_publication::source_roster::{
    PreparedExportedDataObject, PreparedExportedDataRelocation,
};
use numeric_literals::FloatFormat;
use provider_choice_inputs::{ProviderSelection, ProviderSelectionSubject};
use semantic_vocabulary::CrashCause;
use semantic_vocabulary::source_selections::ProductTarget;
use source_text::SourceSpan;
use symbols::SymbolHandle;
use typed_trees::TypedTrees;
use typed_trees::source_state::data::DataMember;
use typed_trees::source_state::expression::StaticMachineArgument;
use typed_trees::source_state::types::{PrimitiveType, TypeReferenceHandle, TypeReferenceNode};

use super::super::entries::source_targets::SourceTarget;
use super::super::policy::declaration_lookup::ProductScope;
use crate::declaration_selection::{ProductEntryBinding, RootBindingSelection};

pub(crate) const DATA_ONLY_ANCHOR_NAME: &str = "@foreign-shared-library-data-anchor";

#[derive(Debug, Clone)]
pub(crate) struct AdmittedNativeExportConstant {
    pub symbol: SymbolHandle,
    pub declaration_path: String,
    pub target: ProductTarget,
    pub source_span: SourceSpan,
}

#[derive(Debug, Clone)]
pub(crate) struct PrivateCallbackSlotBinding {
    pub slot_path: String,
    pub slot_symbol: SymbolHandle,
    pub slot_selection: PrivateCallbackSlotSelection,
    pub implementation_path: String,
    pub implementation_symbol: SymbolHandle,
    pub source_span: SourceSpan,
}

/// Validate that a resolved `const` declaration is an unrestricted, closed
/// `CLayout<T>` or `LayoutStorage<T, Policy>` record eligible for foreign
/// shared-library data export.
pub(crate) fn validate_exported_data_const(
    typed: &TypedTrees,
    symbol: SymbolHandle,
    path: &str,
    source_span: SourceSpan,
) -> Result<(), Diagnostic> {
    let refuse = |message: String| {
        Diagnostic::error(message)
            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
            .with_source_span(source_span)
    };
    let declaration = typed.const_declaration_by_symbol(symbol).ok_or_else(|| {
        refuse(format!(
            "native data export `{path}` lost its constant declaration"
        ))
    })?;
    let carrier = declaration.declared_type;
    if !typed.type_reference_table.contains_type_reference(carrier)
        || typed.stored_value_multiplicity(carrier) != language_core::Multiplicity::Unrestricted
    {
        return Err(refuse(format!(
            "native data export `{path}` must have an unrestricted immutable storage carrier"
        )));
    }
    let underlying = typed.unwrapped_type_reference(carrier).ok_or_else(|| {
        refuse(format!(
            "native data export `{path}` has no resolved carrier type"
        ))
    })?;
    let Some(storage) = typed.layout_storage_arguments(underlying) else {
        return Err(refuse(format!(
            "native data export `{path}` must have an immutable `CLayout`/`LayoutStorage` type, got `{}`",
            typed.display_type_reference(carrier)
        )));
    };
    let Some(data) = typed.closed_data_definition(storage.semantic_type) else {
        return Err(refuse(format!(
            "native data export `{path}` requires a closed record semantic type"
        )));
    };
    if !data.type_parameters.is_empty() {
        return Err(refuse(format!(
            "native data export `{path}` cannot export an open generic layout record"
        )));
    }
    Ok(())
}

/// Whether `slot` names a target `ProgramEntry` root slot rather than a
/// `PrivateCallbackSlot` declaration.
pub(crate) fn is_program_entry_slot(slot: &str, targets: &[SourceTarget]) -> bool {
    let Some((owner, name)) = slot.rsplit_once("::") else {
        return false;
    };
    name == "ProgramEntry"
        || targets
            .iter()
            .any(|target| target.entry.owner == owner && target.entry.slot_name == name)
}

/// Partition `Build::bind` requests into target `ProgramEntry` root bindings
/// and `PrivateCallbackSlot` bindings (permitted when the Product declares
/// foreign shared-library exports).
pub(crate) fn partition_root_and_callback_bindings(
    typed: &TypedTrees,
    requests: &[ProductEntryBinding],
    targets: &[SourceTarget],
    allow_private_callback_slots: bool,
) -> Result<(Vec<ProductEntryBinding>, Vec<PrivateCallbackSlotBinding>), Vec<Diagnostic>> {
    let mut program_entries = Vec::new();
    let mut callback_requests = Vec::new();
    for request in requests {
        if allow_private_callback_slots && !is_program_entry_slot(request.slot.as_str(), targets) {
            callback_requests.push(request);
        } else {
            program_entries.push(request.clone());
        }
    }
    if callback_requests.is_empty() {
        return Ok((program_entries, Vec::new()));
    }
    let exact_sources = source_admission::source_identity::toolchain_source_identities(
        typed.symbols.source_files(),
    )
    .map_err(|reason| {
        vec![Diagnostic::error(reason).with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)]
    })?;
    let mut bindings: Vec<PrivateCallbackSlotBinding> = Vec::with_capacity(callback_requests.len());
    let mut diagnostics = Vec::new();
    for request in callback_requests {
        match resolve_private_callback_binding(typed, request, &exact_sources) {
            Ok(binding) => {
                if let Some(existing) = bindings
                    .iter()
                    .find(|existing| existing.slot_symbol == binding.slot_symbol)
                {
                    diagnostics.push(
                        Diagnostic::error(format!(
                            "private callback slot `{}` is already bound to `{}`; it cannot also bind `{}`",
                            binding.slot_path,
                            existing.implementation_path,
                            binding.implementation_path
                        ))
                        .with_refusal_kind(DriverRefusalKind::RootBindingDuplicateSlot)
                        .with_source_span(request.source_span),
                    );
                } else {
                    bindings.push(binding);
                }
            }
            Err(diagnostic) => diagnostics.push(diagnostic),
        }
    }
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    Ok((program_entries, bindings))
}

fn resolve_private_callback_binding(
    typed: &TypedTrees,
    request: &ProductEntryBinding,
    exact_sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<PrivateCallbackSlotBinding, Diagnostic> {
    let occurrence = typed.symbols.rejoin_product_occurrence(request.source_span);
    if occurrence.span.start != occurrence.span.end
        && typed
            .symbols
            .source_map()
            .is_some_and(|sources| !sources.source_is_selected(occurrence.source_id))
    {
        return Err(Diagnostic::error(
            "private callback slot binding's build source is absent from the selected source context",
        )
        .with_refusal_kind(DriverRefusalKind::RootBindingSourceUnselected)
        .with_source_span(request.source_span));
    }

    // 1. Resolve the slot path to a visible `PrivateCallbackSlot` conformance.
    let slot_scope = ProductScope::new(typed, occurrence, &request.slot);
    let mut slot_candidates = typed
        .conformances()
        .iter()
        .filter(|conformance| typed.symbols.symbol_source_is_selected(conformance.symbol))
        .filter(|conformance| slot_scope.contains(typed, conformance.symbol, conformance.is_public))
        .collect::<Vec<_>>();
    if slot_candidates
        .iter()
        .any(|c| typed.symbols.display_path(c.symbol, "::") == slot_scope.path)
    {
        slot_candidates.retain(|c| typed.symbols.display_path(c.symbol, "::") == slot_scope.path);
    }
    let conformance = match slot_candidates.as_slice() {
        [conformance] => *conformance,
        [] => {
            return Err(Diagnostic::error(format!(
                "root binding slot `{}` is neither a target `ProgramEntry` slot nor a visible `PrivateCallbackSlot` declaration",
                request.slot
            ))
            .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
            .with_source_span(request.source_span));
        }
        _ => {
            return Err(Diagnostic::error(format!(
                "private callback slot `{}` is ambiguous within this Product",
                request.slot
            ))
            .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
            .with_source_span(request.source_span));
        }
    };
    if typed.core_vocabulary(conformance.trait_symbol) != Some(CoreVocabulary::PrivateCallbackSlot)
    {
        return Err(Diagnostic::error(format!(
            "binding slot `{}` must implement `core::layout::PrivateCallbackSlot`",
            request.slot
        ))
        .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
        .with_source_span(request.source_span));
    }
    let slot_symbol = conformance.symbol;
    let slot_selection = typed
        .private_callback_slot_selection(
            &StaticMachineArgument {
                symbol: slot_symbol,
                ..Default::default()
            },
            slot_symbol,
            exact_sources,
        )
        .map_err(|reason| {
            Diagnostic::error(format!(
                "private callback slot `{}` is invalid: {reason}",
                request.slot
            ))
            .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
            .with_source_span(request.source_span)
        })?;

    // 2. Resolve the callback implementation path to a visible Product machine.
    let (implementation_path, implementation_symbol) = match &request.implementation {
        RootBindingSelection::Described(described) => {
            let selected = crate::source_symbols::rejoin_declaration(
                &described.declaration,
                &typed.symbols,
                typed.machines().iter().filter_map(|machine| {
                    typed
                        .symbols
                        .symbol_source_is_selected(machine.symbol)
                        .then_some(machine.symbol)
                }),
            )
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::RootBindingTargetNotFound)
                    .with_source_span(request.source_span)
            })?;
            (described.machine_name.clone(), selected)
        }
        RootBindingSelection::AuthoredPath(implementation) => {
            let impl_scope = ProductScope::new(typed, occurrence, implementation);
            let mut candidates = typed
                .machines()
                .iter()
                .filter(|machine| typed.symbols.symbol_source_is_selected(machine.symbol))
                .filter(|machine| impl_scope.contains(typed, machine.symbol, machine.is_public))
                .collect::<Vec<_>>();
            if candidates
                .iter()
                .any(|m| typed.symbols.display_path(m.symbol, "::") == impl_scope.path)
            {
                candidates
                    .retain(|m| typed.symbols.display_path(m.symbol, "::") == impl_scope.path);
            }
            match candidates.as_slice() {
                [machine] => (implementation.clone(), machine.symbol),
                [] => {
                    return Err(Diagnostic::error(format!(
                        "private callback slot `{}` names unknown callback machine `{implementation}`",
                        request.slot
                    ))
                    .with_refusal_kind(DriverRefusalKind::RootBindingTargetNotFound)
                    .with_source_span(request.source_span));
                }
                _ => {
                    return Err(Diagnostic::error(format!(
                        "private callback binding `{implementation}` is ambiguous within this Product"
                    ))
                    .with_refusal_kind(DriverRefusalKind::RootBindingTargetAmbiguous)
                    .with_source_span(request.source_span));
                }
            }
        }
    };

    // 3. Enforce nominal requirement satisfaction (structural coincidence is
    //    rejected per wiki/spec/build/private_callbacks.md).
    let machine = typed
        .machine_by_symbol(implementation_symbol)
        .ok_or_else(|| {
            Diagnostic::error(format!(
                "private callback `{implementation_path}` lost its machine declaration"
            ))
            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
            .with_source_span(request.source_span)
        })?;
    if !machine.type_parameters.is_empty() || !machine.lifetime_parameters.is_empty() {
        return Err(Diagnostic::error(format!(
            "private callback `{implementation_path}` bound to `{}` must be a closed non-generic machine",
            request.slot
        ))
        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
        .with_source_span(request.source_span));
    }
    let mut satisfied_identities = Vec::new();
    let mut matches_required = false;
    for edge in typed.machine_trait_conformances(machine) {
        if let Some(typed_trees::source_state::machine::SatisfiedDeclaration::Trait {
            definition,
            requirement,
        }) =
            typed_trees::source_state::machine::resolve_satisfied_declaration(typed, machine, edge)
        {
            let identity = typed.trait_requirement_callable_identity_text(definition, requirement);
            if definition.is_boundary && identity == slot_selection.requirement_identity {
                matches_required = true;
                break;
            }
            satisfied_identities.push(identity);
        }
    }
    if !matches_required
        && let Some((_, row)) = typed.owned_conformance_realization(implementation_symbol)
        && let Some((definition, requirement)) = typed.trait_machine_signature(row.requirement)
    {
        let identity = typed.trait_requirement_callable_identity_text(definition, requirement);
        if definition.is_boundary && identity == slot_selection.requirement_identity {
            matches_required = true;
        } else {
            satisfied_identities.push(identity);
        }
    }
    if !matches_required {
        let message = if satisfied_identities.is_empty() {
            format!(
                "callback `{implementation_path}` bound to private callback slot `{}` must explicitly declare `satisfies` for requirement `{}` (structural signature coincidence is not accepted)",
                request.slot, slot_selection.requirement_identity
            )
        } else {
            format!(
                "callback `{implementation_path}` satisfies `{}`, but private callback slot `{}` requires `{}`",
                satisfied_identities.join("`, `"),
                request.slot,
                slot_selection.requirement_identity
            )
        };
        return Err(Diagnostic::error(message)
            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
            .with_source_span(request.source_span));
    }

    Ok(PrivateCallbackSlotBinding {
        slot_path: request.slot.clone(),
        slot_symbol,
        slot_selection,
        implementation_path,
        implementation_symbol,
        source_span: request.source_span,
    })
}

/// Pure-data shared libraries export only immutable `CLayout`/`LayoutStorage`
/// constants and may have zero exported machines or callbacks (including when
/// constants are pure record literals with no `evaluation_entry` machine).
/// Synthesize one internal unexported unit anchor machine so the single native
/// pipeline still lowers and emits a valid non-empty `.text` section without
/// ever exporting the anchor.
pub(crate) fn ensure_data_only_shared_library_anchor(
    typed: &mut TypedTrees,
    export_machines_empty: bool,
    export_constants: &[AdmittedNativeExportConstant],
    callback_bindings: &[PrivateCallbackSlotBinding],
) -> Option<SymbolHandle> {
    if !export_machines_empty || export_constants.is_empty() || !callback_bindings.is_empty() {
        return None;
    }
    let origin = export_constants.first()?.symbol;
    let symbol = typed.symbols.insert_generated_root_from(
        origin,
        symbols::SymbolKind::Machine,
        DATA_ONLY_ANCHOR_NAME,
    );
    let state_symbol = typed
        .symbols
        .insert_generated_children(
            symbol,
            [(symbols::SymbolKind::State, DATA_ONLY_ANCHOR_NAME)],
        )
        .start();
    let mut machine = typed_trees::source_state::machine::Machine {
        symbol,
        name: typed_trees::source_state::name::Identifier::generated(DATA_ONLY_ANCHOR_NAME),
        ..Default::default()
    };
    let state = typed_trees::source_state::state::State {
        symbol: state_symbol,
        name: machine.name.clone(),
        return_type: typed.type_reference_table.insert(TypeReferenceNode::Unit),
        ..Default::default()
    };
    typed.push_machine_state(&mut machine, state);
    typed.push_machine(machine);
    Some(symbol)
}

/// Verify after Stage 06 checking that every exported foreign function and
/// every bound private callback (whether bound via `Build::bind` or
/// `Build::select_provider`) obeys the foreign-entry contract: no unwinding
/// Omega `Trap` crash routes across foreign frames and no coroutine suspension.
pub(crate) fn validate_foreign_callable_contracts(
    typed: &TypedTrees,
    accepted: &AcceptedTerminalSource,
    export_machines: &[super::super::policy::product_policy::AdmittedNativeExportMachine],
    callback_bindings: &[PrivateCallbackSlotBinding],
    exported_data: &[PreparedExportedDataObject],
) -> Result<(), Vec<Diagnostic>> {
    let module = accepted.module();
    let mut diagnostics = Vec::new();
    let mut checked = Vec::new();

    for export in export_machines {
        if checked.contains(&export.symbol) {
            continue;
        }
        checked.push(export.symbol);
        if let Err(diagnostic) = check_foreign_callable_contract(
            accepted,
            module,
            export.symbol,
            &export.declaration_path,
            "exported foreign function",
            export.source_span,
        ) {
            diagnostics.push(diagnostic);
        }
    }

    for binding in callback_bindings {
        if checked.contains(&binding.implementation_symbol) {
            continue;
        }
        checked.push(binding.implementation_symbol);
        if let Err(diagnostic) = check_foreign_callable_contract(
            accepted,
            module,
            binding.implementation_symbol,
            &binding.implementation_path,
            "private callback",
            binding.source_span,
        ) {
            diagnostics.push(diagnostic);
        }
    }

    for object in exported_data {
        for relocation in &object.relocations {
            if checked.contains(&relocation.target_symbol) {
                continue;
            }
            checked.push(relocation.target_symbol);
            let label = typed.symbols.display_path(relocation.target_symbol, "::");
            let span = typed
                .symbols
                .symbol_provenance_source_span(relocation.target_symbol)
                .unwrap_or_default();
            if let Err(diagnostic) = check_foreign_callable_contract(
                accepted,
                module,
                relocation.target_symbol,
                &label,
                "private callback",
                span,
            ) {
                diagnostics.push(diagnostic);
            }
        }
    }

    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    Ok(())
}

fn check_foreign_callable_contract(
    accepted: &AcceptedTerminalSource,
    module: &terminal_psi::TerminalModule,
    symbol: SymbolHandle,
    label: &str,
    role: &str,
    source_span: SourceSpan,
) -> Result<(), Diagnostic> {
    let Some(machine_id) = accepted.machine_of(symbol) else {
        return Err(Diagnostic::error(format!(
            "{role} `{label}` was not lowered into the checked Terminal program"
        ))
        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
        .with_source_span(source_span));
    };
    let Some(machine) = module.machine(machine_id) else {
        return Err(Diagnostic::error(format!(
            "{role} `{label}` lost its checked Terminal machine record"
        ))
        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
        .with_source_span(source_span));
    };
    if machine
        .crash_routes
        .iter()
        .any(|bucket| bucket.cause != CrashCause::Abort)
    {
        return Err(Diagnostic::error(format!(
            "{role} `{label}` may unwind a non-abort Omega crash (`Trap`) across foreign frames; declare `crashes none` or abort-only boundary handling"
        ))
        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
        .with_source_span(source_span));
    }
    if machine.published_may_suspend {
        return Err(Diagnostic::error(format!(
            "{role} `{label}` may suspend, which is forbidden across a foreign C ABI entry"
        ))
        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
        .with_source_span(source_span));
    }
    Ok(())
}

/// Encode every exported `CLayout`/`LayoutStorage` constant into target-ordered
/// initialized data bytes and resolve each `PrivateCallbackSlot` demand to its
/// Build-bound checked callback machine (via `Build::bind` or
/// `Build::select_provider`).
pub(crate) fn materialize_exported_constants(
    program: &TypedTrees,
    exports: &[AdmittedNativeExportConstant],
    explicit_providers: &[ProviderSelection],
    callback_bindings: &[PrivateCallbackSlotBinding],
) -> Result<(Vec<PreparedExportedDataObject>, Vec<SymbolHandle>), Vec<Diagnostic>> {
    let mut objects: Vec<PreparedExportedDataObject> = Vec::with_capacity(exports.len());
    let mut callback_roots = Vec::new();
    let mut diagnostics = Vec::new();

    for export in exports {
        let target_name = export.target.canonical_name();
        if objects.iter().any(|existing| {
            existing.target == target_name && existing.declaration_path == export.declaration_path
        }) {
            continue;
        }
        match encode_exported_constant(
            program,
            export,
            explicit_providers,
            callback_bindings,
            &mut callback_roots,
        ) {
            Ok(object) => objects.push(object),
            Err(diagnostic) => diagnostics.push(diagnostic),
        }
    }

    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    objects.sort_by(|left, right| {
        left.target
            .cmp(&right.target)
            .then_with(|| left.declaration_path.cmp(&right.declaration_path))
    });
    Ok((objects, callback_roots))
}

fn encode_exported_constant(
    typed: &TypedTrees,
    export: &AdmittedNativeExportConstant,
    explicit_providers: &[ProviderSelection],
    callback_bindings: &[PrivateCallbackSlotBinding],
    callback_roots: &mut Vec<SymbolHandle>,
) -> Result<PreparedExportedDataObject, Diagnostic> {
    let target_name = export.target.canonical_name();
    let declaration_path = export.declaration_path.as_str();
    let refuse = |message: String| {
        Diagnostic::error(message)
            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
            .with_source_span(export.source_span)
    };
    validate_exported_data_const(typed, export.symbol, declaration_path, export.source_span)?;
    let declaration = typed
        .const_declaration_by_symbol(export.symbol)
        .ok_or_else(|| {
            refuse(format!(
                "native export constant `{declaration_path}` lost its typed declaration"
            ))
        })?;
    let Some(evaluated) = declaration.evaluated_value.as_ref() else {
        return Err(refuse(format!(
            "native export constant `{declaration_path}` was not evaluated for target `{target_name}`"
        )));
    };
    let Some(encoding) = evaluated.encoding() else {
        return Err(refuse(format!(
            "native export constant `{declaration_path}` has no deterministic constant encoding"
        )));
    };
    let decoded = decode_declaration_value(encoding).ok_or_else(|| {
        refuse(format!(
            "native export constant `{declaration_path}` has an unreadable canonical value"
        ))
    })?;
    let underlying = typed
        .unwrapped_type_reference(declaration.declared_type)
        .ok_or_else(|| {
            refuse(format!(
                "native export constant `{declaration_path}` lost its resolved carrier type"
            ))
        })?;
    let storage = typed.layout_storage_arguments(underlying).ok_or_else(|| {
        refuse(format!(
            "native export operand `{declaration_path}` must be a machine or an immutable `CLayout`/`LayoutStorage` constant"
        ))
    })?;
    let plan = typed
        .plan_laid_layout_for_type(storage.application)
        .ok_or_else(|| {
            refuse(format!(
                "native export constant `{declaration_path}` has no evaluated `LayoutStorage` plan for target `{target_name}`"
            ))
        })?;
    let target_layout = plan
        .target_layouts(typed)
        .iter()
        .find(|row| row.target.as_str() == target_name)
        .ok_or_else(|| {
            refuse(format!(
                "native export constant `{declaration_path}` has no `LayoutStorage` geometry for target `{target_name}`"
            ))
        })?;
    let size = target_layout
        .geometry
        .validated_layout
        .extent()
        .ok_or_else(|| {
            refuse(format!(
                "native export constant `{declaration_path}` has a dynamic layout size; exported shared-library data requires a fixed size"
            ))
        })?;
    let byte_len = usize::try_from(size.byte_size).map_err(|_| {
        refuse(format!(
            "native export constant `{declaration_path}` size overflows host address space"
        ))
    })?;
    if byte_len == 0 {
        return Err(refuse(format!(
            "native export constant `{declaration_path}` has zero size and cannot be exported as a shared-library data symbol"
        )));
    }
    let align = size.byte_alignment;
    let mut bytes = vec![0u8; byte_len];
    let mut relocations = Vec::new();
    let mut encoder = LayoutByteEncoder {
        typed,
        target: export.target,
        target_name,
        target_facts: &target_layout.target_facts,
        declaration_path,
        explicit_providers,
        callback_bindings,
        bytes: &mut bytes,
        relocations: &mut relocations,
        callback_roots,
    };
    encoder
        .encode_plan_laid_storage(0, underlying, &decoded, 0)
        .map_err(refuse)?;
    relocations.sort_by_key(|reloc| reloc.offset);
    Ok(PreparedExportedDataObject {
        target: target_name.to_owned(),
        declaration_path: declaration_path.to_owned(),
        bytes,
        align,
        relocations,
    })
}

fn resolve_private_callback_machine_from_providers(
    program: &TypedTrees,
    requirement_identity: &str,
    target: ProductTarget,
    explicit_providers: &[ProviderSelection],
) -> Result<Option<SymbolHandle>, String> {
    let mut matches = Vec::new();
    for selection in explicit_providers {
        if selection.target.is_some_and(|selected| selected != target) {
            continue;
        }
        let Some(conformance) = program
            .conformances()
            .iter()
            .find(|conformance| conformance.symbol == selection.provider_type.symbol)
        else {
            continue;
        };
        for row in &conformance.rows {
            if !row.realization_machine.is_valid() {
                continue;
            }
            let subject_matches = match &selection.subject {
                ProviderSelectionSubject::BoundaryTrait(trait_id) => {
                    row.declaring_trait == trait_id.symbol
                        || conformance.trait_symbol == trait_id.symbol
                }
                ProviderSelectionSubject::BoundaryRequirement(req_id) => {
                    row.requirement == req_id.symbol
                }
                ProviderSelectionSubject::BoundaryOperatorFamily(_) => false,
            };
            if !subject_matches {
                continue;
            }
            let Some((boundary, signature)) = program.trait_machine_signature(row.requirement)
            else {
                continue;
            };
            let candidate_identity =
                program.trait_requirement_callable_identity_text(boundary, signature);
            if candidate_identity == requirement_identity
                && !matches.contains(&row.realization_machine)
            {
                matches.push(row.realization_machine);
            }
        }
    }
    match matches.as_slice() {
        [] => Ok(None),
        [machine] => Ok(Some(*machine)),
        _ => Err(format!(
            "multiple `Build::select_provider` bindings compete for `PrivateCallbackSlot` requirement `{requirement_identity}` on target `{}`",
            target.canonical_name()
        )),
    }
}

struct LayoutByteEncoder<'a> {
    typed: &'a TypedTrees,
    target: ProductTarget,
    target_name: &'a str,
    target_facts: &'a LayoutTargetFacts,
    declaration_path: &'a str,
    explicit_providers: &'a [ProviderSelection],
    callback_bindings: &'a [PrivateCallbackSlotBinding],
    bytes: &'a mut [u8],
    relocations: &'a mut Vec<PreparedExportedDataRelocation>,
    callback_roots: &'a mut Vec<SymbolHandle>,
}

impl LayoutByteEncoder<'_> {
    fn encode_plan_laid_storage(
        &mut self,
        base_offset: u64,
        reference: TypeReferenceHandle,
        value: &DecodedCanonicalConstValue,
        depth: usize,
    ) -> Result<(), String> {
        if depth >= layout_plans::CONVENTIONAL_RECORD_PATH_DEPTH_LIMIT {
            return Err("exported layout exceeds supported nesting depth".into());
        }
        let underlying = self
            .typed
            .unwrapped_type_reference(reference)
            .ok_or("exported layout storage lost its carrier")?;
        let storage = self
            .typed
            .layout_storage_arguments(underlying)
            .ok_or("exported storage is not a LayoutStorage application")?;
        let data = self
            .typed
            .closed_data_definition(storage.semantic_type)
            .ok_or("exported layout storage lost its semantic record")?;
        let plan = self
            .typed
            .plan_laid_layout_for_type(storage.application)
            .ok_or("exported layout storage has no evaluated plan")?;
        let geometry = plan
            .geometry_for_target(self.typed, Some(self.target_name))
            .ok_or_else(|| {
                format!(
                    "exported layout storage has no evaluated geometry for target `{}`",
                    self.target_name
                )
            })?;
        if let typed_trees::FixedStoragePlan::Tagged(sum) = &geometry.validated_layout {
            return self.encode_data(base_offset, data, value, depth, Some(sum));
        }
        let layout = geometry.validated_layout.record()?;
        let size = layout
            .size
            .ok_or("exported layout storage has no fixed extent")?;
        let DecodedCanonicalConstValue::Record { fields, .. } = value else {
            return Err("exported layout constant value is not a record".into());
        };
        let declared_fields = self
            .typed
            .data_members(data)
            .iter()
            .filter_map(|member| member.as_field())
            .filter(|field| !field.relevance.is_erased())
            .collect::<Vec<_>>();
        for entry in &layout.entries {
            let declared_field = declared_fields
                .iter()
                .copied()
                .find(|field| {
                    if let Some(identity) = entry.member_identity {
                        field.identity == Some(identity)
                    } else {
                        field.name.as_str() == entry.field
                    }
                })
                .ok_or_else(|| {
                    format!(
                        "exported layout field `{}` is missing from its semantic record",
                        entry.field
                    )
                })?;
            let (_, field_value) = fields
                .iter()
                .find(|(name, _)| name == declared_field.name.as_str())
                .ok_or_else(|| {
                    format!(
                        "exported constant omits value for field `{}`",
                        declared_field.name.as_str()
                    )
                })?;
            match entry.placement {
                LayoutPlacementReport::At { offset } => {
                    let field_offset = base_offset
                        .checked_add(offset)
                        .ok_or("exported field offset overflows")?;
                    self.encode_value(
                        field_offset,
                        declared_field.type_reference,
                        field_value,
                        depth + 1,
                    )?;
                }
                LayoutPlacementReport::IntegerAt {
                    offset,
                    stored_width,
                    interpretation,
                } => {
                    let field_offset = base_offset
                        .checked_add(offset)
                        .ok_or("exported integer field offset overflows")?;
                    self.write_integer_at(field_offset, stored_width, interpretation, field_value)?;
                }
                LayoutPlacementReport::Bits {
                    container,
                    container_width,
                    destination_lsb,
                    source_lsb,
                    width,
                } => {
                    let container_offset = base_offset
                        .checked_add(container)
                        .ok_or("exported bitfield container offset overflows")?;
                    self.write_bitfield(
                        container_offset,
                        container_width,
                        destination_lsb,
                        source_lsb,
                        width,
                        field_value,
                    )?;
                }
            }
        }

        // Resolve every PrivateCallbackSlot demand in this LayoutStorage via
        // either explicit `Build::bind(builder, Slot, callback)` or
        // `Build::select_provider::<Boundary, Provider>`.
        for demand in &geometry.private_callback_demands {
            let slot_symbol = demand.slot_application.application.declaration;
            let slot_name = self.typed.symbols.display_path(slot_symbol, "::");
            let bound_by_slot = self
                .callback_bindings
                .iter()
                .find(|binding| binding.slot_symbol == slot_symbol);
            if let Some(binding) = bound_by_slot
                && binding.slot_selection != demand.slot_application.selection
            {
                return Err(format!(
                    "bound private callback slot `{}` does not match the exact `PrivateCallbackSlot` application demanded by `{}`",
                    binding.slot_path, self.declaration_path
                ));
            }
            let bound_by_provider = resolve_private_callback_machine_from_providers(
                self.typed,
                &demand.callback_requirement_identity,
                self.target,
                self.explicit_providers,
            )?;
            let target_symbol = match (bound_by_slot, bound_by_provider) {
                (Some(binding), Some(provider_machine))
                    if binding.implementation_symbol != provider_machine =>
                {
                    return Err(format!(
                        "exported layout `{}` `PrivateCallbackSlot` `{slot_name}` has competing `Build::bind` and `Build::select_provider` callback bindings",
                        self.declaration_path
                    ));
                }
                (Some(binding), _) => binding.implementation_symbol,
                (None, Some(provider_machine)) => provider_machine,
                (None, None) => {
                    return Err(format!(
                        "exported layout `{}` requires `PrivateCallbackSlot` `{slot_name}` (requirement `{}`), which is not bound by `Build::bind` or `Build::select_provider`",
                        self.declaration_path, demand.callback_requirement_identity
                    ));
                }
            };
            let [LayoutPlacementReport::At { offset }] = demand.placements.as_slice() else {
                return Err(format!(
                    "exported layout `{}` places `PrivateCallbackSlot` `{slot_name}` with a split bit-fragment or non-pointer placement; shared-library base relocations require a single 8-byte `FieldPlan::At` pointer slot",
                    self.declaration_path
                ));
            };
            if self.target_facts.pointer_size != 8 {
                return Err(format!(
                    "exported callback relocation on target `{}` requires 64-bit pointer storage",
                    self.target_name
                ));
            }
            let end = offset
                .checked_add(8)
                .ok_or("private callback slot offset overflows")?;
            if end > size {
                return Err(format!(
                    "private callback slot `{slot_name}` at offset {offset} exceeds the {size}-byte layout"
                ));
            }
            let abs_offset = base_offset
                .checked_add(*offset)
                .ok_or("private callback relocation offset overflows")?;
            let start = usize::try_from(abs_offset)
                .map_err(|_| "private callback relocation offset exceeds host address space")?;
            let slot_bytes = self
                .bytes
                .get_mut(start..start + 8)
                .ok_or("private callback slot falls outside exported data extent")?;
            slot_bytes.fill(0);
            if !self.callback_roots.contains(&target_symbol) {
                self.callback_roots.push(target_symbol);
            }
            self.relocations.push(PreparedExportedDataRelocation {
                offset: abs_offset,
                target_symbol,
            });
        }
        Ok(())
    }

    fn encode_value(
        &mut self,
        offset: u64,
        reference: TypeReferenceHandle,
        value: &DecodedCanonicalConstValue,
        depth: usize,
    ) -> Result<(), String> {
        if depth >= layout_plans::CONVENTIONAL_RECORD_PATH_DEPTH_LIMIT {
            return Err("exported data exceeds supported nesting depth".into());
        }
        if let Some(primitive) = self.typed.primitive_type_reference(reference) {
            return self.write_primitive(offset, primitive, value);
        }
        let underlying = self
            .typed
            .unwrapped_type_reference(reference)
            .ok_or("exported field lost its carrier type")?;
        if self.typed.layout_storage_arguments(underlying).is_some() {
            return self.encode_plan_laid_storage(offset, underlying, value, depth + 1);
        }
        match self.typed.type_reference_table.type_reference(underlying) {
            TypeReferenceNode::Unit => Ok(()),
            TypeReferenceNode::FixedArray { element_type, .. } => {
                let DecodedCanonicalConstValue::Array { values, .. } = value else {
                    return Err("exported fixed-array field is not an array constant".into());
                };
                let length = self
                    .typed
                    .closed_fixed_array_length(underlying)
                    .ok_or("exported fixed-array field has no closed extent")?;
                if values.len() != length {
                    return Err(
                        "exported fixed-array constant length disagrees with its type".into(),
                    );
                }
                let element_geometry = self.value_geometry(*element_type, depth + 1)?;
                for (index, element) in values.iter().enumerate() {
                    let index_u64 =
                        u64::try_from(index).map_err(|_| "exported array index overflows u64")?;
                    let element_offset = element_geometry
                        .byte_size
                        .checked_mul(index_u64)
                        .and_then(|delta| offset.checked_add(delta))
                        .ok_or("exported array element offset overflows")?;
                    self.encode_value(element_offset, *element_type, element, depth + 1)?;
                }
                Ok(())
            }
            TypeReferenceNode::Named { .. } | TypeReferenceNode::Generic { .. } => {
                let data = self
                    .typed
                    .closed_data_definition(underlying)
                    .ok_or("exported field has no closed data definition")?;
                if data.quotient.is_some() {
                    return Err("exported field needs its selected quotient representation".into());
                }
                self.encode_data(offset, data, value, depth + 1, None)
            }
            _ => Err("exported field type has no fixed constant byte representation".into()),
        }
    }

    fn encode_data(
        &mut self,
        base_offset: u64,
        data: &typed_trees::source_state::data::DataDefinition,
        value: &DecodedCanonicalConstValue,
        depth: usize,
        tagged: Option<&layout_plans::tagged::TaggedSumLayout>,
    ) -> Result<(), String> {
        let mut common_fields = Vec::new();
        let mut variants = Vec::new();
        for member in self.typed.data_members(data) {
            match member {
                DataMember::Field(field) if !field.relevance.is_erased() => {
                    common_fields.push(field);
                }
                DataMember::Variant(variant) => {
                    variants.push(variant);
                }
                DataMember::Field(_) => {}
            }
        }
        if variants.is_empty() {
            let DecodedCanonicalConstValue::Record { fields, .. } = value else {
                return Err("exported conventional record field is not a record constant".into());
            };
            let geometries = common_fields
                .iter()
                .map(|field| self.value_geometry(field.type_reference, depth))
                .collect::<Result<Vec<_>, _>>()?;
            let (offsets, _) = layout_plans::packing::conventional_record_geometry(geometries)
                .map_err(|error| format!("conventional record geometry: {error:?}"))?;
            for (field, rel_offset) in common_fields.iter().zip(offsets) {
                let (_, field_value) = fields
                    .iter()
                    .find(|(name, _)| name == field.name.as_str())
                    .ok_or_else(|| {
                        format!("exported record omits field `{}`", field.name.as_str())
                    })?;
                let abs_offset = base_offset
                    .checked_add(rel_offset)
                    .ok_or("exported nested record field offset overflows")?;
                self.encode_value(abs_offset, field.type_reference, field_value, depth + 1)?;
            }
            Ok(())
        } else {
            let DecodedCanonicalConstValue::Variant {
                case_name, fields, ..
            } = value
            else {
                return Err("exported sum field is not a variant constant".into());
            };
            let sum_geometry = if let Some(placement) = tagged {
                if placement.common.len() != common_fields.len()
                    || placement.cases.len() != variants.len()
                {
                    return Err(
                        "exported tagged sum geometry differs from its semantic declaration".into(),
                    );
                }
                placement.sum_geometry()
            } else {
                let common_geometries = common_fields
                    .iter()
                    .map(|field| self.value_geometry(field.type_reference, depth))
                    .collect::<Result<Vec<_>, _>>()?;
                let mut case_geometries = Vec::with_capacity(variants.len());
                for variant in &variants {
                    let mut payload_geoms = Vec::new();
                    for field in self.typed.data_payload_fields(variant) {
                        if !field.relevance.is_erased() {
                            payload_geoms.push(self.value_geometry(field.type_reference, depth)?);
                        }
                    }
                    case_geometries.push(payload_geoms);
                }
                layout_plans::packing::conventional_sum_geometry(
                    StorageGeometry {
                        byte_size: self.target_facts.case_tag_size,
                        byte_alignment: self.target_facts.case_tag_alignment,
                    },
                    common_geometries,
                    case_geometries,
                )
                .map_err(|error| format!("conventional sum geometry: {error:?}"))?
            };
            let (case_index, variant) = variants
                .iter()
                .enumerate()
                .find(|(_, variant)| variant.name.as_str() == case_name)
                .ok_or_else(|| {
                    format!("exported variant `{case_name}` is absent from its sum type")
                })?;
            match sum_geometry.discriminant {
                layout_plans::SumDiscriminantEncoding::Tagged => {
                    let tag_offset = base_offset
                        .checked_add(sum_geometry.tag_byte_offset)
                        .ok_or("exported variant tag offset overflows")?;
                    self.write_unsigned(
                        tag_offset,
                        sum_geometry.tag.byte_size,
                        u128::from(
                            sum_geometry
                                .tag_for_case(case_index)
                                .ok_or("case has no represented tag")?,
                        ),
                    )?;
                }
                layout_plans::SumDiscriminantEncoding::ZeroSentinel => {
                    // Case 0 is encoded as all-zero bytes (already zero-initialized);
                    // case 1 writes its nonzero payload below.
                }
            }
            for (field, rel_offset) in common_fields.iter().zip(&sum_geometry.common_field_offsets)
            {
                let (_, field_value) = fields
                    .iter()
                    .find(|(name, _)| name == field.name.as_str())
                    .ok_or_else(|| {
                        format!(
                            "exported variant omits common field `{}`",
                            field.name.as_str()
                        )
                    })?;
                let abs_offset = base_offset
                    .checked_add(*rel_offset)
                    .ok_or("exported variant common field offset overflows")?;
                self.encode_value(abs_offset, field.type_reference, field_value, depth + 1)?;
            }
            let payload_fields = self
                .typed
                .data_payload_fields(variant)
                .iter()
                .filter(|field| !field.relevance.is_erased())
                .collect::<Vec<_>>();
            if payload_fields.len() != sum_geometry.case_field_offsets[case_index].len() {
                return Err("exported case payload differs from its selected layout".into());
            }
            for (field, rel_offset) in payload_fields
                .iter()
                .zip(&sum_geometry.case_field_offsets[case_index])
            {
                let (_, field_value) = fields
                    .iter()
                    .find(|(name, _)| name == field.name.as_str())
                    .ok_or_else(|| {
                        format!(
                            "exported variant omits payload field `{}`",
                            field.name.as_str()
                        )
                    })?;
                let abs_offset = base_offset
                    .checked_add(*rel_offset)
                    .ok_or("exported variant payload field offset overflows")?;
                self.encode_value(abs_offset, field.type_reference, field_value, depth + 1)?;
            }
            Ok(())
        }
    }

    fn value_geometry(
        &self,
        reference: TypeReferenceHandle,
        depth: usize,
    ) -> Result<StorageGeometry, String> {
        if depth >= layout_plans::CONVENTIONAL_RECORD_PATH_DEPTH_LIMIT {
            return Err("exported type exceeds supported nesting depth".into());
        }
        if let Some(primitive) = self.typed.primitive_type_reference(reference) {
            return match primitive {
                PrimitiveType::Integer(carrier) => {
                    let integer = semantic_vocabulary::ClosedIntegerType::from_fixed(carrier)
                        .ok_or("exported integer has no fixed native carrier")?;
                    layout_planning::field_integer_geometry(integer.bits()).ok_or_else(|| {
                        "exported integer has no established storage geometry".into()
                    })
                }
                PrimitiveType::UnboundedInteger(_) => Err(
                    "an unbounded mathematical integer has no fixed native storage geometry".into(),
                ),
                PrimitiveType::Bool => Ok(StorageGeometry {
                    byte_size: 1,
                    byte_alignment: 1,
                }),
                PrimitiveType::F32 => Ok(StorageGeometry {
                    byte_size: 4,
                    byte_alignment: 4,
                }),
                PrimitiveType::F64 => Ok(StorageGeometry {
                    byte_size: 8,
                    byte_alignment: 8,
                }),
                PrimitiveType::Addr => Ok(StorageGeometry {
                    byte_size: self.target_facts.pointer_size,
                    byte_alignment: self.target_facts.pointer_alignment,
                }),
                PrimitiveType::Selector => {
                    Err("a selector has no default field representation".into())
                }
            };
        }
        let underlying = self
            .typed
            .unwrapped_type_reference(reference)
            .ok_or("exported field lost its carrier type")?;
        if let Some(plan) = self.typed.plan_laid_layout_for_type(underlying) {
            return plan
                .geometry_for_target(self.typed, Some(self.target_name))
                .ok_or("nested layout is unavailable for this exact target")?
                .validated_layout
                .extent()
                .ok_or_else(|| "dynamic nested layout has no fixed extent".into());
        }
        match self.typed.type_reference_table.type_reference(underlying) {
            TypeReferenceNode::Unit => Ok(StorageGeometry {
                byte_size: 0,
                byte_alignment: 1,
            }),
            TypeReferenceNode::FixedArray { element_type, .. } => {
                let element = self.value_geometry(*element_type, depth + 1)?;
                let length = self
                    .typed
                    .closed_fixed_array_length(underlying)
                    .ok_or("exported array extent is not a known length")?;
                let count = u64::try_from(length).map_err(|_| "array extent overflows u64")?;
                Ok(StorageGeometry {
                    byte_size: element
                        .byte_size
                        .checked_mul(count)
                        .ok_or("array byte extent overflows")?,
                    byte_alignment: element.byte_alignment,
                })
            }
            TypeReferenceNode::Named { .. } | TypeReferenceNode::Generic { .. } => {
                let data = self
                    .typed
                    .closed_data_definition(underlying)
                    .ok_or("exported field has no closed data definition")?;
                let mut common = Vec::new();
                let mut cases = Vec::new();
                for member in self.typed.data_members(data) {
                    match member {
                        DataMember::Field(field) if !field.relevance.is_erased() => {
                            common.push(self.value_geometry(field.type_reference, depth + 1)?);
                        }
                        DataMember::Variant(variant) => {
                            cases.push(
                                self.typed
                                    .data_payload_fields(variant)
                                    .iter()
                                    .filter(|field| !field.relevance.is_erased())
                                    .map(|field| {
                                        self.value_geometry(field.type_reference, depth + 1)
                                    })
                                    .collect::<Result<Vec<_>, _>>()?,
                            );
                        }
                        DataMember::Field(_) => {}
                    }
                }
                if cases.is_empty() {
                    layout_plans::packing::conventional_record_geometry(common)
                        .map(|(_, geometry)| geometry)
                } else {
                    layout_plans::packing::conventional_sum_geometry(
                        StorageGeometry {
                            byte_size: self.target_facts.case_tag_size,
                            byte_alignment: self.target_facts.case_tag_alignment,
                        },
                        common,
                        cases,
                    )
                    .map(|geometry| geometry.storage)
                }
                .map_err(|error| format!("nested field geometry: {error:?}"))
            }
            _ => Err("exported field needs an established fixed representation".into()),
        }
    }

    fn write_primitive(
        &mut self,
        offset: u64,
        primitive: PrimitiveType,
        value: &DecodedCanonicalConstValue,
    ) -> Result<(), String> {
        match (primitive, value) {
            (PrimitiveType::Bool, DecodedCanonicalConstValue::Boolean(boolean)) => {
                self.write_slice(offset, &[u8::from(*boolean)])
            }
            (
                PrimitiveType::F32,
                DecodedCanonicalConstValue::Float {
                    format: FloatFormat::F32,
                    bits,
                },
            ) => {
                let word = u32::try_from(*bits).map_err(|_| "f32 bits exceed u32")?;
                let encoded = if self.target_facts.little_endian {
                    word.to_le_bytes()
                } else {
                    word.to_be_bytes()
                };
                self.write_slice(offset, &encoded)
            }
            (
                PrimitiveType::F64,
                DecodedCanonicalConstValue::Float {
                    format: FloatFormat::F64,
                    bits,
                },
            ) => {
                let encoded = if self.target_facts.little_endian {
                    bits.to_le_bytes()
                } else {
                    bits.to_be_bytes()
                };
                self.write_slice(offset, &encoded)
            }
            (PrimitiveType::Addr, DecodedCanonicalConstValue::Integer { value, .. }) => {
                let raw = value
                    .to_u128()
                    .ok_or("exported address constant is negative or exceeds u128")?;
                self.write_unsigned(offset, self.target_facts.pointer_size, raw)
            }
            (
                PrimitiveType::Integer(carrier),
                DecodedCanonicalConstValue::Integer { value, .. },
            ) => {
                let integer = semantic_vocabulary::ClosedIntegerType::from_fixed(carrier)
                    .ok_or("exported integer has no fixed native carrier")?;
                let bits = u64::from(integer.bits());
                let interpretation = if integer.sign() == semantic_vocabulary::IntegerSign::Signed {
                    IntegerInterpretation::Signed
                } else {
                    IntegerInterpretation::Unsigned
                };
                self.write_integer_value(offset, bits, interpretation, value)
            }
            _ => Err("exported primitive constant disagrees with its field type".into()),
        }
    }

    fn write_integer_at(
        &mut self,
        offset: u64,
        stored_width: u64,
        interpretation: IntegerInterpretation,
        value: &DecodedCanonicalConstValue,
    ) -> Result<(), String> {
        let DecodedCanonicalConstValue::Integer { value, .. } = value else {
            return Err("exported integer field value is not an integer constant".into());
        };
        self.write_integer_value(offset, stored_width, interpretation, value)
    }

    fn write_integer_value(
        &mut self,
        offset: u64,
        stored_width: u64,
        interpretation: IntegerInterpretation,
        value: &bignum::BigInt,
    ) -> Result<(), String> {
        if !matches!(stored_width, 8 | 16 | 32 | 64 | 128) {
            return Err(format!(
                "exported integer width {stored_width} is not byte-addressable"
            ));
        }
        let byte_width = stored_width / 8;
        match interpretation {
            IntegerInterpretation::Signed => {
                let signed = value
                    .to_i128()
                    .ok_or("exported signed integer overflows i128")?;
                if stored_width < 128 {
                    let (lo, hi) = interpretation.stored_bounds(stored_width);
                    if signed < lo || signed > hi {
                        return Err(format!(
                            "exported signed integer {signed} falls outside {stored_width}-bit range"
                        ));
                    }
                }
                self.write_unsigned(offset, byte_width, signed as u128)
            }
            IntegerInterpretation::Unsigned => {
                let unsigned = value
                    .to_u128()
                    .ok_or("exported unsigned integer is negative or overflows u128")?;
                if stored_width < 128 {
                    let max = (1u128 << stored_width) - 1;
                    if unsigned > max {
                        return Err(format!(
                            "exported unsigned integer {unsigned} falls outside {stored_width}-bit range"
                        ));
                    }
                }
                self.write_unsigned(offset, byte_width, unsigned)
            }
        }
    }

    fn write_bitfield(
        &mut self,
        container_offset: u64,
        container_width: u64,
        destination_lsb: u64,
        source_lsb: u64,
        width: u64,
        value: &DecodedCanonicalConstValue,
    ) -> Result<(), String> {
        if !matches!(container_width, 8 | 16 | 32 | 64) {
            return Err(format!(
                "exported bitfield container width {container_width} is unsupported"
            ));
        }
        let byte_width = usize::try_from(container_width / 8).expect("bounded container width");
        let raw_bits: u128 = match value {
            DecodedCanonicalConstValue::Boolean(boolean) => u128::from(*boolean),
            DecodedCanonicalConstValue::Integer { value, .. } => value
                .to_u128()
                .or_else(|| value.to_i128().map(|signed| signed as u128))
                .ok_or("exported bitfield value overflows 128-bit integer")?,
            _ => return Err("exported bitfield value must be an integer or bool".into()),
        };
        let mask: u64 = if width == 64 {
            u64::MAX
        } else if width < 64 {
            (1u64 << width) - 1
        } else {
            return Err("exported bitfield width exceeds 64 bits".into());
        };
        let extracted = ((raw_bits >> source_lsb) as u64) & mask;
        let shift = u32::try_from(destination_lsb).map_err(|_| "bitfield shift overflow")?;
        let shifted = extracted
            .checked_shl(shift)
            .ok_or("bitfield destination shift overflows")?;
        let clear_mask = mask
            .checked_shl(shift)
            .ok_or("bitfield destination mask overflows")?;
        let start = usize::try_from(container_offset)
            .map_err(|_| "bitfield container offset overflows host size")?;
        let slice = self
            .bytes
            .get_mut(start..start + byte_width)
            .ok_or("bitfield container falls outside exported data extent")?;
        let mut word_bytes = [0u8; 8];
        if self.target_facts.little_endian {
            word_bytes[..byte_width].copy_from_slice(slice);
            let existing = u64::from_le_bytes(word_bytes);
            let updated = (existing & !clear_mask) | shifted;
            slice.copy_from_slice(&updated.to_le_bytes()[..byte_width]);
        } else {
            word_bytes[8 - byte_width..].copy_from_slice(slice);
            let existing = u64::from_be_bytes(word_bytes);
            let updated = (existing & !clear_mask) | shifted;
            slice.copy_from_slice(&updated.to_be_bytes()[8 - byte_width..]);
        }
        Ok(())
    }

    fn write_unsigned(&mut self, offset: u64, byte_width: u64, value: u128) -> Result<(), String> {
        let width = usize::try_from(byte_width).map_err(|_| "byte width overflows host size")?;
        if !matches!(width, 1 | 2 | 4 | 8 | 16) {
            return Err(format!("unsupported integer byte width {width}"));
        }
        if self.target_facts.little_endian {
            let encoded = value.to_le_bytes();
            self.write_slice(offset, &encoded[..width])
        } else {
            let encoded = value.to_be_bytes();
            self.write_slice(offset, &encoded[16 - width..])
        }
    }

    fn write_slice(&mut self, offset: u64, source: &[u8]) -> Result<(), String> {
        let start = usize::try_from(offset).map_err(|_| "exported field offset overflows")?;
        let end = start
            .checked_add(source.len())
            .ok_or("exported field end offset overflows")?;
        let destination = self
            .bytes
            .get_mut(start..end)
            .ok_or("exported field extends past fixed layout size")?;
        destination.copy_from_slice(source);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bignum::BigInt;
    use numeric_literals::LandedIntegerType;

    fn int_const(value: i128) -> DecodedCanonicalConstValue {
        DecodedCanonicalConstValue::Integer {
            integer_type: LandedIntegerType::U64,
            value: BigInt::from(value),
        }
    }

    fn make_facts(little_endian: bool) -> LayoutTargetFacts {
        LayoutTargetFacts {
            profile: "test".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian,
        }
    }

    #[test]
    fn integer_at_uses_bit_width_respects_endianness_and_checks_range() {
        let typed = TypedTrees::default();
        let le_facts = make_facts(true);
        let mut bytes = [0xeeu8; 16];
        let mut relocations = Vec::new();
        let mut callback_roots = Vec::new();
        {
            let mut encoder = LayoutByteEncoder {
                typed: &typed,
                target: ProductTarget::LinuxX86_64,
                target_name: "linux_x86_64",
                target_facts: &le_facts,
                declaration_path: "TEST",
                explicit_providers: &[],
                callback_bindings: &[],
                bytes: &mut bytes,
                relocations: &mut relocations,
                callback_roots: &mut callback_roots,
            };
            // 8-bit IntegerAt writes exactly 1 byte and must not clobber adjacent bytes.
            encoder
                .write_integer_at(0, 8, IntegerInterpretation::Unsigned, &int_const(0x5a))
                .expect("8-bit unsigned IntegerAt");
            // 32-bit unsigned IntegerAt writes 4 little-endian bytes.
            encoder
                .write_integer_at(
                    4,
                    32,
                    IntegerInterpretation::Unsigned,
                    &int_const(0x1234_5678),
                )
                .expect("32-bit unsigned IntegerAt");
            // 16-bit signed negative IntegerAt writes two's-complement bytes.
            encoder
                .write_integer_at(8, 16, IntegerInterpretation::Signed, &int_const(-2))
                .expect("16-bit signed IntegerAt");
            // Out-of-range values must be refused rather than truncated.
            assert!(
                encoder
                    .write_integer_at(0, 8, IntegerInterpretation::Unsigned, &int_const(256))
                    .is_err()
            );
            assert!(
                encoder
                    .write_integer_at(0, 8, IntegerInterpretation::Signed, &int_const(-129))
                    .is_err()
            );
            // Bitfield extraction into an existing container preserves unrelated bits.
            encoder
                .write_bitfield(12, 32, 4, 0, 12, &int_const(0x0abc))
                .expect("bitfield write");
        }
        assert_eq!(bytes[0], 0x5a);
        assert_eq!(bytes[1], 0xee, "8-bit IntegerAt must not clobber byte 1");
        assert_eq!(&bytes[4..8], &0x1234_5678u32.to_le_bytes());
        assert_eq!(&bytes[8..10], &(-2i16).to_le_bytes());
        assert_eq!(
            u32::from_le_bytes(bytes[12..16].try_into().unwrap()) & 0x0000_fff0,
            0x0000_abc0
        );

        // Verify big-endian byte ordering for 32-bit IntegerAt.
        let be_facts = make_facts(false);
        let mut be_bytes = [0u8; 8];
        let mut encoder = LayoutByteEncoder {
            typed: &typed,
            target: ProductTarget::LinuxX86_64,
            target_name: "be_test",
            target_facts: &be_facts,
            declaration_path: "TEST_BE",
            explicit_providers: &[],
            callback_bindings: &[],
            bytes: &mut be_bytes,
            relocations: &mut relocations,
            callback_roots: &mut callback_roots,
        };
        encoder
            .write_integer_at(
                0,
                32,
                IntegerInterpretation::Unsigned,
                &int_const(0x1122_3344),
            )
            .expect("big-endian 32-bit IntegerAt");
        assert_eq!(&be_bytes[0..4], &[0x11, 0x22, 0x33, 0x44]);
    }
}
