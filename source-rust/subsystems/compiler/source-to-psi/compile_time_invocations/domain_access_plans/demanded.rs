//! Demand-scoped discovery of policy-governed domains whose `AccessPolicy::plan`
//! is actually needed by reachable operations (`as +D`, `is D`, governed field
//! / element / borrow / atomic / match / write / zero-init access, `LayoutStorage`
//! views, `ProofFact::Membership`, or scalar domain usage).
//!
//! Signature-only mentions of record domains and unreferenced default provider
//! bodies never trigger compile-time `AccessPolicy::plan` evaluation.

use arena::Handle;
use language_core::core_vocabulary::CoreVocabulary;
use language_core::sealed_intrinsics::SealedIntrinsic;
use symbols::SymbolHandle;

use super::policy_roots;
use crate::compile_time_invocations::FixedLayoutTargetScope;
use crate::source_state::TypedTrees;
use crate::source_state::domain::{AccessPlanJudgment, DomainDefinition, ProofFact};
use crate::source_state::expression::{
    ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern, MemberSelection,
    TableDestructurePattern, TableMatchExpression,
};
use crate::source_state::references::ComputationDependencyRows;
use crate::source_state::signature::StateParameter;
use crate::source_state::statement::{StatementNode, TableLocalData};
use crate::source_state::static_applications::{
    StaticMachineApplicationHandle, StaticMachineBindingValue,
};
use crate::source_state::types::{TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode};

#[derive(Default)]
struct FlatKeySet {
    keys: Vec<(u32, u32)>,
}

impl FlatKeySet {
    #[inline]
    fn insert(&mut self, key: (u32, u32)) -> bool {
        match self.keys.binary_search(&key) {
            Ok(_) => false,
            Err(pos) => {
                self.keys.insert(pos, key);
                true
            }
        }
    }
}

struct ExprSeenStamps {
    stamps: Vec<(u32, u32)>,
    current: u32,
}

impl ExprSeenStamps {
    fn new(capacity: usize) -> Self {
        Self {
            stamps: vec![(0, 0); capacity],
            current: 0,
        }
    }

    #[inline]
    fn reset(&mut self) {
        self.current = self.current.wrapping_add(1);
        if self.current == 0 {
            self.stamps.fill((0, 0));
            self.current = 1;
        }
    }

    #[inline]
    fn insert(&mut self, expr: ExpressionHandle) -> bool {
        let idx = expr.arena_index() as usize;
        if idx >= self.stamps.len() {
            self.stamps.resize(idx + 1, (0, 0));
        }
        let stamp = (self.current, expr.generation());
        if self.stamps[idx] == stamp {
            return false;
        }
        self.stamps[idx] = stamp;
        true
    }
}

pub(super) struct CandidateDomain {
    pub handle: Handle<DomainDefinition>,
    is_scalar: bool,
    demanded: bool,
}

fn symbol_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

fn type_key(ty: TypeReferenceHandle) -> (u32, u32) {
    (ty.arena_index(), ty.generation())
}

fn unwrap_constrained(program: &TypedTrees, mut ty: TypeReferenceHandle) -> TypeReferenceHandle {
    while ty.is_valid() {
        match program.type_reference_table.type_reference(ty) {
            TypeReferenceNode::Constrained { base_type, .. } => ty = *base_type,
            _ => break,
        }
    }
    ty
}

fn is_scalar_domain(
    program: &TypedTrees,
    type_aliases: &[(SymbolHandle, TypeReferenceHandle)],
    target_type: TypeReferenceHandle,
) -> bool {
    let mut visited = FlatKeySet::default();
    let mut pending = vec![target_type];
    while let Some(ty) = pending.pop() {
        if !ty.is_valid() {
            continue;
        }
        if !visited.insert(type_key(ty)) {
            continue;
        }

        if !type_aliases.is_empty() {
            for alias_app in program.type_reference_table.type_alias_applications(ty) {
                if let Ok(pos) = type_aliases
                    .binary_search_by_key(&symbol_key(alias_app.declaration), |(s, _)| {
                        symbol_key(*s)
                    })
                {
                    pending.push(type_aliases[pos].1);
                }
            }
        }
        match program.type_reference_table.type_reference(ty) {
            TypeReferenceNode::Constrained { base_type, .. } => pending.push(*base_type),
            TypeReferenceNode::Named { symbol, .. } => {
                if symbol.is_valid() && program.symbols.builtin_type_atom(*symbol).is_some() {
                    return true;
                }
                if !type_aliases.is_empty()
                    && let Ok(pos) = type_aliases
                        .binary_search_by_key(&symbol_key(*symbol), |(s, _)| symbol_key(*s))
                {
                    pending.push(type_aliases[pos].1);
                }
            }
            _ => {}
        }
    }
    false
}

fn is_layout_storage_type(program: &TypedTrees, base_type: TypeReferenceHandle) -> bool {
    let unwrapped = unwrap_constrained(program, base_type);
    if !unwrapped.is_valid() {
        return false;
    }
    if program.layout_storage_arguments(unwrapped).is_some() {
        return true;
    }
    match program.type_reference_table.type_reference(unwrapped) {
        TypeReferenceNode::Named { symbol, .. }
        | TypeReferenceNode::Generic {
            base_symbol: symbol,
            ..
        } => {
            symbol.is_valid()
                && program.symbols.symbols().nodes().is_valid(*symbol)
                && (program.core_layout_declaration(*symbol, SealedIntrinsic::LayoutStorageData)
                    || program.symbols.name(*symbol) == "LayoutStorage")
        }
        _ => false,
    }
}

fn is_access_vocabulary_call(program: &TypedTrees, target: SymbolHandle) -> bool {
    if !target.is_valid() || !program.symbols.symbols().nodes().is_valid(target) {
        return false;
    }
    matches!(
        program.core_vocabulary(target),
        Some(
            CoreVocabulary::AccessCustody
                | CoreVocabulary::Extent
                | CoreVocabulary::ExtentDomain(_)
                | CoreVocabulary::Run
        )
    ) || program
        .symbols
        .sealed_intrinsic(target)
        .is_some_and(|intrinsic| {
            matches!(
                intrinsic,
                SealedIntrinsic::OwnedActivation(_)
                    | SealedIntrinsic::EmptyRunRelease
                    | SealedIntrinsic::CompilerPrimitive(_)
            )
        })
}

fn is_access_vocabulary_call_or_template(program: &TypedTrees, target: SymbolHandle) -> bool {
    if is_access_vocabulary_call(program, target) {
        return true;
    }
    program
        .machine_instantiation(target)
        .ok()
        .flatten()
        .is_some_and(|inst| is_access_vocabulary_call(program, inst.template()))
}

struct DomainDemandCollector<'a> {
    program: &'a TypedTrees,
    candidates: Vec<CandidateDomain>,
    remaining_undemanded: usize,
    /// Sorted by `symbol_key(symbol)` -> index in `candidates`.
    candidate_index: Vec<(SymbolHandle, usize)>,
    /// Sorted by `symbol_key(symbol)` -> `target_type`.
    type_aliases: Vec<(SymbolHandle, TypeReferenceHandle)>,
    pending_roots: Vec<SymbolHandle>,
    /// Reusable O(1) stamp table for `scan_type_domains`: 2 slots per type
    /// (`arena_index * 2 + only_scalar`), storing `(stamp, generation)`.
    type_scan_stamps: Vec<(u32, u32)>,
    type_scan_stamp: u32,
    type_scan_pending: Vec<(TypeReferenceHandle, bool)>,
    active_return_type: TypeReferenceHandle,
    /// `(predicate_subject_symbol, data_symbol)` while scanning a `DataDefinition`'s
    /// `requires_facts`, so `self` resolves to `data_symbol` even on generic instances
    /// whose `predicate_subject_type` is `Unit`.
    active_data_subject: (SymbolHandle, SymbolHandle),
}

impl<'a> DomainDemandCollector<'a> {
    fn new(program: &'a TypedTrees) -> Self {
        let mut raw_candidates = Vec::new();
        // Walk only the live root span (`roots.domain_definitions`), not the raw
        // `RetainedArena`, which retains superseded copies of earlier package
        // merges under the same `domain.symbol`.
        for handle in program.roots.domain_definitions.handles() {
            let domain = program.domain_definitions.get(handle);
            let needs_eval = domain
                .access_policy
                .as_ref()
                .is_some_and(|policy| policy.plan == AccessPlanJudgment::Unevaluated)
                && !program.symbols.is_build_prelude_symbol(domain.symbol)
                && program.deferred_refusal(domain.symbol).is_none();
            if needs_eval {
                raw_candidates.push((handle, domain.symbol, domain.target_type));
            }
        }
        if raw_candidates.is_empty() {
            return Self {
                program,
                candidates: Vec::new(),
                remaining_undemanded: 0,
                candidate_index: Vec::new(),
                type_aliases: Vec::new(),
                pending_roots: Vec::new(),
                type_scan_stamps: Vec::new(),
                type_scan_stamp: 0,
                type_scan_pending: Vec::new(),
                active_return_type: TypeReferenceHandle::invalid(),
                active_data_subject: (SymbolHandle::invalid(), SymbolHandle::invalid()),
            };
        }

        let mut type_aliases = program
            .type_aliases()
            .iter()
            .map(|alias| (alias.symbol, alias.expansion))
            .collect::<Vec<_>>();
        if type_aliases.len() > 1 {
            type_aliases.sort_unstable_by_key(|(sym, _)| symbol_key(*sym));
        }

        let mut candidates = Vec::with_capacity(raw_candidates.len());
        let mut candidate_index = Vec::with_capacity(raw_candidates.len());
        for (handle, symbol, target_type) in raw_candidates {
            let domain_candidate_index = candidates.len();
            let is_scalar = is_scalar_domain(program, &type_aliases, target_type);
            candidates.push(CandidateDomain {
                handle,
                is_scalar,
                demanded: false,
            });
            candidate_index.push((symbol, domain_candidate_index));
        }
        if candidate_index.len() > 1 {
            candidate_index.sort_unstable_by_key(|(sym, _)| symbol_key(*sym));
        }
        let remaining_undemanded = candidates.len();
        Self {
            program,
            candidates,
            remaining_undemanded,
            candidate_index,
            type_aliases,
            pending_roots: Vec::new(),
            type_scan_stamps: vec![(0, 0); program.type_reference_table.type_reference_count() * 2],
            type_scan_stamp: 0,
            type_scan_pending: Vec::new(),
            active_return_type: TypeReferenceHandle::invalid(),
            active_data_subject: (SymbolHandle::invalid(), SymbolHandle::invalid()),
        }
    }

    fn demand_domain(&mut self, symbol: SymbolHandle) {
        if self.remaining_undemanded == 0 || !symbol.is_valid() {
            return;
        }
        let target_key = symbol_key(symbol);
        let start = self
            .candidate_index
            .partition_point(|(sym, _)| symbol_key(*sym) < target_key);
        for &(_, domain_candidate_index) in self.candidate_index[start..]
            .iter()
            .take_while(|(sym, _)| symbol_key(*sym) == target_key)
        {
            if !self.candidates[domain_candidate_index].demanded {
                self.candidates[domain_candidate_index].demanded = true;
                self.remaining_undemanded -= 1;
                let domain = self
                    .program
                    .domain_definitions
                    .get(self.candidates[domain_candidate_index].handle);
                self.pending_roots.push(domain.symbol);
                if let Some(policy) = &domain.access_policy {
                    self.pending_roots
                        .extend(policy_roots(self.program, &policy.selection));
                }
            }
        }
    }

    fn demand_proof_facts(
        &mut self,
        facts: arena::HandleSpan<ProofFact>,
        locals: &mut Vec<(SymbolHandle, TypeReferenceHandle)>,
        params: Option<arena::RootRows<'_, StateParameter>>,
        seen_exprs: &mut ExprSeenStamps,
    ) {
        if self.remaining_undemanded == 0 {
            return;
        }
        for fact in self.program.proof_facts.span_or_empty(facts) {
            if self.remaining_undemanded == 0 {
                break;
            }
            match fact {
                ProofFact::Expression(expression) => {
                    self.scan_expression(*expression, locals, params, seen_exprs);
                }
                ProofFact::Membership(membership) => {
                    self.demand_domain(membership.domain_symbol);
                    self.scan_expression(membership.value, locals, params, seen_exprs);
                }
                ProofFact::Proposition(application) => {
                    for &argument in self
                        .program
                        .expression_table
                        .expression_handles(application.arguments)
                    {
                        self.scan_expression(argument, locals, params, seen_exprs);
                    }
                }
            }
        }
    }

    /// Collect candidate domains constraining `ty`, unwrapping `Reference`,
    /// `Constrained`, and type aliases. When `only_scalar_or_layout_storage` is
    /// true, record domains in plain parameter/return/field signatures are
    /// skipped (since whole-value record passing does not require an
    /// evaluated access plan), while scalar domains and `LayoutStorage<T, L> in D`
    /// still trigger evaluation.
    fn scan_type_domains(
        &mut self,
        root_ty: TypeReferenceHandle,
        only_scalar_or_layout_storage: bool,
        unwrap_reference: bool,
    ) {
        if self.remaining_undemanded == 0 || !root_ty.is_valid() {
            return;
        }
        self.type_scan_stamp = self.type_scan_stamp.wrapping_add(1);
        if self.type_scan_stamp == 0 {
            self.type_scan_stamps.fill((0, 0));
            self.type_scan_stamp = 1;
        }
        let stamp = self.type_scan_stamp;
        self.type_scan_pending.clear();
        self.type_scan_pending
            .push((root_ty, only_scalar_or_layout_storage));
        while let Some((ty, only_scalar)) = self.type_scan_pending.pop() {
            if self.remaining_undemanded == 0 {
                break;
            }
            if !ty.is_valid() {
                continue;
            }
            let slot = (ty.arena_index() as usize) * 2 + usize::from(only_scalar);
            if slot >= self.type_scan_stamps.len() {
                self.type_scan_stamps.resize(slot + 2, (0, 0));
            }
            let key = (stamp, ty.generation());
            if self.type_scan_stamps[slot] == key {
                continue;
            }
            self.type_scan_stamps[slot] = key;

            if !self.type_aliases.is_empty() {
                for alias_app in self
                    .program
                    .type_reference_table
                    .type_alias_applications(ty)
                {
                    if let Ok(pos) = self
                        .type_aliases
                        .binary_search_by_key(&symbol_key(alias_app.declaration), |(s, _)| {
                            symbol_key(*s)
                        })
                    {
                        self.type_scan_pending
                            .push((self.type_aliases[pos].1, only_scalar));
                    }
                }
            }

            match self.program.type_reference_table.type_reference(ty) {
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => {
                    let mut layout_storage: Option<bool> = None;
                    for constraint in self.program.type_reference_table.constraints(*constraints) {
                        if let TypeConstraintNode::Domain(domain) = constraint {
                            if !only_scalar
                                || *layout_storage.get_or_insert_with(|| {
                                    is_layout_storage_type(self.program, *base_type)
                                })
                            {
                                self.demand_domain(domain.symbol);
                            } else {
                                let target_key = symbol_key(domain.symbol);
                                let start = self
                                    .candidate_index
                                    .partition_point(|(sym, _)| symbol_key(*sym) < target_key);
                                if self.candidate_index[start..]
                                    .iter()
                                    .take_while(|(sym, _)| symbol_key(*sym) == target_key)
                                    .any(|&(_, domain_candidate_index)| {
                                        self.candidates[domain_candidate_index].is_scalar
                                    })
                                {
                                    self.demand_domain(domain.symbol);
                                }
                            }
                        }
                    }
                    self.type_scan_pending.push((*base_type, only_scalar));
                }
                TypeReferenceNode::Reference { referee, .. } => {
                    if unwrap_reference {
                        self.type_scan_pending.push((*referee, only_scalar));
                    }
                }
                TypeReferenceNode::Named { symbol, .. } => {
                    if !only_scalar {
                        self.demand_domain(*symbol);
                    }
                    if symbol.is_valid()
                        && self.program.data_definition_by_symbol(*symbol).is_some()
                    {
                        self.pending_roots.push(*symbol);
                    }
                    if !self.type_aliases.is_empty()
                        && let Ok(pos) = self
                            .type_aliases
                            .binary_search_by_key(&symbol_key(*symbol), |(s, _)| symbol_key(*s))
                    {
                        self.type_scan_pending
                            .push((self.type_aliases[pos].1, only_scalar));
                    }
                }
                TypeReferenceNode::Generic {
                    base_symbol,
                    arguments,
                    ..
                } => {
                    if base_symbol.is_valid() {
                        if self
                            .program
                            .data_definition_by_symbol(*base_symbol)
                            .is_some()
                        {
                            self.pending_roots.push(*base_symbol);
                        }
                        if !self.type_aliases.is_empty()
                            && let Ok(pos) = self
                                .type_aliases
                                .binary_search_by_key(&symbol_key(*base_symbol), |(s, _)| {
                                    symbol_key(*s)
                                })
                        {
                            self.type_scan_pending
                                .push((self.type_aliases[pos].1, only_scalar));
                        }
                    }
                    if !only_scalar {
                        self.demand_domain(*base_symbol);
                        for arg in self
                            .program
                            .type_reference_table
                            .type_reference_handles(*arguments)
                        {
                            self.type_scan_pending.push((*arg, false));
                        }
                    } else if base_symbol.is_valid()
                        && self
                            .program
                            .symbols
                            .symbols()
                            .nodes()
                            .is_valid(*base_symbol)
                        && matches!(
                            self.program.core_vocabulary(*base_symbol),
                            Some(
                                CoreVocabulary::Run
                                    | CoreVocabulary::Extent
                                    | CoreVocabulary::ExtentDomain(_)
                                    | CoreVocabulary::AccessCustody
                            )
                        )
                    {
                        for arg in self
                            .program
                            .type_reference_table
                            .type_reference_handles(*arguments)
                        {
                            self.type_scan_pending.push((*arg, false));
                        }
                    }
                }
                TypeReferenceNode::FixedArray { element_type, .. }
                | TypeReferenceNode::Slice { element_type }
                    if !only_scalar =>
                {
                    self.type_scan_pending.push((*element_type, false));
                }
                _ => {}
            }
        }
    }

    /// Walks static type bindings attached to a `Run` / access-vocabulary call
    /// (both `authored_machine_application` and any `machine_instantiation`
    /// receipt) so placement index `P` domains such as
    /// `Run::initialize_zeroed::<MyRecord in ZeroedAccess, MyRecord>` are demanded.
    fn scan_call_static_bindings(
        &mut self,
        target_symbol: SymbolHandle,
        authored_application: StaticMachineApplicationHandle,
    ) {
        if authored_application.is_valid()
            && self
                .program
                .expression_table
                .static_machine_application_is_valid(authored_application)
        {
            for binding in self
                .program
                .expression_table
                .static_machine_application_bindings(authored_application)
            {
                if let StaticMachineBindingValue::Type(tr) = binding.value {
                    self.scan_type_domains(tr, false, true);
                }
            }
        }
        if target_symbol.is_valid()
            && let Ok(Some(inst)) = self.program.machine_instantiation(target_symbol)
            && inst.binding_application().is_valid()
            && self
                .program
                .expression_table
                .static_machine_application_is_valid(inst.binding_application())
        {
            for binding in self
                .program
                .expression_table
                .static_machine_application_bindings(inst.binding_application())
            {
                if let StaticMachineBindingValue::Type(tr) = binding.value {
                    self.scan_type_domains(tr, false, true);
                }
            }
        }
    }

    /// Recursively demands policy-governed domains across `root_ty` and any
    /// nested `DataDefinition` / `FixedArray` / `Slice` fields checked by
    /// `Psi 05`'s `zero_needs_field_construction`.
    fn scan_zeroed_type_domains(&mut self, root_ty: TypeReferenceHandle) {
        if self.remaining_undemanded == 0 || !root_ty.is_valid() {
            return;
        }
        let mut visited_types = FlatKeySet::default();
        let mut visited_data = FlatKeySet::default();
        let mut pending = vec![root_ty];
        while let Some(ty) = pending.pop() {
            if self.remaining_undemanded == 0 {
                break;
            }
            if !ty.is_valid() {
                continue;
            }
            if !visited_types.insert(type_key(ty)) {
                continue;
            }
            self.scan_type_domains(ty, false, true);
            if !self.type_aliases.is_empty() {
                for alias_app in self
                    .program
                    .type_reference_table
                    .type_alias_applications(ty)
                {
                    if let Ok(pos) = self
                        .type_aliases
                        .binary_search_by_key(&symbol_key(alias_app.declaration), |(s, _)| {
                            symbol_key(*s)
                        })
                    {
                        pending.push(self.type_aliases[pos].1);
                    }
                }
            }
            match self.program.type_reference_table.type_reference(ty) {
                TypeReferenceNode::Constrained { base_type, .. } => pending.push(*base_type),
                TypeReferenceNode::Reference { referee, .. } => pending.push(*referee),
                TypeReferenceNode::FixedArray { element_type, .. }
                | TypeReferenceNode::Slice { element_type } => pending.push(*element_type),
                TypeReferenceNode::Named { symbol, .. }
                | TypeReferenceNode::Generic {
                    base_symbol: symbol,
                    ..
                } => {
                    if !self.type_aliases.is_empty()
                        && let Ok(pos) = self
                            .type_aliases
                            .binary_search_by_key(&symbol_key(*symbol), |(s, _)| symbol_key(*s))
                    {
                        pending.push(self.type_aliases[pos].1);
                    }
                    if let Some(data) = self.program.data_definition_by_symbol(*symbol)
                        && visited_data.insert(symbol_key(data.symbol))
                    {
                        for member in self.program.data_members(data).iter() {
                            match member {
                                crate::source_state::data::DataMember::Field(field) => {
                                    pending.push(field.type_reference);
                                }
                                crate::source_state::data::DataMember::Variant(variant) => {
                                    for field in self.program.data_payload_fields(variant).iter() {
                                        pending.push(field.type_reference);
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn resolve_data_symbol_of_type(&self, mut ty: TypeReferenceHandle) -> Option<SymbolHandle> {
        for _ in 0..16 {
            if !ty.is_valid() {
                return None;
            }
            match self.program.type_reference_table.type_reference(ty) {
                TypeReferenceNode::Constrained { base_type, .. } => ty = *base_type,
                TypeReferenceNode::Reference { referee, .. } => ty = *referee,
                TypeReferenceNode::Named { symbol, .. }
                | TypeReferenceNode::Generic {
                    base_symbol: symbol,
                    ..
                } => {
                    if !symbol.is_valid() {
                        return None;
                    }
                    if self.program.data_definition_by_symbol(*symbol).is_some() {
                        return Some(*symbol);
                    }
                    if !self.type_aliases.is_empty()
                        && let Ok(pos) = self
                            .type_aliases
                            .binary_search_by_key(&symbol_key(*symbol), |(s, _)| symbol_key(*s))
                    {
                        ty = self.type_aliases[pos].1;
                        continue;
                    }
                    return None;
                }
                _ => return None,
            }
        }
        None
    }

    fn scan_expr_type_domains(
        &mut self,
        expr: ExpressionHandle,
        locals: &[(SymbolHandle, TypeReferenceHandle)],
        params: Option<arena::RootRows<'_, StateParameter>>,
        depth: usize,
    ) -> Option<TypeReferenceHandle> {
        if !expr.is_valid() || depth > 16 {
            return None;
        }
        let constructed = self
            .program
            .expression_table
            .constructed_value_type_reference(expr);
        if constructed.is_valid() {
            self.scan_type_domains(constructed, false, true);
        }
        let required = self
            .program
            .expression_table
            .construction_required_type_reference(expr);
        if required.is_valid() {
            self.scan_type_domains(required, false, true);
        }
        match self.program.expression_table.expression(expr) {
            ExpressionNode::Name(path) => {
                let mut result_ty = None;
                if path.reserved_result_of.is_valid() {
                    if self.active_return_type.is_valid() {
                        self.scan_type_domains(self.active_return_type, false, true);
                        result_ty = Some(self.active_return_type);
                    } else if let Some(machine) = self
                        .program
                        .machine_by_symbol(path.reserved_result_of)
                        .or_else(|| self.program.machine_holding_state(path.reserved_result_of))
                    {
                        for state in self.program.machine_states(machine) {
                            self.scan_type_domains(state.return_type, false, true);
                            if result_ty.is_none() && state.return_type.is_valid() {
                                result_ty = Some(state.return_type);
                            }
                        }
                    } else if let Some((_, sig)) = self
                        .program
                        .trait_machine_signature(path.reserved_result_of)
                    {
                        self.scan_type_domains(sig.return_type, false, true);
                        result_ty = Some(sig.return_type);
                    }
                }
                let lookup_symbol = if path.members.count() > 1 && path.head_symbol.is_valid() {
                    path.head_symbol
                } else {
                    path.symbol
                };
                if lookup_symbol.is_valid() {
                    for &(sym, ty) in locals {
                        if sym == lookup_symbol {
                            self.scan_type_domains(ty, false, true);
                            result_ty = Some(ty);
                        }
                    }
                    for param in params.into_iter().flat_map(|rows| rows.iter()) {
                        if param.symbol == lookup_symbol {
                            self.scan_type_domains(param.type_reference, false, true);
                            result_ty = Some(param.type_reference);
                        }
                    }
                    if let Some(c) = self.program.const_declaration_by_symbol(lookup_symbol) {
                        self.scan_type_domains(c.declared_type, false, true);
                        result_ty = Some(c.declared_type);
                    }
                    if result_ty.is_none()
                        && self
                            .program
                            .symbols
                            .symbols()
                            .nodes()
                            .is_valid(lookup_symbol)
                    {
                        let parent = self.program.symbols.get(lookup_symbol).parent;
                        if let Some(data) = self.program.data_definition_by_symbol(parent)
                            && let Some(field) = self.program.data_field(data, lookup_symbol)
                        {
                            self.scan_type_domains(field.type_reference, false, true);
                            result_ty = Some(field.type_reference);
                        }
                    }
                }
                if path.members.count() > 1 {
                    let members = self
                        .program
                        .expression_table
                        .name_path_members(path.members);
                    let is_active_self = self.active_data_subject.1.is_valid()
                        && ((lookup_symbol.is_valid()
                            && lookup_symbol == self.active_data_subject.0)
                            || members
                                .first()
                                .is_some_and(|first| first.as_str() == "self"));
                    let mut current_owner = result_ty
                        .and_then(|ty| self.resolve_data_symbol_of_type(ty))
                        .or_else(|| is_active_self.then_some(self.active_data_subject.1));
                    for member_ident in &members[1..] {
                        let Some(owner_sym) = current_owner else {
                            break;
                        };
                        let Some(data) = self.program.data_definition_by_symbol(owner_sym) else {
                            break;
                        };
                        let field_name = member_ident.as_str();
                        let mut next_ty = None;
                        for candidate in self.program.data_members(data).iter() {
                            if let crate::source_state::data::DataMember::Field(field) = candidate
                                && field.name.as_str() == field_name
                            {
                                self.scan_type_domains(field.type_reference, false, true);
                                next_ty = Some(field.type_reference);
                                break;
                            }
                        }
                        result_ty = next_ty;
                        current_owner = next_ty.and_then(|ty| self.resolve_data_symbol_of_type(ty));
                    }
                }
                result_ty.or_else(|| constructed.is_valid().then_some(constructed))
            }
            ExpressionNode::Cast(cast) => {
                self.demand_domain(cast.semantic_domain_symbol);
                self.scan_type_domains(cast.target_type, false, true);
                self.scan_type_domains(cast.result_type, false, true);
                cast.result_type
                    .is_valid()
                    .then_some(cast.result_type)
                    .or_else(|| cast.target_type.is_valid().then_some(cast.target_type))
            }
            ExpressionNode::Member(member) => {
                let receiver_ty =
                    self.scan_expr_type_domains(member.receiver, locals, params, depth + 1);
                if let MemberSelection::Field(field_sym) = member.selection
                    && field_sym.is_valid()
                    && self.program.symbols.symbols().nodes().is_valid(field_sym)
                {
                    let parent = self.program.symbols.get(field_sym).parent;
                    if let Some(data) = self.program.data_definition_by_symbol(parent)
                        && let Some(field) = self.program.data_field(data, field_sym)
                    {
                        self.scan_type_domains(field.type_reference, false, true);
                        return Some(field.type_reference);
                    }
                }
                let owner_sym = receiver_ty
                    .and_then(|ty| self.resolve_data_symbol_of_type(ty))
                    .or_else(|| {
                        if !self.active_data_subject.1.is_valid() {
                            return None;
                        }
                        if let ExpressionNode::Name(path) =
                            self.program.expression_table.expression(member.receiver)
                            && ((path.symbol.is_valid()
                                && path.symbol == self.active_data_subject.0)
                                || self
                                    .program
                                    .expression_table
                                    .name_path_members(path.members)
                                    .first()
                                    .is_some_and(|first| first.as_str() == "self"))
                        {
                            Some(self.active_data_subject.1)
                        } else {
                            None
                        }
                    });
                if let Some(owner_sym) = owner_sym
                    && let Some(data) = self.program.data_definition_by_symbol(owner_sym)
                {
                    let field_name = member.member.as_str();
                    for candidate in self.program.data_members(data).iter() {
                        if let crate::source_state::data::DataMember::Field(field) = candidate
                            && field.name.as_str() == field_name
                        {
                            self.scan_type_domains(field.type_reference, false, true);
                            return Some(field.type_reference);
                        }
                    }
                }
                constructed.is_valid().then_some(constructed)
            }
            ExpressionNode::Indexed(indexed) => {
                let collection_ty =
                    self.scan_expr_type_domains(indexed.collection, locals, params, depth + 1);
                collection_ty.and_then(|ty| {
                    match self.program.type_reference_table.type_reference(ty) {
                        TypeReferenceNode::FixedArray { element_type, .. }
                        | TypeReferenceNode::Slice { element_type } => Some(*element_type),
                        _ => None,
                    }
                })
            }
            ExpressionNode::Borrow(borrow) => {
                self.scan_expr_type_domains(borrow.target, locals, params, depth + 1)
            }
            ExpressionNode::Call(call) => {
                if self
                    .program
                    .access_borrow_factory(call.target_symbol)
                    .is_some()
                    || is_access_vocabulary_call_or_template(self.program, call.target_symbol)
                {
                    self.scan_call_static_bindings(
                        call.target_symbol,
                        call.authored_machine_application,
                    );
                }
                if call.requirement_application.is_valid() {
                    self.scan_type_domains(call.requirement_application, false, true);
                }
                let mut result_ty = None;
                if call.target_symbol.is_valid() {
                    if let Some(machine) = self.program.machine_by_symbol(call.target_symbol) {
                        for state in self.program.machine_states(machine) {
                            self.scan_type_domains(state.return_type, false, true);
                            if result_ty.is_none() && state.return_type.is_valid() {
                                result_ty = Some(state.return_type);
                            }
                        }
                    } else if let Some((_, sig)) =
                        self.program.trait_machine_signature(call.target_symbol)
                    {
                        self.scan_type_domains(sig.return_type, false, true);
                        result_ty = Some(sig.return_type);
                    }
                }
                result_ty.or_else(|| constructed.is_valid().then_some(constructed))
            }
            ExpressionNode::StructLiteral(lit) => {
                self.scan_type_domains(lit.application_type, false, true);
                lit.application_type
                    .is_valid()
                    .then_some(lit.application_type)
                    .or_else(|| constructed.is_valid().then_some(constructed))
            }
            ExpressionNode::ZeroValue(tr) => {
                self.scan_zeroed_type_domains(*tr);
                Some(*tr)
            }
            ExpressionNode::Block(block) => {
                self.scan_expr_type_domains(block.tail, locals, params, depth + 1)
            }
            _ => constructed.is_valid().then_some(constructed),
        }
    }

    fn scan_expression(
        &mut self,
        expr: ExpressionHandle,
        locals: &mut Vec<(SymbolHandle, TypeReferenceHandle)>,
        params: Option<arena::RootRows<'_, StateParameter>>,
        seen_exprs: &mut ExprSeenStamps,
    ) {
        if self.remaining_undemanded == 0 || !expr.is_valid() {
            return;
        }
        if !seen_exprs.insert(expr) {
            return;
        }

        if let Some(resolved_cast) = self.program.expression_table.resolved_domain_cast(expr) {
            for entry in &resolved_cast.added_domains {
                self.demand_domain(entry.symbol);
            }
            for entry in &resolved_cast.removed_domains {
                self.demand_domain(entry.symbol);
            }
        }
        for test in self.program.expression_table.executable_domain_tests(expr) {
            self.demand_domain(test.domain);
        }

        let constructed = self
            .program
            .expression_table
            .constructed_value_type_reference(expr);
        if constructed.is_valid() {
            self.scan_type_domains(constructed, true, false);
        }
        let required = self
            .program
            .expression_table
            .construction_required_type_reference(expr);
        if required.is_valid() {
            self.scan_type_domains(required, true, false);
        }

        let authored = self.program.expression_table.materialization_source(expr);
        if authored.is_valid() {
            self.scan_expression(authored, locals, params, seen_exprs);
        }

        match self.program.expression_table.expression(expr) {
            ExpressionNode::Block(block) => {
                for stmt in self.program.statement_table.statements(block.statements) {
                    self.scan_statement(stmt, locals, params, seen_exprs);
                }
                self.scan_expression(block.tail, locals, params, seen_exprs);
            }
            ExpressionNode::Match(match_expr) => {
                self.scan_match_expression(match_expr, locals, params, seen_exprs);
            }
            ExpressionNode::SavedSubject(saved) => {
                let capture = self.program.expression_table.value_capture(saved.capture);
                self.scan_expression(capture.subject, locals, params, seen_exprs);
                self.scan_expression(saved.pattern_head, locals, params, seen_exprs);
            }
            ExpressionNode::ArrayLiteral(elements) => {
                for &el in self.program.expression_table.expression_handles(*elements) {
                    self.scan_expression(el, locals, params, seen_exprs);
                }
            }
            ExpressionNode::Atomic(atomic) => {
                for input in atomic.inputs() {
                    self.scan_expr_type_domains(input, locals, params, 0);
                    self.scan_expression(input, locals, params, seen_exprs);
                }
                self.scan_expr_type_domains(atomic.result, locals, params, 0);
                self.scan_expression(atomic.result, locals, params, seen_exprs);
            }
            ExpressionNode::Binary(binary) => {
                self.scan_expr_type_domains(binary.left, locals, params, 0);
                self.scan_expr_type_domains(binary.right, locals, params, 0);
                self.scan_expression(binary.left, locals, params, seen_exprs);
                self.scan_expression(binary.right, locals, params, seen_exprs);
            }
            ExpressionNode::Unary(unary) => {
                self.scan_expr_type_domains(unary.operand, locals, params, 0);
                self.scan_expression(unary.operand, locals, params, seen_exprs);
            }
            ExpressionNode::Cast(cast) => {
                self.demand_domain(cast.semantic_domain_symbol);
                self.scan_type_domains(cast.target_type, false, true);
                self.scan_type_domains(cast.result_type, false, true);
                self.scan_expression(cast.value, locals, params, seen_exprs);
            }
            ExpressionNode::Call(call) => {
                if self
                    .program
                    .access_borrow_factory(call.target_symbol)
                    .is_some()
                    || is_access_vocabulary_call_or_template(self.program, call.target_symbol)
                {
                    if call.requirement_application.is_valid() {
                        self.scan_type_domains(call.requirement_application, false, true);
                    }
                    self.scan_call_static_bindings(
                        call.target_symbol,
                        call.authored_machine_application,
                    );
                    self.scan_expr_type_domains(call.receiver, locals, params, 0);
                    for &arg in self
                        .program
                        .expression_table
                        .expression_handles(call.arguments)
                    {
                        self.scan_expr_type_domains(arg, locals, params, 0);
                    }
                }
                self.scan_expression(call.receiver, locals, params, seen_exprs);
                for &arg in self
                    .program
                    .expression_table
                    .expression_handles(call.arguments)
                {
                    self.scan_expression(arg, locals, params, seen_exprs);
                }
            }
            ExpressionNode::Indexed(indexed) => {
                self.scan_expr_type_domains(indexed.collection, locals, params, 0);
                self.scan_expression(indexed.collection, locals, params, seen_exprs);
                self.scan_expression(indexed.index, locals, params, seen_exprs);
            }
            ExpressionNode::Member(member) => {
                self.scan_expr_type_domains(member.receiver, locals, params, 0);
                self.scan_expression(member.receiver, locals, params, seen_exprs);
            }
            ExpressionNode::Name(path) if path.members.count() > 1 => {
                self.scan_expr_type_domains(expr, locals, params, 0);
            }
            ExpressionNode::Borrow(borrow) => {
                self.scan_expr_type_domains(borrow.target, locals, params, 0);
                self.scan_expression(borrow.target, locals, params, seen_exprs);
            }
            ExpressionNode::Range(range) => {
                self.scan_expression(range.start, locals, params, seen_exprs);
                self.scan_expression(range.end, locals, params, seen_exprs);
            }
            ExpressionNode::StructLiteral(lit) => {
                if constructed.is_valid() {
                    self.scan_type_domains(constructed, false, true);
                }
                if required.is_valid() {
                    self.scan_type_domains(required, false, true);
                }
                self.scan_type_domains(lit.application_type, false, true);
                if let Some(package) = &lit.package {
                    for &witness in &package.witnesses {
                        self.scan_type_domains(witness, false, true);
                    }
                }
                for field in self.program.expression_table.struct_fields(lit.fields) {
                    self.scan_expression(field.value, locals, params, seen_exprs);
                }
            }
            ExpressionNode::ZeroValue(tr) => {
                self.scan_zeroed_type_domains(*tr);
            }
            ExpressionNode::TypeExpression(tr) => {
                self.scan_type_domains(*tr, true, false);
            }
            _ => {}
        }
    }

    fn scan_destructure_pattern(
        &mut self,
        destructure: &TableDestructurePattern,
        locals: &mut Vec<(SymbolHandle, TypeReferenceHandle)>,
        params: Option<arena::RootRows<'_, StateParameter>>,
        seen_exprs: &mut ExprSeenStamps,
    ) {
        let fields = self
            .program
            .expression_table
            .match_fields(destructure.fields);
        let opens_value = !fields.is_empty()
            || destructure.head.is_valid()
            || destructure.guard.is_valid()
            || destructure.condition.is_valid();
        if opens_value && destructure.application_type.is_valid() {
            self.scan_type_domains(destructure.application_type, false, true);
        }
        self.scan_expression(destructure.head, locals, params, seen_exprs);
        self.scan_expression(destructure.guard, locals, params, seen_exprs);
        self.scan_expression(destructure.condition, locals, params, seen_exprs);
        for field in fields {
            if let MatchFieldAction::Equal(expr) = field.action {
                self.scan_expr_type_domains(expr, locals, params, 0);
                self.scan_expression(expr, locals, params, seen_exprs);
            }
        }
    }

    fn scan_match_expression(
        &mut self,
        match_expr: &TableMatchExpression,
        locals: &mut Vec<(SymbolHandle, TypeReferenceHandle)>,
        params: Option<arena::RootRows<'_, StateParameter>>,
        seen_exprs: &mut ExprSeenStamps,
    ) {
        for subject in self
            .program
            .expression_table
            .match_subject_values(*match_expr)
        {
            self.scan_expr_type_domains(subject, locals, params, 0);
            self.scan_expression(subject, locals, params, seen_exprs);
        }
        for arm in self.program.expression_table.match_arms(match_expr.arms) {
            for &pattern in self.program.expression_table.match_patterns(arm.patterns) {
                match pattern {
                    MatchPattern::Value(expr) => {
                        self.scan_expr_type_domains(expr, locals, params, 0);
                        self.scan_expression(expr, locals, params, seen_exprs);
                    }
                    MatchPattern::Destructure(destructure) => {
                        self.scan_destructure_pattern(&destructure, locals, params, seen_exprs);
                    }
                    MatchPattern::Wildcard => {}
                }
            }
            self.scan_expression(arm.guard, locals, params, seen_exprs);
            self.scan_expression(arm.value, locals, params, seen_exprs);
        }
    }

    fn scan_statement(
        &mut self,
        stmt: &StatementNode,
        locals: &mut Vec<(SymbolHandle, TypeReferenceHandle)>,
        params: Option<arena::RootRows<'_, StateParameter>>,
        seen_exprs: &mut ExprSeenStamps,
    ) {
        match stmt {
            StatementNode::LocalData(local) => {
                self.scan_local_data(local, locals, params, seen_exprs);
            }
            StatementNode::Assignment(assign) => {
                self.scan_expr_type_domains(assign.target, locals, params, 0);
                self.scan_expression(assign.target, locals, params, seen_exprs);
                self.scan_expression(assign.value, locals, params, seen_exprs);
            }
            StatementNode::Call(call) => {
                if let Some(binding) = call.runtime_call {
                    self.scan_expression(binding.callee, locals, params, seen_exprs);
                }
                if self
                    .program
                    .access_borrow_factory(call.target_symbol)
                    .is_some()
                    || is_access_vocabulary_call_or_template(self.program, call.target_symbol)
                {
                    self.scan_call_static_bindings(
                        call.target_symbol,
                        call.authored_machine_application,
                    );
                    for &arg in self
                        .program
                        .statement_table
                        .expression_handles(call.arguments)
                    {
                        self.scan_expr_type_domains(arg, locals, params, 0);
                    }
                }
                for &arg in self
                    .program
                    .statement_table
                    .expression_handles(call.arguments)
                {
                    self.scan_expression(arg, locals, params, seen_exprs);
                }
            }
            StatementNode::Transition(transition) => {
                if let crate::source_state::statement::TransitionGuardNode::When(guard) =
                    transition.guard
                {
                    self.scan_expression(guard, locals, params, seen_exprs);
                }
                for pattern in self
                    .program
                    .statement_table
                    .transition_patterns(transition.patterns)
                {
                    self.scan_expr_type_domains(pattern.subject, locals, params, 0);
                    self.scan_expression(pattern.subject, locals, params, seen_exprs);
                    self.scan_destructure_pattern(&pattern.pattern, locals, params, seen_exprs);
                }
                for target in transition.targets() {
                    match self.program.statement_table.transition_target(target) {
                        crate::source_state::statement::TransitionTargetNode::Value(expr) => {
                            self.scan_expression(*expr, locals, params, seen_exprs);
                        }
                        crate::source_state::statement::TransitionTargetNode::Named {
                            arguments,
                            ..
                        } => {
                            for &arg in self.program.statement_table.expression_handles(*arguments)
                            {
                                self.scan_expression(arg, locals, params, seen_exprs);
                            }
                        }
                        crate::source_state::statement::TransitionTargetNode::Terminal => {}
                    }
                }
            }
            StatementNode::AssemblyFact(fact) => {
                self.demand_proof_facts(
                    arena::HandleSpan::from_parts(fact.fact, 1),
                    locals,
                    params,
                    seen_exprs,
                );
            }
            StatementNode::Expression(expr) => {
                self.scan_expression(*expr, locals, params, seen_exprs);
            }
            StatementNode::Evaluate { expression, .. } => {
                self.scan_expression(*expression, locals, params, seen_exprs);
            }
            _ => {}
        }
    }

    fn scan_local_data(
        &mut self,
        local: &TableLocalData,
        locals: &mut Vec<(SymbolHandle, TypeReferenceHandle)>,
        params: Option<arena::RootRows<'_, StateParameter>>,
        seen_exprs: &mut ExprSeenStamps,
    ) {
        if local.symbol.is_valid() && local.type_reference.is_valid() {
            locals.push((local.symbol, local.type_reference));
        }
        if local.type_reference.is_valid() {
            if !local.initial_value.is_valid() {
                self.scan_zeroed_type_domains(local.type_reference);
            } else {
                let needs_plan = local.is_mutable || !local.pattern_fields.is_empty();
                self.scan_type_domains(local.type_reference, !needs_plan, false);
            }
        }
        if local.initial_value.is_valid() {
            if !local.pattern_fields.is_empty() {
                self.scan_expr_type_domains(local.initial_value, locals, params, 0);
            }
            self.scan_expression(local.initial_value, locals, params, seen_exprs);
        }
    }

    fn scan_declaration(
        &mut self,
        decl: SymbolHandle,
        locals: &mut Vec<(SymbolHandle, TypeReferenceHandle)>,
        seen_exprs: &mut ExprSeenStamps,
    ) {
        if let Some(machine) = self
            .program
            .machine_by_symbol(decl)
            .or_else(|| self.program.machine_holding_state(decl))
        {
            let states = self.program.machine_states(machine);
            locals.clear();
            seen_exprs.reset();
            if let Some(entry_state) = states.first() {
                let entry_params = self.program.state_parameters(entry_state);
                self.active_return_type = entry_state.return_type;
                for contract in self
                    .program
                    .tables
                    .signature_contracts
                    .span_or_empty(machine.contracts)
                {
                    self.demand_proof_facts(contract.facts, locals, Some(entry_params), seen_exprs);
                }
            } else {
                self.active_return_type = TypeReferenceHandle::invalid();
                for contract in self
                    .program
                    .tables
                    .signature_contracts
                    .span_or_empty(machine.contracts)
                {
                    self.demand_proof_facts(contract.facts, locals, None, seen_exprs);
                }
            }
            for state in states {
                let params = self.program.state_parameters(state);
                self.active_return_type = state.return_type;
                for param in params.iter() {
                    self.scan_type_domains(param.type_reference, true, false);
                }
                self.scan_type_domains(state.return_type, true, false);
                for contract in self
                    .program
                    .tables
                    .signature_contracts
                    .span_or_empty(state.contracts)
                {
                    self.demand_proof_facts(contract.facts, locals, Some(params), seen_exprs);
                }
                for stmt in self
                    .program
                    .statement_table
                    .statements(state.statement_nodes)
                {
                    self.scan_statement(stmt, locals, Some(params), seen_exprs);
                }
            }
            self.active_return_type = TypeReferenceHandle::invalid();
            return;
        }
        if let Some(constant) = self.program.const_declaration_by_symbol(decl) {
            self.active_return_type = constant.declared_type;
            self.scan_type_domains(constant.declared_type, true, false);
            locals.clear();
            seen_exprs.reset();
            for expr in [
                constant.authored_initializer,
                constant.materialized_initializer,
                constant.evaluation_expression,
            ] {
                self.scan_expression(expr, locals, None, seen_exprs);
            }
            self.active_return_type = TypeReferenceHandle::invalid();
            return;
        }
        if let Some(data) = self.program.data_definition_by_symbol(decl) {
            self.active_return_type = TypeReferenceHandle::invalid();
            let prev_subject = self.active_data_subject;
            self.active_data_subject = (data.predicate_subject_symbol, data.symbol);
            locals.clear();
            seen_exprs.reset();
            if data.predicate_subject_symbol.is_valid() && data.predicate_subject_type.is_valid() {
                locals.push((data.predicate_subject_symbol, data.predicate_subject_type));
            }
            if let Some(origin) = data.generic_instance {
                self.scan_type_domains(origin, true, false);
            }
            self.demand_proof_facts(data.requires_facts, locals, None, seen_exprs);
            let base_local_count = locals.len();
            for member in self.program.data_members(data).iter() {
                match member {
                    crate::source_state::data::DataMember::Field(field) => {
                        self.scan_type_domains(field.type_reference, true, false);
                    }
                    crate::source_state::data::DataMember::Variant(variant) => {
                        let payload_fields = self.program.data_payload_fields(variant);
                        for field in payload_fields.iter() {
                            self.scan_type_domains(field.type_reference, true, false);
                            if field.symbol.is_valid() && field.type_reference.is_valid() {
                                locals.push((field.symbol, field.type_reference));
                            }
                        }
                        self.demand_proof_facts(variant.requires_facts, locals, None, seen_exprs);
                        locals.truncate(base_local_count);
                    }
                }
            }
            self.active_data_subject = prev_subject;
            return;
        }
        if let Some(trait_def) = self.program.trait_definition_by_symbol(decl) {
            self.active_return_type = TypeReferenceHandle::invalid();
            locals.clear();
            seen_exprs.reset();
            self.demand_proof_facts(trait_def.requires_facts, locals, None, seen_exprs);
            for signature in self
                .program
                .trait_machine_signatures(trait_def)
                .iter()
                .chain(
                    trait_def
                        .refinement_clauses
                        .iter()
                        .map(|clause| &clause.signature),
                )
            {
                self.scan_trait_signature(signature, locals, seen_exprs);
            }
            for field in self.program.trait_fields(trait_def).iter() {
                self.scan_type_domains(field.type_reference, true, false);
            }
            return;
        }
        if let Some((_, signature)) = self.program.trait_machine_signature(decl) {
            locals.clear();
            seen_exprs.reset();
            self.scan_trait_signature(signature, locals, seen_exprs);
            return;
        }
        if let Some(domain) = self.program.domain_definition(decl) {
            self.active_return_type = TypeReferenceHandle::invalid();
            self.scan_type_domains(domain.target_type, true, false);
            locals.clear();
            seen_exprs.reset();
            if domain.subject_symbol.is_valid() && domain.target_type.is_valid() {
                locals.push((domain.subject_symbol, domain.target_type));
            }
            self.demand_proof_facts(domain.facts, locals, None, seen_exprs);
            return;
        }
        if let Some(measure) = self
            .program
            .measures()
            .iter()
            .find(|measure| measure.symbol == decl)
        {
            self.active_return_type = measure.return_type;
            if let Some(param) = &measure.parameter {
                self.scan_type_domains(param.type_reference, true, false);
            }
            self.scan_type_domains(measure.return_type, true, false);
            locals.clear();
            seen_exprs.reset();
            for &expr in self
                .program
                .expression_table
                .expression_handles(measure.body)
            {
                self.scan_expression(expr, locals, None, seen_exprs);
            }
            self.active_return_type = TypeReferenceHandle::invalid();
            return;
        }
        if let Some(operator) = self.program.operators().iter().find(|op| op.symbol == decl) {
            let params = self
                .program
                .tables
                .state_parameters
                .span_or_empty(operator.parameters);
            self.active_return_type = operator.return_type;
            locals.clear();
            seen_exprs.reset();
            for contract in self
                .program
                .tables
                .signature_contracts
                .span_or_empty(operator.contracts)
            {
                self.demand_proof_facts(contract.facts, locals, Some(params), seen_exprs);
            }
            for param in params.iter() {
                self.scan_type_domains(param.type_reference, true, false);
            }
            self.scan_type_domains(operator.return_type, true, false);
            self.active_return_type = TypeReferenceHandle::invalid();
        }
    }

    fn scan_trait_signature(
        &mut self,
        sig: &crate::source_state::signature::StateSignature,
        locals: &mut Vec<(SymbolHandle, TypeReferenceHandle)>,
        seen_exprs: &mut ExprSeenStamps,
    ) {
        let params = self.program.state_signature_parameters(sig);
        self.active_return_type = sig.return_type;
        for contract in self
            .program
            .tables
            .signature_contracts
            .span_or_empty(sig.contracts)
        {
            if is_synthesized_parameter_domain_contract(self.program, sig, contract) {
                continue;
            }
            self.demand_proof_facts(contract.facts, locals, Some(params), seen_exprs);
        }
        for param in params.iter() {
            self.scan_type_domains(param.type_reference, true, false);
        }
        self.scan_type_domains(sig.return_type, true, false);
        self.active_return_type = TypeReferenceHandle::invalid();
    }

    /// Walks parameter types the way `Psi 05`'s `Inputs::prepare` (`projected_arrival`)
    /// does: every domain constraint on the parameter type, unwrapped references,
    /// and checked-shape data fields triggers `DomainIssuance::Planned` checks.
    fn scan_logical_input_type(
        &mut self,
        root_ty: TypeReferenceHandle,
        locals: &mut Vec<(SymbolHandle, TypeReferenceHandle)>,
        seen_exprs: &mut ExprSeenStamps,
    ) {
        let mut visited_types = FlatKeySet::default();
        let mut visited_data = FlatKeySet::default();
        let mut pending = vec![root_ty];
        while let Some(ty) = pending.pop() {
            if !ty.is_valid() {
                continue;
            }
            if !visited_types.insert(type_key(ty)) {
                continue;
            }
            self.scan_type_domains(ty, false, true);
            match self.program.type_reference_table.type_reference(ty) {
                TypeReferenceNode::Constrained { base_type, .. } => pending.push(*base_type),
                TypeReferenceNode::Reference { referee, .. } => pending.push(*referee),
                TypeReferenceNode::Named { symbol, .. }
                | TypeReferenceNode::Generic {
                    base_symbol: symbol,
                    ..
                } => {
                    if let Some(data) = self.program.data_definition_by_symbol(*symbol)
                        && data.supply_mode == language_core::DataSupplyMode::CheckedShape
                        && visited_data.insert(symbol_key(data.symbol))
                    {
                        let prev_subject = self.active_data_subject;
                        self.active_data_subject = (data.predicate_subject_symbol, data.symbol);
                        locals.clear();
                        seen_exprs.reset();
                        if data.predicate_subject_symbol.is_valid()
                            && data.predicate_subject_type.is_valid()
                        {
                            locals
                                .push((data.predicate_subject_symbol, data.predicate_subject_type));
                        }
                        self.demand_proof_facts(data.requires_facts, locals, None, seen_exprs);
                        self.active_data_subject = prev_subject;
                        for member in self.program.data_members(data).iter() {
                            if let crate::source_state::data::DataMember::Field(field) = member {
                                pending.push(field.type_reference);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
}

fn membership_root_symbol(
    program: &TypedTrees,
    mut expr: ExpressionHandle,
) -> Option<SymbolHandle> {
    loop {
        if !program.expression_table.expression_is_valid(expr) {
            return None;
        }
        match program.expression_table.expression(expr) {
            ExpressionNode::Name(name)
                if name.symbol.is_valid()
                    && !name.reserved_result_of.is_valid()
                    && !name.static_application.is_valid() =>
            {
                return Some(name.symbol);
            }
            ExpressionNode::Member(member) if member.selection.field_symbol().is_valid() => {
                expr = member.receiver;
            }
            _ => return None,
        }
    }
}

fn is_synthesized_parameter_domain_contract(
    program: &TypedTrees,
    sig: &crate::source_state::signature::StateSignature,
    contract: &crate::source_state::signature::SignatureContract,
) -> bool {
    if contract.keyword_source_span.is_some()
        || contract.kind != crate::source_state::signature::SignatureContractKind::Requires
        || contract.binding.is_some()
    {
        return false;
    }
    let params = program.state_signature_parameters(sig);
    let facts = program.proof_facts.span_or_empty(contract.facts);
    !facts.is_empty()
        && facts.iter().all(|fact| {
            let ProofFact::Membership(membership) = fact else {
                return false;
            };
            if !membership.domain_arguments.is_empty() {
                return false;
            }
            let Some(root) = membership_root_symbol(program, membership.value) else {
                return false;
            };
            params.iter().any(|param| param.symbol == root)
        })
}

fn signature_requires_all_parameters(
    program: &TypedTrees,
    sig: &crate::source_state::signature::StateSignature,
    _visible_parameters: &[symbols::ParameterOccurrence],
) -> bool {
    let params = program.state_signature_parameters(sig);
    program
        .state_signature_contracts(sig)
        .iter()
        .any(|contract| {
            if contract.is_crashes() {
                return false;
            }
            if contract.kind != crate::source_state::signature::SignatureContractKind::Requires
                || contract.binding.is_some()
            {
                return true;
            }
            let facts = program.proof_facts.span_or_empty(contract.facts);
            facts.is_empty()
                || !facts.iter().all(|fact| {
                    let ProofFact::Membership(membership) = fact else {
                        return false;
                    };
                    if !membership.domain_arguments.is_empty() {
                        return false;
                    }
                    let Some(root) = membership_root_symbol(program, membership.value) else {
                        return false;
                    };
                    params.iter().any(|param| param.symbol == root)
                })
        })
}

/// Returns the handles of policy-governed domains whose `AccessPolicy::plan`
/// is actually needed by reachable operations under `request` and `scopes`.
pub(super) fn demanded_policy_domains(
    program: &TypedTrees,
    request: lowered_source_publication::Compilation<'_>,
    scopes: &[FixedLayoutTargetScope],
    explicit_providers: &[provider_choice_inputs::ProviderSelection],
    extra_roots: &[SymbolHandle],
    dependencies: &ComputationDependencyRows,
) -> Result<Vec<Handle<DomainDefinition>>, String> {
    let mut collector = DomainDemandCollector::new(program);
    if collector.candidates.is_empty() {
        return Ok(Vec::new());
    }

    // Explicit metadata includes the effective issuance of inherited and alias
    // constituents, even when no executable access uses their policies.
    let mut described = request.declaration_metadata.to_vec();
    let mut seen = FlatKeySet::default();
    while let Some(symbol) = described.pop() {
        let Some(domain) = program.domain_definition(symbol) else {
            continue;
        };
        if !seen.insert(symbol_key(symbol)) {
            continue;
        }
        collector.demand_domain(symbol);
        if domain.alias.is_some() {
            described.extend(
                crate::source_state::domain::expanded_alias_members(program, symbol)?
                    .into_iter()
                    .map(|(member, _)| member.symbol),
            );
        }
        described.extend(
            crate::source_state::domain::inherited_domain_applications(program, domain)
                .into_iter()
                .map(|(parent, _)| parent),
        );
    }

    let mut decl_locals = Vec::new();
    let mut decl_seen_exprs = ExprSeenStamps::new(program.expression_table.expression_count());
    let mut initial = Vec::with_capacity(
        request.entries.len()
            + request.selected.len()
            + request.bindings.len() * 3
            + extra_roots.len(),
    );
    initial.extend_from_slice(request.entries);
    initial.extend_from_slice(request.selected);
    for binding in request.bindings {
        initial.push(binding.implementation);
        let mut scan_binding_trait = !binding.visible_parameters.is_empty();
        if let Some(machine) = program.machine(binding.implementation)
            && let Some(entry_state) = program.machine_states(machine).first()
        {
            for param in program.state_parameters(entry_state).iter() {
                collector.scan_logical_input_type(
                    param.type_reference,
                    &mut decl_locals,
                    &mut decl_seen_exprs,
                );
            }
        }
        if let Some((_, sig)) = program.trait_machine_signature(binding.requirement_symbol) {
            let scan_all =
                signature_requires_all_parameters(program, sig, &binding.visible_parameters);
            scan_binding_trait |= scan_all;
            for (ordinal, param) in program.state_signature_parameters(sig).iter().enumerate() {
                if scan_all
                    || binding.visible_parameters.iter().any(|occurrence| {
                        occurrence.ordinal == ordinal && occurrence.symbol == param.symbol
                    })
                {
                    collector.scan_logical_input_type(
                        param.type_reference,
                        &mut decl_locals,
                        &mut decl_seen_exprs,
                    );
                }
            }
        } else if let Some(owner) =
            program.trait_definition_by_symbol(binding.semantic_schema_symbol)
        {
            for sig in program.trait_machine_signatures(owner).iter() {
                let scan_all =
                    signature_requires_all_parameters(program, sig, &binding.visible_parameters);
                scan_binding_trait |= scan_all;
                for (ordinal, param) in program.state_signature_parameters(sig).iter().enumerate() {
                    if scan_all
                        || binding.visible_parameters.iter().any(|occurrence| {
                            occurrence.ordinal == ordinal && occurrence.symbol == param.symbol
                        })
                    {
                        collector.scan_logical_input_type(
                            param.type_reference,
                            &mut decl_locals,
                            &mut decl_seen_exprs,
                        );
                    }
                }
            }
        }
        if scan_binding_trait {
            initial.extend([binding.semantic_schema_symbol, binding.requirement_symbol]);
        }
    }
    if !request.subjects.is_empty() {
        for symbol in crate::source_state::references::collect_program_declarations(program) {
            if crate::source_state::source_subjects::contains(
                program,
                symbol,
                request.subjects,
                request.purpose,
            )? {
                initial.push(symbol);
            }
        }
    }
    for scope in scopes {
        initial.extend_from_slice(&scope.entry_declarations);
    }
    initial.extend_from_slice(extra_roots);

    // Explicitly selected Build providers are lowered and checked by stage 05
    // even when no entry calls their boundary trait, so their bodies and static
    // arguments must enter `initial` eagerly. Default providers stay lazy and
    // enter only when their trait or requirement is actually reached.
    let scan_product_application =
        |identity: &provider_choice_inputs::ProviderSelectionIdentity,
         collector: &mut DomainDemandCollector<'_>,
         initial: &mut Vec<SymbolHandle>,
         decl_locals: &mut Vec<(
            SymbolHandle,
            crate::source_state::types::TypeReferenceHandle,
        )>,
         decl_seen_exprs: &mut ExprSeenStamps| {
            if !identity.applied {
                return;
            }
            let handle = provider_choice_inputs::source_application(identity.application);
            if !program.product_operand_applications.is_valid(handle) {
                return;
            }
            let operand = program.product_operand_applications.get(handle);
            let mut pending_arguments = vec![&operand.argument];
            while let Some(argument) = pending_arguments.pop() {
                if argument.symbol.is_valid()
                    && program.symbols.symbols().nodes().is_valid(argument.symbol)
                {
                    initial.push(argument.symbol);
                }
                if argument.type_reference.is_valid() {
                    collector.scan_logical_input_type(
                        argument.type_reference,
                        decl_locals,
                        decl_seen_exprs,
                    );
                }
                if let Some(application) = &argument.application {
                    pending_arguments.extend(application.arguments.iter());
                }
            }
        };
    let mut selected_provider_targets: Vec<(SymbolHandle, SymbolHandle)> = Vec::new();
    for scope in scopes {
        for prov in &scope.provider_declarations {
            let prov_sym = prov.provider_type.symbol;
            if !prov_sym.is_valid() || !program.symbols.symbols().nodes().is_valid(prov_sym) {
                continue;
            }
            let is_explicit = explicit_providers.contains(prov);
            if is_explicit {
                initial.push(prov_sym);
                if let Some(conformance) = program.conformance_by_symbol(prov_sym) {
                    initial.extend(
                        crate::source_state::references::conformance_header_dependencies(
                            program,
                            conformance,
                        ),
                    );
                }
                scan_product_application(
                    &prov.provider_type,
                    &mut collector,
                    &mut initial,
                    &mut decl_locals,
                    &mut decl_seen_exprs,
                );
                if let provider_choice_inputs::ProviderSelectionSubject::BoundaryTrait(subject)
                | provider_choice_inputs::ProviderSelectionSubject::BoundaryRequirement(
                    subject,
                ) = &prov.subject
                {
                    scan_product_application(
                        subject,
                        &mut collector,
                        &mut initial,
                        &mut decl_locals,
                        &mut decl_seen_exprs,
                    );
                }
                for supply in crate::compile_product::provider_settlement::selected_supplies(prov) {
                    if !program.symbols.symbols().nodes().is_valid(supply.slot) {
                        continue;
                    }
                    initial.push(supply.slot);
                    for requirement in supply.requirements(program) {
                        initial.push(requirement);
                        if let Ok(machine) = supply.realization(program, requirement) {
                            initial.push(machine.symbol);
                        }
                    }
                }
            } else {
                if let Some(conformance) = program.conformance_by_symbol(prov_sym)
                    && conformance.trait_symbol.is_valid()
                {
                    selected_provider_targets.push((conformance.trait_symbol, prov_sym));
                }
                for supply in crate::compile_product::provider_settlement::selected_supplies(prov) {
                    if supply.slot.is_valid() && supply.provider.is_valid() {
                        selected_provider_targets.push((supply.slot, supply.provider));
                    }
                }
            }
        }
    }
    selected_provider_targets.sort_unstable_by_key(|(trait_sym, _)| symbol_key(*trait_sym));
    selected_provider_targets.dedup();
    let mut direct_supply_targets: Vec<(SymbolHandle, SymbolHandle)> = Vec::new();
    let mut generic_supplied_methods: Vec<(SymbolHandle, SymbolHandle)> = Vec::new();
    for supply in request
        .supplies
        .iter()
        .copied()
        .chain(scopes.iter().flat_map(|s| s.selected_supplies()))
    {
        if !program.symbols.symbols().nodes().is_valid(supply.slot) {
            continue;
        }
        for requirement in supply.requirements(program) {
            if let Ok(machine) = supply.realization(program, requirement) {
                direct_supply_targets.push((requirement, machine.symbol));
                if !machine.type_parameters.is_empty() || !machine.conformance_bounds.is_empty() {
                    generic_supplied_methods.push((requirement, machine.symbol));
                }
            }
        }
    }
    direct_supply_targets.sort_unstable_by_key(|(req, _)| symbol_key(*req));
    direct_supply_targets.dedup();

    let mut specialized_calls: Vec<(SymbolHandle, SymbolHandle)> = Vec::new();
    if !generic_supplied_methods.is_empty() {
        for receipt in program.machine_specializations.iter() {
            if !generic_supplied_methods
                .iter()
                .any(|(_, member)| *member == receipt.template)
            {
                continue;
            }
            program.specialization_binding_declaration(receipt)?;
            let application = program
                .expression_table
                .static_machine_application(receipt.binding_application);
            if let Some(requirement) =
                program.closed_requirement_application(application.registration_operation)
                && generic_supplied_methods.contains(&(requirement.template, receipt.template))
            {
                specialized_calls.push((requirement.signature.symbol, receipt.instance));
            }
        }
        specialized_calls.sort_unstable_by_key(|(req, _)| symbol_key(*req));
    }

    let mut visited = vec![false; dependencies.len()];
    let mut seen_unindexed = FlatKeySet::default();
    collector.pending_roots = initial;

    while let Some(symbol) = collector.pending_roots.pop() {
        if collector.remaining_undemanded == 0 {
            break;
        }
        if !symbol.is_valid() || !program.symbols.symbols().nodes().is_valid(symbol) {
            continue;
        }
        let symbol = program.refusal_declaration(symbol);
        if !program.symbols.symbols().nodes().is_valid(symbol) {
            continue;
        }
        if let Some(index) = dependencies.slot_index(symbol) {
            if std::mem::replace(&mut visited[index], true) {
                continue;
            }
            let (edges, only_described) = dependencies.row_at(program, index);
            for &edge in edges {
                if !edge.is_valid() {
                    continue;
                }
                if only_described.is_empty()
                    || only_described
                        .binary_search_by_key(&symbol_key(edge), |item| symbol_key(*item))
                        .is_err()
                {
                    collector.pending_roots.push(edge);
                }
            }
        } else if !seen_unindexed.insert(symbol_key(symbol)) {
            continue;
        }

        // Follow lazily activated selected providers when `symbol` is a reached
        // trait or a requirement owned by that trait (matching `Psi 05`'s
        // `prepare_provider_selections` lowering of selected providers).
        if !selected_provider_targets.is_empty() {
            let trait_owner = program
                .trait_machine_signature(symbol)
                .map(|(owner, _)| owner.symbol);
            for trigger in std::iter::once(symbol).chain(trait_owner) {
                let prov_start = selected_provider_targets
                    .partition_point(|(slot, _)| symbol_key(*slot) < symbol_key(trigger));
                collector.pending_roots.extend(
                    selected_provider_targets[prov_start..]
                        .iter()
                        .take_while(|(slot, _)| *slot == trigger)
                        .map(|(_, prov)| *prov),
                );
            }
        }

        // Follow lazily activated supply realizations if `symbol` is a reached requirement.
        if !direct_supply_targets.is_empty() {
            let direct_start = direct_supply_targets
                .partition_point(|(req, _)| symbol_key(*req) < symbol_key(symbol));
            collector.pending_roots.extend(
                direct_supply_targets[direct_start..]
                    .iter()
                    .take_while(|(req, _)| *req == symbol)
                    .map(|(_, target)| *target),
            );
        }
        if !specialized_calls.is_empty() {
            let spec_start =
                specialized_calls.partition_point(|(req, _)| symbol_key(*req) < symbol_key(symbol));
            collector.pending_roots.extend(
                specialized_calls[spec_start..]
                    .iter()
                    .take_while(|(req, _)| *req == symbol)
                    .map(|(_, instance)| *instance),
            );
        }

        collector.scan_declaration(symbol, &mut decl_locals, &mut decl_seen_exprs);
    }

    Ok(collector
        .candidates
        .into_iter()
        .filter(|c| c.demanded)
        .map(|c| c.handle)
        .collect())
}
