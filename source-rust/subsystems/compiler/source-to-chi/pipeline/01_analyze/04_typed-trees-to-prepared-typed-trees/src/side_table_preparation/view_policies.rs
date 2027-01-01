// Recognizes closed, target-independent `FixedLayout` and `AccessPolicy` plans
// with explicit per-slot assignments, rejecting control flow, target queries,
// and partial or duplicate slot rosters.
use super::*;
use access_vocabulary::{AccessExposure, ExternalRead};
use layout_plans::{LayoutFieldEntryReport, LayoutPlacementReport, LayoutPlanReport};
use prepared_source::view_policies::{
    AccessPolicyPlan, Issuance, PolicyRegion, PreparedObservation, PreparedPolicy,
    PreparedViewAccess, PreparedViewLayout,
};
use symbol_resolved_trees::schema::{format_schema_type_reference, library_member_in_resolved};
use syntax_trees::expression::ExpressionHandle;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::ConformanceMember;
use syntax_trees::item::{ConformanceItem, DataDefinition};
use syntax_trees::statement::{StatementHandle, StatementNode, TransitionTargetNode};
const LAYOUT: &[&str] = &["language", "core", "memory", "layout"];
const ACCESS: &[&str] = &["language", "core", "memory", "access"];
const REFLECT: &[&str] = &["language", "core", "types", "reflect"];

fn library_member(
    input: PreparationInputs<'_>,
    path: &[Identifier],
    module: &[&str],
    member: &str,
) -> bool {
    library_member_in_resolved(input.syntax, input.resolved, path, module, member)
}

pub(super) fn settle(
    input: PreparationInputs<'_>,
    index: &DeclarationIndex,
    prepared: &mut PreparedSideTable,
) {
    let syntax = input.syntax;
    for (_, &(handle, symbol)) in index.conformances.iter() {
        let Item::Conformance(item) = syntax.items.item(handle) else {
            continue;
        };
        let Some(symbol) = symbol.map(SymbolId::raw) else {
            continue;
        };
        if item.alias.is_none() || !item.type_parameters.is_empty() {
            continue;
        }
        let plan = Plan(input, item);
        let path = std::slice::from_ref(&item.trait_name);
        let arguments = syntax
            .type_references
            .type_reference_handles(item.trait_arguments);
        if arguments.is_empty()
            && library_member(input, path, LAYOUT, "AccessPolicy")
            && let Some((plan, placed)) = plan.policy_plan(index)
            && let Some(plan) =
                plan.map_operands(|&operand| input.dense_index.expression_slot(operand))
        {
            prepared.access_policies.push(PreparedPolicy {
                symbol,
                plan,
                placed,
            });
        }
        if let [argument] = arguments
            && library_member(input, path, LAYOUT, "Layout")
            && let Some(schema_symbol) = input
                .resolved
                .type_symbol(input.dense_index, *argument)
                .map(SymbolId::raw)
            && let [(_, data_handle)] = index.data_items_for_symbol(schema_symbol)
            && let Item::Data(data) = syntax.items.item(*data_handle)
            && let Some(report) = plan.layout(data)
        {
            prepared.view_layouts.push(PreparedViewLayout {
                symbol,
                schema_symbol,
                report,
            });
        }
    }
    prepared
        .access_policies
        .sort_unstable_by_key(|row| row.symbol);
    prepared.view_layouts.sort_unstable_by_key(|row| row.symbol);
    if prepared.view_layouts.is_empty() || prepared.access_policies.is_empty() {
        return;
    }
    for (_, &(handle, symbol)) in index.domains.iter() {
        if let Item::Domain(domain) = syntax.items.item(handle)
            && let Some(argument) = domain.access_policy.as_deref()
            && argument.application.is_none()
            && let Some(symbol) = symbol
            && let Some(policy) = input
                .resolved
                .static_argument_symbol(input.dense_index, argument)
            && let Ok(position) = prepared
                .access_policies
                .binary_search_by_key(&policy.raw(), |row| row.symbol)
            && let Some(schema) = input
                .resolved
                .type_symbol(input.dense_index, domain.target_type)
            && let [(_, data_handle)] = index.data_items_for_symbol(schema.raw())
            && let Item::Data(data) = syntax.items.item(*data_handle)
            && let Some(observations) = bind_fields(
                syntax,
                schema.raw(),
                data,
                &prepared.access_policies[position],
            )
        {
            prepared.view_access.push(PreparedViewAccess {
                domain_symbol: symbol.raw(),
                schema_symbol: schema.raw(),
                observations,
            });
        }
    }
    prepared
        .view_access
        .sort_unstable_by_key(|row| row.domain_symbol);
}

// A reusable policy is applied to a specific domain's schema here. Lowering
// needs the declaration slot even when admission sorts its keys by name.
fn bind_fields(
    syntax: &SyntaxTrees,
    schema: u32,
    data: &DataDefinition,
    policy: &PreparedPolicy,
) -> Option<Vec<PreparedObservation>> {
    let members = syntax.items.data_members(data.members);
    if !policy.placed || policy.plan.observations.len() > members.len() || members.len() > 64 {
        return None;
    }
    let mut seen = 0u64;
    let mut observations = Vec::with_capacity(policy.plan.observations.len());
    for (region, demand) in &policy.plan.observations {
        let PolicyRegion::Field { owner, field } = region else {
            return None;
        };
        if *owner != schema {
            return None;
        }
        let slot = members.iter().position(|member| {
            matches!(member, DataMember::Field(declaration) if declaration.name.as_str(syntax) == field.as_ref())
        })?;
        let mask = 1u64 << slot;
        if seen & mask != 0 {
            return None;
        }
        seen |= mask;
        observations.push(PreparedObservation {
            slot: slot as u32,
            demand: *demand,
        });
    }
    Some(observations)
}
struct Plan<'ctx>(PreparationInputs<'ctx>, &'ctx ConformanceItem);
impl<'ctx> Plan<'ctx> {
    fn region(&self, value: ExpressionHandle, parameter: &str) -> Option<PolicyRegion> {
        if self.local(value, parameter).is_some() {
            return Some(PolicyRegion::Subject);
        }
        if let Some([schema]) = self.fields(value, "AccessRegion::Subject", ["schema"]) {
            self.local(schema, parameter)?;
            return Some(PolicyRegion::Subject);
        }
        let [field_arg] = self.arguments(value, REFLECT, "field")? else {
            return None;
        };
        let path = self.name(*field_arg)?;
        let syntax = self.0.syntax;
        let symbol = self
            .0
            .resolved
            .expression_symbol(self.0.dense_index, *field_arg)?;
        let owner = self
            .0
            .resolved
            .field_owners
            .iter()
            .find_map(|&(field, owner)| (field == symbol).then_some(owner.raw()))?;
        let field = match path {
            [_, member] => Box::from(member.as_str(syntax)),
            [alias, _, member]
                if semantic_vocabulary::SourceLocator::alias_component(alias.as_str(syntax))
                    .is_some() =>
            {
                Box::from(member.as_str(syntax))
            }
            [_, case_name, member] => {
                format!("{}::{}", case_name.as_str(syntax), member.as_str(syntax)).into_boxed_str()
            }
            [qualified] => Box::from(
                semantic_vocabulary::SourceLocator::qualified_member(qualified.as_str(syntax))?.1,
            ),
            _ => return None,
        };
        Some(PolicyRegion::Field { owner, field })
    }

    fn parse_exposure(&self, exposure: ExpressionHandle) -> Option<AccessExposure> {
        if self.variant(exposure, "Exposure", "Exported").is_some() {
            Some(AccessExposure::Exported)
        } else if self
            .variant(exposure, "Exposure", "BindingPrivate")
            .is_some()
        {
            Some(AccessExposure::BindingPrivate)
        } else {
            None
        }
    }

    fn observation_demand(
        &self,
        permissions: ExpressionHandle,
    ) -> Option<Option<(access_vocabulary::ObservationDemand, AccessExposure)>> {
        if self
            .variant(permissions, "FieldAccess", "Inaccessible")
            .is_some()
        {
            return Some(None);
        }
        if let Some([read, take, write, swap, exposure]) = self.fields(
            permissions,
            "FieldAccess::Stable",
            ["read", "take", "write", "swap", "exposure"],
        ) {
            let exposure = self.parse_exposure(exposure)?;
            return Some(Some((
                access_vocabulary::ObservationDemand::Stable {
                    read: self.boolean(read)?,
                    take: self.boolean(take)?,
                    write: self.boolean(write)?,
                    swap: self.boolean(swap)?,
                },
                exposure,
            )));
        }
        if let Some([read, write, exposure]) = self.fields(
            permissions,
            "FieldAccess::External",
            ["read", "write", "exposure"],
        ) {
            let exposure = self.parse_exposure(exposure)?;
            let read = if self.variant(read, "ExternalRead", "None").is_some() {
                ExternalRead::None
            } else if self.variant(read, "ExternalRead", "Read").is_some() {
                ExternalRead::Read
            } else if self.variant(read, "ExternalRead", "Take").is_some() {
                ExternalRead::Take
            } else {
                return None;
            };
            return Some(Some((
                access_vocabulary::ObservationDemand::External {
                    read,
                    write: self.boolean(write)?,
                },
                exposure,
            )));
        }
        None
    }

    fn field_entry(
        &self,
        index: &DeclarationIndex,
        value: ExpressionHandle,
    ) -> Option<(ExpressionHandle, ExpressionHandle)> {
        let entry = |expression| self.fields(expression, "AccessFieldEntry", ["field", "access"]);
        if let Some([field, access]) = entry(value) {
            return Some((field, access));
        }
        // A single-expression constructor may forward its field parameter.
        // Resolve the actual declaration and require a closed permission value.
        let ExpressionNode::Call(call) = self.node(value)? else {
            return None;
        };
        let syntax = self.0.syntax;
        let [argument] = syntax.expressions.expression_handles(call.arguments) else {
            return None;
        };
        let symbol = self
            .0
            .resolved
            .expression_symbol(self.0.dense_index, call.callee)?;
        let machine = index.machine_syntax(syntax, index.machine_by_symbol(symbol.raw())?)?;
        let items = &syntax.items;
        let [state] = items.state_handles(machine.states) else {
            return None;
        };
        let state = items.state(*state);
        if !call.machine_arguments.is_empty()
            || !machine.type_parameters.is_empty()
            || !machine.contracts.is_empty()
            || !state.contracts.is_empty()
        {
            return None;
        }
        let [parameter] = items.state_parameters(state.parameters) else {
            return None;
        };
        let [result] = items.statements(state.statements) else {
            return None;
        };
        let [field, access] = entry(self.result(*result)?)?;
        self.local(field, items.state_parameter(*parameter).name.as_str(syntax))?;
        Some((*argument, access))
    }

    fn policy_plan(
        &self,
        index: &DeclarationIndex,
    ) -> Option<(AccessPolicyPlan<ExpressionHandle>, bool)> {
        use language_core::ReferenceAccess;
        let syntax = self.0.syntax;
        let (parameter, statements) = self.body("AccessPolicy")?;
        let mut readers = Vec::new();
        let mut writers = Vec::new();
        let mut consumers = Vec::new();
        let mut auto_cleanup: Option<ExpressionHandle> = None;
        // observe appends at field_count. Indexed writes can arrive out of
        // order or replace a slot before the plan returns.
        let mut entries = [None; 32];
        let mut count = 0;
        let mut placed = false;
        let value = match statements {
            [result] => self.result(*result)?,
            [binding, rules @ .., result] => {
                let StatementNode::LocalData(plan_handle) = syntax.statements.statement(*binding)
                else {
                    return None;
                };
                let plan = syntax.statements.local_data(*plan_handle);
                placed = plan.is_mutable;
                let plan_name = plan.name.as_str(syntax);
                self.local(self.result(*result)?, plan_name)?;
                if !rules.is_empty() && !plan.is_mutable {
                    return None;
                }
                for &statement in rules {
                    match syntax.statements.statement(statement) {
                        StatementNode::Call(call) => {
                            if let Some(args) = self.arguments(call.expression, ACCESS, "observe") {
                                let [target, region_expr, permissions] = args else {
                                    return None;
                                };
                                self.borrow(*target, ReferenceAccess::Mutable, plan_name)?;
                                *entries.get_mut(count)? = Some((*region_expr, *permissions));
                                count += 1;
                                continue;
                            }
                            placed = false;
                            if let Some(args) =
                                self.arguments(call.expression, ACCESS, "allow_consumers")
                            {
                                let [target, callers_expr] = args else {
                                    return None;
                                };
                                self.borrow(*target, ReferenceAccess::Mutable, plan_name)?;
                                let ExpressionNode::ArrayLiteral(elements) =
                                    self.node(*callers_expr)?
                                else {
                                    return None;
                                };
                                consumers.push(
                                    syntax.expressions.expression_handles(*elements).to_vec(),
                                );
                                continue;
                            }
                            if let Some(args) =
                                self.arguments(call.expression, ACCESS, "auto_cleanup")
                            {
                                let [target, cleanup_expr] = args else {
                                    return None;
                                };
                                self.borrow(*target, ReferenceAccess::Mutable, plan_name)?;
                                if auto_cleanup.is_some() {
                                    return None;
                                }
                                auto_cleanup = Some(*cleanup_expr);
                                continue;
                            }
                            let (is_writer, args) = if let Some(args) =
                                self.arguments(call.expression, ACCESS, "allow_writers")
                            {
                                (true, args)
                            } else {
                                let args =
                                    self.arguments(call.expression, ACCESS, "allow_readers")?;
                                (false, args)
                            };
                            let [target, region_expr, callers_expr] = args else {
                                return None;
                            };
                            self.borrow(*target, ReferenceAccess::Mutable, plan_name)?;
                            let region = self.region(*region_expr, parameter)?;
                            let ExpressionNode::ArrayLiteral(elements) =
                                self.node(*callers_expr)?
                            else {
                                return None;
                            };
                            let callers = syntax.expressions.expression_handles(*elements).to_vec();
                            if is_writer {
                                writers.push((region, callers));
                            } else {
                                readers.push((region, callers));
                            }
                        }
                        StatementNode::Assignment(assign) => {
                            let is_schema_assign =
                                matches!(
                                    self.node(assign.target),
                                    Some(ExpressionNode::Member(member_handle))
                                        if {
                                            let member = syntax.expressions.member(*member_handle);
                                            self.local(member.receiver, plan_name).is_some()
                                                && member.member.as_str(syntax) == "schema"
                                        }
                                ) && self.local(assign.value, parameter).is_some();
                            if is_schema_assign {
                                placed = false;
                                continue;
                            }
                            let target = self.node(assign.target)?;
                            if let ExpressionNode::Indexed(indexed) = target {
                                let ExpressionNode::Member(member_handle) =
                                    self.node(indexed.collection)?
                                else {
                                    return None;
                                };
                                let member = syntax.expressions.member(*member_handle);
                                self.local(member.receiver, plan_name)?;
                                if member.member.as_str(syntax) != "fields" {
                                    return None;
                                }
                                let slot = usize::try_from(self.integer(indexed.index)?).ok()?;
                                *entries.get_mut(slot)? =
                                    Some(self.field_entry(index, assign.value)?);
                            } else if let ExpressionNode::Member(member_handle) = target
                                && syntax
                                    .expressions
                                    .member(*member_handle)
                                    .member
                                    .as_str(syntax)
                                    == "field_count"
                            {
                                let member = syntax.expressions.member(*member_handle);
                                self.local(member.receiver, plan_name)?;
                                count = usize::try_from(self.integer(assign.value)?).ok()?;
                                if count > entries.len() {
                                    return None;
                                }
                            } else {
                                return None;
                            }
                        }
                        StatementNode::Assembly(_)
                        | StatementNode::RootBinding(_)
                        | StatementNode::AssemblyFact(_)
                        | StatementNode::ProofOutputBindingStatement(_)
                        | StatementNode::Expression(_)
                        | StatementNode::LocalData(_)
                        | StatementNode::Transition(_)
                        | StatementNode::Dispatch(_)
                        | StatementNode::AuthoredAssembly(_) => return None,
                    }
                }
                plan.initial_value
            }
            _ => return None,
        };
        let parse_issuance =
            |issuance_expr: ExpressionHandle| -> Option<Issuance<ExpressionHandle>> {
                if self
                    .variant(issuance_expr, "Issuance", "Unrestricted")
                    .is_some()
                {
                    Some(Issuance::Unrestricted)
                } else {
                    let [routes] = self.fields(issuance_expr, "Issuance::Only", ["routes"])?;
                    let ExpressionNode::ArrayLiteral(elements) = self.node(routes)? else {
                        return None;
                    };
                    Some(Issuance::Only(
                        syntax.expressions.expression_handles(*elements).to_vec(),
                    ))
                }
            };
        let issuance = if !value.is_valid() {
            placed = false;
            Issuance::Only(Vec::new())
        } else if let Some(ExpressionNode::StructLiteral(lit_handle)) = self.node(value) {
            let literal = syntax.expressions.struct_literal(*lit_handle);
            placed = false;
            let mut saw_schema = false;
            let mut explicit_issuance = None;
            for field in syntax.expressions.struct_fields(literal.fields) {
                match field.name.as_str(syntax) {
                    "schema" => {
                        self.local(field.value, parameter)?;
                        saw_schema = true;
                    }
                    "issuance" => explicit_issuance = Some(field.value),
                    _ => return None,
                }
            }
            if !saw_schema {
                return None;
            }
            match explicit_issuance {
                Some(expr) => parse_issuance(expr)?,
                None => Issuance::Only(Vec::new()),
            }
        } else {
            let [schema, issuance_expr] = self.arguments(value, ACCESS, "new_plan")? else {
                return None;
            };
            self.borrow(*schema, ReferenceAccess::Shared, parameter)?;
            parse_issuance(*issuance_expr)?
        };
        let mut observations = Vec::with_capacity(count);
        for entry in &entries[..count] {
            let (field, permissions) = (*entry)?;
            let region = self.region(field, parameter)?;
            observations.push((region, self.observation_demand(permissions)?));
        }
        placed &= matches!(issuance, Issuance::Unrestricted);
        Some((
            AccessPolicyPlan {
                issuance,
                readers,
                writers,
                consumers,
                auto_cleanup,
                observations,
            },
            placed,
        ))
    }
    // @Volatile: must stay byte-for-byte identical to the unnamed-slot record
    // case of `normalized_schema_report_fingerprint` (`omega.schema.v2`).
    // Data requirements remain propositions on the frozen declaration. They
    // neither describe field geometry nor grant access.
    fn schema_fingerprint(syntax: &SyntaxTrees, data: &DataDefinition) -> Option<u64> {
        let members = syntax.items.data_members(data.members);
        if !data.type_parameters.is_empty() {
            return None;
        }
        let mut hash = wire::fnv1a::Fnv1a::new();
        hash.bytes(b"omega.schema.v2");
        hash.u64(members.len() as u64);
        for (index, member) in members.iter().enumerate() {
            let syntax_trees::item::DataMember::Field(declaration) = member else {
                return None;
            };
            if declaration.identity.is_some()
                || declaration.relevance != language_core::BindingRelevance::Relevant
            {
                return None;
            }
            hash.byte(0);
            hash.u64(index as u64);
            hash.string_framed(declaration.name.as_str(syntax));
            hash.byte(0);
            hash.string_framed(&format_schema_type_reference(
                syntax,
                declaration.type_reference,
            ));
        }
        hash.u64(0);
        hash.u64(0);
        Some(hash.finish().max(1))
    }
    fn body(&self, kind: &str) -> Option<(&'ctx str, &'ctx [StatementHandle])> {
        let syntax = self.0.syntax;
        let items = &syntax.items;
        let item = self.1;
        let [ConformanceMember::Machine(machine)] = items.conformance_members(item.members) else {
            return None;
        };
        let [state] = items.state_handles(machine.states) else {
            return None;
        };
        let state = items.state(*state);
        if machine.name.as_str(syntax) != "plan"
            || !machine.contracts.is_empty()
            || !state.contracts.is_empty()
            || !machine.type_parameters.is_empty()
        {
            return None;
        }
        let parameters = items.state_parameters(state.parameters);
        let named = |reference: TypeReferenceHandle, module: &[&str], name: &str| {
            reference.is_valid()
                && matches!(syntax.type_references.type_reference(reference),
                TypeReferenceNode::Named(identifier) if library_member(self.0,std::slice::from_ref(identifier),module,name))
        };
        let valid = match parameters {
            [parameter, target] if kind == "Layout" => {
                named(
                    items.state_parameter(*parameter).type_reference,
                    LAYOUT,
                    "Schema",
                ) && named(
                    items.state_parameter(*target).type_reference,
                    LAYOUT,
                    "LayoutTarget",
                ) && named(state.return_type, LAYOUT, "LayoutPlan")
            }
            [parameter] if kind == "AccessPolicy" => {
                named(
                    items.state_parameter(*parameter).type_reference,
                    REFLECT,
                    "TypeSchema",
                ) && named(state.return_type, LAYOUT, "AccessPlan")
            }
            _ => false,
        };
        if !valid {
            return None;
        }
        Some((
            items.state_parameter(parameters[0]).name.as_str(syntax),
            items.statements(state.statements),
        ))
    }
    fn node(&self, value: ExpressionHandle) -> Option<&'ctx ExpressionNode> {
        value
            .is_valid()
            .then(|| self.0.syntax.expressions.expression(value))
    }
    fn result(&self, statement: StatementHandle) -> Option<ExpressionHandle> {
        let statements = &self.0.syntax.statements;
        match statements.statement(statement) {
            StatementNode::Expression(value) => Some(*value),
            StatementNode::Transition(transition_handle) => {
                let transition = statements.transition(*transition_handle);
                match statements.transition_target(transition.target) {
                    TransitionTargetNode::Value(value) => Some(*value),
                    TransitionTargetNode::Named(_) | TransitionTargetNode::Terminal => None,
                }
            }
            StatementNode::Assembly(_)
            | StatementNode::RootBinding(_)
            | StatementNode::AssemblyFact(_)
            | StatementNode::Assignment(_)
            | StatementNode::Call(_)
            | StatementNode::ProofOutputBindingStatement(_)
            | StatementNode::LocalData(_)
            | StatementNode::Dispatch(_)
            | StatementNode::AuthoredAssembly(_) => None,
        }
    }
    fn name(&self, value: ExpressionHandle) -> Option<&'ctx [Identifier]> {
        let ExpressionNode::Name {
            members,
            application: None,
        } = self.node(value)?
        else {
            return None;
        };
        Some(self.0.syntax.expressions.identifier_path_members(*members))
    }
    fn local(&self, value: ExpressionHandle, expected: &str) -> Option<()> {
        let [name] = self.name(value)? else {
            return None;
        };
        (name.as_str(self.0.syntax) == expected).then_some(())
    }
    fn integer(&self, value: ExpressionHandle) -> Option<u64> {
        let ExpressionNode::Integer(number) = self.node(value)? else {
            return None;
        };
        number.value_u64()
    }
    fn boolean(&self, value: ExpressionHandle) -> Option<bool> {
        let ExpressionNode::Boolean(boolean) = self.node(value)? else {
            return None;
        };
        Some(*boolean)
    }
    fn fields<const COUNT: usize>(
        &self,
        value: ExpressionHandle,
        constructor: &str,
        names: [&str; COUNT],
    ) -> Option<[ExpressionHandle; COUNT]> {
        let ExpressionNode::StructLiteral(literal_handle) = self.node(value)? else {
            return None;
        };
        let literal = self.0.syntax.expressions.struct_literal(*literal_handle);
        if !library_member(
            self.0,
            std::slice::from_ref(&literal.constructor_name),
            LAYOUT,
            constructor,
        ) || literal.zero_omitted_fields
        {
            return None;
        }
        let fields = self.0.syntax.expressions.struct_fields(literal.fields);
        if fields.len() != COUNT {
            return None;
        }
        let mut values = [ExpressionHandle::default(); COUNT];
        for (value, name) in values.iter_mut().zip(names) {
            *value = fields
                .iter()
                .find(|field| field.name.as_str(self.0.syntax) == name)?
                .value;
        }
        Some(values)
    }
    fn arguments(
        &self,
        value: ExpressionHandle,
        module: &[&str],
        member: &str,
    ) -> Option<&'ctx [ExpressionHandle]> {
        let ExpressionNode::Call(call) = self.node(value)? else {
            return None;
        };
        if !library_member(self.0, self.name(call.callee)?, module, member)
            || !call.machine_arguments.is_empty()
        {
            return None;
        }
        Some(self.0.syntax.expressions.expression_handles(call.arguments))
    }
    fn borrow(
        &self,
        value: ExpressionHandle,
        access: language_core::ReferenceAccess,
        name: &str,
    ) -> Option<()> {
        let ExpressionNode::Borrow(borrow) = self.node(value)? else {
            return None;
        };
        (access == borrow.access).then_some(())?;
        self.local(borrow.target, name)
    }
    fn variant(&self, value: ExpressionHandle, owner: &str, case: &str) -> Option<()> {
        let path = self.name(value)?;
        let (last, base) = path.split_last()?;
        (last.as_str(self.0.syntax) == case && library_member(self.0, base, LAYOUT, owner))
            .then_some(())
    }
    fn layout(&self, data: &DataDefinition) -> Option<LayoutPlanReport> {
        let fields = self.0.syntax.items.data_members(data.members);
        let syntax = self.0.syntax;
        let (parameter, [local, assignments @ .., result]) = self.body("Layout")? else {
            return None;
        };
        let StatementNode::LocalData(array_handle) = syntax.statements.statement(*local) else {
            return None;
        };
        let array = syntax.statements.local_data(*array_handle);
        if !array.is_mutable
            || array.initial_value.is_valid()
            || assignments.len() != fields.len()
            || fields.is_empty()
        {
            return None;
        }
        let array_name = array.name.as_str(syntax);
        if !array.type_reference.is_valid() {
            return None;
        }
        let TypeReferenceNode::FixedArray {
            element_type,
            length: syntax_trees::types::FixedArrayLength::Literal(capacity),
        } = syntax.type_references.type_reference(array.type_reference)
        else {
            return None;
        };
        let TypeReferenceNode::Named(element) =
            syntax.type_references.type_reference(*element_type)
        else {
            return None;
        };
        // `FixedLayout` plans allocate a fixed 64-entry `FieldEntry` scratch array.
        if *capacity != 64
            || *capacity < fields.len()
            || !library_member(self.0, std::slice::from_ref(element), LAYOUT, "FieldEntry")
        {
            return None;
        }
        let [entries, count, size, dynamic, align] = self.fields(
            self.result(*result)?,
            "LayoutPlan",
            [
                "entries",
                "entry_count",
                "size_fixed",
                "size_is_dynamic",
                "align",
            ],
        )?;
        self.local(entries, array_name)?;
        let size = self.integer(size)?;
        let align = self.integer(align)?;
        if !align.is_power_of_two()
            || !size.is_multiple_of(align)
            || self.boolean(dynamic)?
            || self.integer(count)? != fields.len() as u64
        {
            return None;
        }
        let mut offsets = Vec::new();
        let mut entries = Vec::new();
        for (slot, (&statement, field)) in assignments.iter().zip(fields).enumerate() {
            let StatementNode::Assignment(assignment) = syntax.statements.statement(statement)
            else {
                return None;
            };
            let ExpressionNode::Indexed(target) = self.node(assignment.target)? else {
                return None;
            };
            self.local(target.collection, array_name)?;
            let [key, representation] =
                self.fields(assignment.value, "FieldEntry", ["key", "representation"])?;
            let ExpressionNode::Member(key_handle) = self.node(key)? else {
                return None;
            };
            let key = syntax.expressions.member(*key_handle);
            let ExpressionNode::Indexed(source) = self.node(key.receiver)? else {
                return None;
            };
            let ExpressionNode::Member(collection_handle) = self.node(source.collection)? else {
                return None;
            };
            let collection = syntax.expressions.member(*collection_handle);
            self.local(collection.receiver, parameter)?;
            if key.member.as_str(syntax) != "key"
                || collection.member.as_str(syntax) != "fields"
                || self.integer(source.index)? != slot as u64
                || self.integer(target.index)? != slot as u64
            {
                return None;
            }
            let [offset] = self.fields(representation, "FieldPlan::At", ["offset"])?;
            let offset = self.integer(offset)?;
            let DataMember::Field(field) = field else {
                return None;
            };
            offsets.push(offset);
            entries.push(LayoutFieldEntryReport {
                field: field.name.as_str(syntax).into(),
                member_identity: None,
                placement: LayoutPlacementReport::At { offset },
            });
        }
        Some(LayoutPlanReport {
            schema_report_fingerprint: Self::schema_fingerprint(syntax, data)?,
            entries,
            offsets: Some(offsets),
            size: Some(size),
            align,
        })
    }
}

#[cfg(test)]
#[test]
fn refined_schema_keeps_field_identity_and_rejects_invalid_placements() {
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::item::{DataField, ProofFact};
    let mut syntax = SyntaxTrees::new(source_text::SourceId(1));
    let type_reference = syntax
        .type_references
        .insert_named(Identifier::generated("u32"));
    let [first, _] = ["zeta", "alpha"].map(|name| {
        syntax
            .items
            .append_data_member(DataMember::Field(DataField {
                name: Identifier::generated(name),
                type_reference,
                ..Default::default()
            }))
    });
    let mut data = DataDefinition {
        name: Identifier::generated("Subject"),
        members: arena::HandleSpan::from_parts(first, 2),
        is_public: true,
        supply_mode: Default::default(),
        lifetime_parameters: Vec::new(),
        type_parameters: Default::default(),
        generic_instance: None,
        properties: Default::default(),
        quotient: None,
        access_policy: None,
        requires_facts: Default::default(),
    };
    let fingerprint = Plan::schema_fingerprint(&syntax, &data).unwrap();
    let predicate = syntax.expressions.insert(ExpressionNode::Boolean(false));
    let fact = syntax
        .items
        .append_proof_fact(ProofFact::Expression(predicate));
    data.requires_facts = arena::HandleSpan::from_parts(fact, 1);
    assert_eq!(Plan::schema_fingerprint(&syntax, &data), Some(fingerprint));
    let bind = |owner: u32, fields: &[&str]| {
        bind_fields(
            &syntax,
            1,
            &data,
            &PreparedPolicy {
                placed: true,
                symbol: 1,
                plan: AccessPolicyPlan {
                    issuance: Issuance::Unrestricted,
                    readers: Vec::new(),
                    writers: Vec::new(),
                    consumers: Vec::new(),
                    auto_cleanup: None,
                    observations: fields
                        .iter()
                        .map(|field| {
                            (
                                PolicyRegion::Field {
                                    owner,
                                    field: (*field).into(),
                                },
                                None,
                            )
                        })
                        .collect(),
                },
            },
        )
    };
    let bound = bind(1, &["alpha", "zeta"]).unwrap();
    assert_eq!((bound[0].slot, bound[1].slot), (1, 0));
    assert!(bind(1, &["alpha", "alpha"]).is_none());
    assert!(bind(1, &["absent"]).is_none());
    assert!(bind(2, &["alpha"]).is_none());
    assert!(
        matches!(syntax.items.proof_facts(data.requires_facts), [ProofFact::Expression(value)] if *value == predicate)
    );

    let numbered = syntax
        .items
        .append_data_member(DataMember::Field(DataField {
            identity: Some(1),
            name: Identifier::generated("zeta"),
            type_reference,
            ..Default::default()
        }));
    data.members = arena::HandleSpan::from_parts(numbered, 1);
    assert!(Plan::schema_fingerprint(&syntax, &data).is_none());
}
