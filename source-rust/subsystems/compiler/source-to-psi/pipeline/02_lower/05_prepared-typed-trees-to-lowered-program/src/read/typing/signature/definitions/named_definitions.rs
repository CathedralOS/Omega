//! A named mathematical value is a transparent function in the same kernel
//! signature as data and proofs. The kernel checks its body against the
//! written result even when no other declaration applies the function.
use super::*;
use crate::read::mathematics::{is_level_type_reference, sort_level};
use crate::source_state::data::TypeParameterKind;
use crate::source_state::expression::{
    ExpressionHandle, ExpressionNode, StaticMachineArgument, TableCallExpression,
};
use crate::source_state::mathematical::{
    MathematicalBody, MathematicalType, MathematicalTypeHandle,
};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use symbols::{BuiltinTypeAtom, FixedCoreDeclaration};

#[derive(Clone)]
pub(super) struct NamedBinder {
    pub(super) symbol: SymbolHandle,
    pub(super) ty: TermHandle,
    pub(super) binding: NamedBinding,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum NamedBinding {
    Parameter,
    Field(
        arena::Handle<crate::source_state::expression::CompletedValueCapture>,
        ExpressionHandle,
    ),
    // The kernel places the recursive result after the constructor fields.
    // The positions here are counted from the outside of the branch telescope.
    RecursiveResult {
        definition: SymbolHandle,
        subject: usize,
        field: usize,
        parameters: usize,
        strict: bool,
    },
}

impl Converter<'_, '_> {
    pub(super) fn named_definition(&mut self, id: MachineId, symbol: SymbolHandle) -> Checked<u32> {
        let (position, declaration) = self
            .program
            .mathematical_definition(symbol)
            .ok_or_else(|| reject_signature(id, "mathematical value without a definition"))?;
        match self.named_definitions[position] {
            Read::Unread => {}
            Read::Function(entry) => return Ok(entry),
            _ => {
                return Err(reject_signature(
                    id,
                    "recursive or refused mathematical definition",
                ));
            }
        }
        self.named_definitions[position] = Read::Reading;
        let result = self.lower_named_definition(id, declaration);
        self.named_definitions[position] = match result {
            Ok(entry) => Read::Function(entry),
            Err(_) => Read::Refused,
        };
        result
    }

    fn lower_named_definition(
        &mut self,
        id: MachineId,
        declaration: &crate::source_state::mathematical::MathematicalDefinition,
    ) -> Checked<u32> {
        let typed = self.program.typed;
        let symbol = declaration.symbol;
        let (levels, mut scope) = self.named_binders(
            id,
            typed
                .data_type_parameters
                .span_or_empty(declaration.binders),
        )?;
        for formal in typed.mathematical_parameters(declaration.parameters) {
            let ty = self.named_type(id, &mut scope, &levels, formal.ty)?;
            scope.push(NamedBinder {
                symbol: formal.symbol,
                ty,
                binding: NamedBinding::Parameter,
            });
        }
        let mut ty = self.named_type(id, &mut scope, &levels, declaration.result)?;
        let mut term = match declaration.body {
            MathematicalBody::Definition(body) => match typed.expression_table.expression(body) {
                ExpressionNode::Match(matched) => self.named_match(
                    id,
                    &scope,
                    &levels,
                    (body, *matched),
                    Some(ty),
                    Some(symbol),
                )?,
                _ => self.named_term(id, &scope, &levels, body, Some(ty))?,
            },
            MathematicalBody::DependentArrow { binders, body } => {
                let outer = scope.len();
                for binder in typed.mathematical_parameters(binders) {
                    let domain = self.named_type(id, &mut scope, &levels, binder.ty)?;
                    scope.push(NamedBinder {
                        symbol: binder.symbol,
                        ty: domain,
                        binding: NamedBinding::Parameter,
                    });
                }
                let mut conclusion = self.named_term(id, &scope, &levels, body, None)?;
                for binder in scope.drain(outer..).rev() {
                    conclusion = self.signature.arena.insert(Term::Pi {
                        domain: binder.ty,
                        codomain: conclusion,
                    });
                }
                conclusion
            }
            MathematicalBody::Assumption => {
                return Err(reject_signature(
                    id,
                    "mathematical value without a term body",
                ));
            }
        };
        for binding in scope.into_iter().rev() {
            let domain = binding.ty;
            ty = self.signature.arena.insert(Term::Pi {
                domain,
                codomain: ty,
            });
            term = self
                .signature
                .arena
                .insert(Term::Lambda { domain, body: term });
        }
        Ok(self.push(
            Declaration::definition(levels.len() as u32, ty, term),
            SignatureEntryKind::Function {
                machine: symbol,
                cases: None,
            },
            self.name(symbol),
        ))
    }

    pub(super) fn named_binders<'a>(
        &mut self,
        id: MachineId,
        binders: impl IntoIterator<Item = &'a crate::source_state::data::TypeParameter>,
    ) -> Checked<(Vec<SymbolHandle>, Vec<NamedBinder>)> {
        let typed = self.program.typed;
        let mut levels = Vec::new();
        let mut scope = Vec::new();
        for binder in binders {
            // Multiplicity governs stored values. In the kernel a type parameter
            // stays arbitrary, including when its source arguments must be copyable.
            if binder.kind != TypeParameterKind::Type && binder.bounds != Default::default() {
                return Err(reject_signature(
                    id,
                    "mathematical type binder with ownership bounds",
                ));
            }
            let domain = match binder.kind {
                TypeParameterKind::Value { type_reference }
                    if is_level_type_reference(typed, type_reference) =>
                {
                    levels.push(binder.symbol);
                    continue;
                }
                TypeParameterKind::Type => self
                    .signature
                    .arena
                    .insert(Term::Sort(Sort::Type(Level::Constant(0)))),
                TypeParameterKind::Value { type_reference }
                | TypeParameterKind::Const { type_reference } => {
                    self.named_reference(id, &scope, &levels, type_reference)?
                }
                _ => {
                    return Err(reject_signature(
                        id,
                        "mathematical definition with operational binders",
                    ));
                }
            };
            scope.push(NamedBinder {
                symbol: binder.symbol,
                ty: domain,
                binding: NamedBinding::Parameter,
            });
        }
        Ok((levels, scope))
    }

    pub(super) fn named_type(
        &mut self,
        id: MachineId,
        scope: &mut Vec<NamedBinder>,
        levels: &[SymbolHandle],
        ty: MathematicalTypeHandle,
    ) -> Checked<TermHandle> {
        let typed = self.program.typed;
        match typed.mathematical_type(ty) {
            MathematicalType::Ordinary(reference) => {
                self.named_reference(id, scope, levels, *reference)
            }
            MathematicalType::Arrow {
                binder,
                domain,
                codomain,
            } => {
                let domain = self.named_type(id, scope, levels, *domain)?;
                scope.push(NamedBinder {
                    symbol: binder.unwrap_or_else(SymbolHandle::invalid),
                    ty: domain,
                    binding: NamedBinding::Parameter,
                });
                let codomain = self.named_type(id, scope, levels, *codomain);
                scope.pop();
                let codomain = codomain?;
                Ok(self.signature.arena.insert(Term::Pi { domain, codomain }))
            }
            MathematicalType::Application { callee, arguments } => {
                let mut function = self.named_type(id, scope, levels, *callee)?;
                for &argument in typed.expression_table.expression_handles(*arguments) {
                    let argument = self.named_term(id, scope, levels, argument, None)?;
                    function = self
                        .signature
                        .arena
                        .insert(Term::Apply { function, argument });
                }
                Ok(function)
            }
        }
    }

    pub(super) fn named_reference(
        &mut self,
        id: MachineId,
        scope: &[NamedBinder],
        levels: &[SymbolHandle],
        reference: TypeReferenceHandle,
    ) -> Checked<TermHandle> {
        let typed = self.program.typed;
        if let Some((sort, argument)) = typed.mathematical_sort_argument(reference) {
            let level = sort_level(typed, argument, levels)
                .ok_or_else(|| reject_signature(id, "unbound mathematical universe level"))?;
            return Ok(self.signature.arena.insert(Term::Sort(
                if sort == FixedCoreDeclaration::Type {
                    Sort::Type(level)
                } else {
                    Sort::Strict(level)
                },
            )));
        }
        if !typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            return Err(foreign_signature(id, "missing mathematical type reference"));
        }
        if let TypeReferenceNode::Generic {
            base_symbol,
            arguments,
            lifetime_arguments,
            ..
        } = typed.type_reference_table.type_reference(reference)
            && lifetime_arguments.is_empty()
        {
            return self.named_data_type(
                id,
                scope,
                levels,
                *base_symbol,
                typed
                    .type_reference_table
                    .type_reference_handles(*arguments),
            );
        }
        let TypeReferenceNode::Named { symbol, .. } =
            typed.type_reference_table.type_reference(reference)
        else {
            return Err(reject_signature(
                id,
                "unsupported type in mathematical value definition",
            ));
        };
        self.named_type_symbol(id, scope, *symbol)
    }

    fn named_type_symbol(
        &mut self,
        id: MachineId,
        scope: &[NamedBinder],
        symbol: SymbolHandle,
    ) -> Checked<TermHandle> {
        if self.program.typed.symbols.builtin_type_atom(symbol) == Some(BuiltinTypeAtom::Bool) {
            let entry = self.boolean(id)?;
            return Ok(self.constant(entry));
        }
        if let Some(atom) = self.program.typed.symbols.builtin_type_atom(symbol) {
            let scalar = crate::read::types::atom_type(atom, id)?;
            return self
                .value_ty(id, ValueType::plain(scalar))
                .map(|(ty, _)| ty);
        }
        if let Some(data) = self.program.typed.unique_data_definition_by_symbol(symbol) {
            // Even a declaration with no type parameters can retain its source
            // application. Its declaration tells us whether arguments are due.
            if data.type_parameters.is_empty()
                && let Some((record, _)) = self
                    .program
                    .record_sources
                    .iter()
                    .find(|(_, source)| source.declaration == symbol)
            {
                let entry = self.data(id, record)?;
                return Ok(self.constant(entry));
            }
            return self.named_data_type(id, scope, &[], symbol, &[]);
        }
        if !scope.iter().any(|binder| binder.symbol == symbol)
            && let Some(position) = self
                .program
                .mathematical_type_binders
                .iter()
                .position(|binder| *binder == symbol)
        {
            // A specialization inside an open machine retains that machine's
            // rigid carrier. It is a signature assumption, not a free variable
            // in the mathematical definition's own telescope.
            return self
                .ty(
                    id,
                    ValueType::Rigid(terminal_check_tables::values::RigidType(index(
                        id, position,
                    )?)),
                )
                .map(|(ty, _)| ty);
        }
        self.named_variable(id, scope, symbol)
    }

    fn named_variable(
        &mut self,
        id: MachineId,
        scope: &[NamedBinder],
        symbol: SymbolHandle,
    ) -> Checked<TermHandle> {
        scope
            .iter()
            .rev()
            .position(|binder| {
                binder.symbol == symbol
                    && binder.binding == NamedBinding::Parameter
                    && symbol.is_valid()
            })
            .map(|index| self.variable(index as u32))
            .ok_or_else(|| {
                reject_signature(id, "unbound variable in mathematical value definition")
            })
    }

    pub(super) fn named_term(
        &mut self,
        id: MachineId,
        scope: &[NamedBinder],
        levels: &[SymbolHandle],
        expression: ExpressionHandle,
        expected: Option<TermHandle>,
    ) -> Checked<TermHandle> {
        let typed = self.program.typed;
        let node = typed.expression_table.expression(expression);
        let (symbol, call) = match node {
            ExpressionNode::StructLiteral(literal) => {
                return self.named_constructor(id, scope, levels, literal, expected);
            }
            ExpressionNode::Match(matched) => {
                return self.named_match(id, scope, levels, (expression, *matched), expected, None);
            }
            ExpressionNode::Member(member) => {
                if let ExpressionNode::SavedSubject(saved) =
                    typed.expression_table.expression(member.receiver)
                {
                    let field = member.selection.field_symbol();
                    let position = scope
                        .iter()
                        .rev()
                        .position(|binder| {
                            binder.binding == NamedBinding::Field(saved.capture, saved.pattern_head)
                                && binder.symbol == field
                        })
                        .ok_or_else(|| {
                            reject_signature(
                                id,
                                "field is not bound by the current mathematical match arm",
                            )
                        })?;
                    return Ok(self.variable(index(id, position)?));
                }
                let receiver = self.named_term(id, scope, levels, member.receiver, None)?;
                let context = self.term_context(
                    index(id, levels.len())?,
                    scope.iter().map(|binder| binder.ty),
                );
                let ty = mathematical_kernel::infer_type(
                    &mut self.signature.arena,
                    &context,
                    receiver,
                    &mut Default::default(),
                )
                .map_err(|_| reject_signature(id, "mathematical field needs its receiver type"))?;
                let mut head = ty;
                while let Term::Apply { function, .. } = self.signature.arena.get(head) {
                    head = function;
                }
                let Term::Constant {
                    declaration,
                    levels,
                } = self.signature.arena.get(head)
                else {
                    return Err(reject_signature(
                        id,
                        "mathematical field needs its nominal record type",
                    ));
                };
                if !levels.is_empty() {
                    return Err(reject_signature(
                        id,
                        "mathematical record has unspent universe arguments",
                    ));
                }
                if let Some((symbol, _)) = self
                    .named_records
                    .iter()
                    .find(|(_, entry)| *entry == Some(declaration))
                {
                    let data =
                        typed
                            .unique_data_definition_by_symbol(*symbol)
                            .ok_or_else(|| {
                                foreign_signature(
                                    id,
                                    "mathematical field has no record declaration",
                                )
                            })?;
                    let fields = typed.data_members(data);
                    let position = fields.iter().position(|field| matches!(field,
                        crate::source_state::data::DataMember::Field(field) if field.symbol == member.selection.field_symbol()))
                        .ok_or_else(|| reject_signature(id, "mathematical field belongs to another record"))?;
                    return Ok(self.signature.arena.tuple_component(
                        receiver,
                        position,
                        fields.len(),
                    ));
                }
                let record = self
                    .data
                    .iter()
                    .find_map(|(record, entry)| (*entry == declaration).then_some(*record))
                    .ok_or_else(|| {
                        foreign_signature(id, "mathematical field has no record declaration")
                    })?;
                let source = self.program.record_source(id, record)?;
                let position = source
                    .fields
                    .iter()
                    .position(|field| *field == member.selection.field_symbol())
                    .ok_or_else(|| {
                        reject_signature(id, "mathematical field belongs to another record")
                    })?;
                return self.component(id, declaration, receiver, position);
            }
            ExpressionNode::Name(name) if name.static_application.is_valid() => {
                let argument = typed
                    .expression_table
                    .static_member(name.static_application)
                    .ok_or_else(|| {
                        foreign_signature(id, "mathematical type without its static application")
                    })?;
                return self.named_static_type(id, scope, levels, argument);
            }
            ExpressionNode::Name(name) => (name.symbol, None),
            ExpressionNode::Boolean(value) => {
                return Ok(self.signature.arena.insert(if *value {
                    Term::TwoOne
                } else {
                    Term::TwoZero
                }));
            }
            ExpressionNode::Call(call)
                if !call.receiver.is_valid()
                    && call.evidence_arguments.is_empty()
                    && call.runtime_call.is_none()
                    && !call.requirement_application.is_valid()
                    && !call.build_selection.is_valid()
                    && !call.operational_acknowledgement.acknowledges_block
                    && !call.operational_acknowledgement.acknowledges_suspend =>
            {
                (call.target_symbol, Some(call))
            }
            _ => {
                return Err(reject_signature(
                    id,
                    "unsupported expression in mathematical value definition",
                ));
            }
        };
        if typed.symbols.fixed_core_declaration_for_symbol(symbol)
            == Some(FixedCoreDeclaration::Identity)
        {
            let call = call
                .ok_or_else(|| reject_signature(id, "identity needs a type and both endpoints"))?;
            let [argument] = call.machine_arguments.as_ref() else {
                return Err(reject_signature(id, "identity needs its carrier type"));
            };
            let [left, right] = typed.expression_table.expression_handles(call.arguments) else {
                return Err(reject_signature(id, "identity needs both endpoints"));
            };
            let carrier = self.named_type_argument(id, scope, levels, argument)?;
            let left = self.named_term(id, scope, levels, *left, Some(carrier))?;
            let right = self.named_term(id, scope, levels, *right, Some(carrier))?;
            return Ok(self.signature.arena.insert(Term::Id {
                ty: carrier,
                left,
                right,
            }));
        }
        if let Some(call) = call && scope.iter().any(|binder|
            matches!(binder.binding, NamedBinding::RecursiveResult { definition, .. } if definition == symbol))
        {
            return self.named_recursive_call(id, scope, levels, symbol, call);
        }
        let mut term = if scope.iter().any(|binder| binder.symbol == symbol) {
            if call.is_some_and(|call| !call.machine_arguments.is_empty()) {
                return Err(reject_signature(
                    id,
                    "static argument on a bound mathematical function",
                ));
            }
            self.named_variable(id, scope, symbol)?
        } else {
            let arguments = call.map_or(&[][..], |call| &call.machine_arguments);
            self.named_application(id, scope, levels, symbol, arguments)?
        };
        if let Some(call) = call {
            for argument in typed.expression_table.expression_handles(call.arguments) {
                let argument = self.named_term(id, scope, levels, *argument, None)?;
                term = self.signature.arena.insert(Term::Apply {
                    function: term,
                    argument,
                });
            }
        }
        Ok(term)
    }

    fn named_static_type(
        &mut self,
        id: MachineId,
        scope: &[NamedBinder],
        levels: &[SymbolHandle],
        argument: &StaticMachineArgument,
    ) -> Checked<TermHandle> {
        let typed = self.program.typed;
        if let Some(fixed @ (FixedCoreDeclaration::Box | FixedCoreDeclaration::Squash)) = typed
            .symbols
            .fixed_core_declaration_for_symbol(argument.symbol)
        {
            let Some([inner]) = argument
                .application
                .as_ref()
                .map(|applied| applied.arguments.as_ref())
            else {
                return Err(reject_signature(
                    id,
                    "foundation type needs exactly one argument",
                ));
            };
            let ty = self.named_static_type(id, scope, levels, inner)?;
            return Ok(self.signature.arena.insert(match fixed {
                FixedCoreDeclaration::Box => Term::Box { ty },
                _ => Term::Squash { ty },
            }));
        }
        if typed
            .type_reference_table
            .contains_type_reference(argument.type_reference)
            && let TypeReferenceNode::ConstExpression(expression) = typed
                .type_reference_table
                .type_reference(argument.type_reference)
        {
            return self.named_term(id, scope, levels, *expression, None);
        }
        self.named_type_argument(id, scope, levels, argument)
    }

    pub(super) fn named_argument_bounds(
        &self,
        id: MachineId,
        binder: &crate::source_state::data::TypeParameter,
        reference: TypeReferenceHandle,
    ) -> Checked<()> {
        use crate::source_state::static_operand_binding::{Stop, type_argument_meets_bounds};
        let typed = self.program.typed;
        if binder.bounds == Default::default() {
            return Ok(());
        }
        if !typed.contains_type_reference(reference) {
            return Err(reject_signature(
                id,
                "bounded mathematical parameter needs its source type argument",
            ));
        }
        type_argument_meets_bounds(typed, binder, reference).map_err(|stop| match stop {
            Stop::Rejected(detail) => {
                crate::reject(id, self.program.declared_at(binder.symbol), detail)
            }
            Stop::Unserved(detail) => {
                crate::reject(id, self.program.declared_at(binder.symbol), detail)
            }
            Stop::Defect(detail) => foreign_signature(id, detail),
        })
    }

    fn named_type_argument(
        &mut self,
        id: MachineId,
        scope: &[NamedBinder],
        levels: &[SymbolHandle],
        argument: &StaticMachineArgument,
    ) -> Checked<TermHandle> {
        if argument.type_reference.is_valid() {
            self.named_reference(id, scope, levels, argument.type_reference)
        } else {
            self.named_type_symbol(id, scope, argument.symbol)
        }
    }

    fn named_application(
        &mut self,
        id: MachineId,
        scope: &[NamedBinder],
        levels: &[SymbolHandle],
        symbol: SymbolHandle,
        arguments: &[StaticMachineArgument],
    ) -> Checked<TermHandle> {
        let entered = self.program.entered_machine(symbol);
        if let Some((machine, _)) = self.program.symbols.iter().find(|(_, known)| {
            **known == symbol
                || entered
                    .is_some_and(|target| self.program.entered_machine(**known) == Some(target))
        }) {
            if arguments.is_empty() {
                let entry = self.function(machine)?;
                return Ok(self.constant(entry));
            }
            let entry = self.named_machine_family(id, machine, arguments.len())?;
            let values = arguments
                .iter()
                .map(|argument| self.named_type_argument(id, scope, levels, argument))
                .collect::<Checked<Vec<_>>>()?;
            let function = self.constant(entry);
            return Ok(self.signature.arena.apply_arguments(function, &values));
        }
        let entry = self.named_definition(id, symbol)?;
        let (applied_levels, values) =
            self.named_arguments(id, scope, levels, symbol, arguments)?;
        let constant = self.signature.arena.insert(Term::Constant {
            declaration: entry,
            levels: applied_levels,
        });
        Ok(self.signature.arena.apply_arguments(constant, &values))
    }

    /// An open machine is already checked at fresh, rigid carrier types.
    /// Abstract those carriers in its ordinary kernel definition, so a
    /// mathematical function can apply it to its own type variables.
    fn named_machine_family(
        &mut self,
        id: MachineId,
        machine: MachineId,
        arity: usize,
    ) -> Checked<u32> {
        let typed = self.program.typed;
        let symbol = self.program.machine_symbol(machine)?;
        let declared = typed
            .machine_by_symbol(symbol)
            .ok_or_else(|| foreign_signature(id, "mathematical machine lost its declaration"))?;
        let parameters = typed.machine_type_parameters(declared);
        if parameters.len() != arity
            || parameters.is_empty()
            || parameters
                .iter()
                .any(|parameter| parameter.kind != TypeParameterKind::Type)
        {
            return Err(reject_signature(
                id,
                "mathematical machine has another static telescope",
            ));
        }
        if let Some((_, entry)) = self
            .named_machine_families
            .iter()
            .find(|(known, _)| *known == machine)
        {
            return Ok(*entry);
        }
        let entry = self.function(machine)?;
        let mut selected = Vec::with_capacity(parameters.len());
        for parameter in parameters {
            let position = self
                .program
                .mathematical_type_binders
                .iter()
                .position(|symbol| *symbol == parameter.symbol)
                .ok_or_else(|| {
                    foreign_signature(id, "mathematical machine lost its rigid type binder")
                })?;
            let (_, ty) = self.ty(
                id,
                ValueType::Rigid(terminal_check_tables::values::RigidType(index(
                    id, position,
                )?)),
            )?;
            selected.push(ty);
        }
        let declaration = mathematical_kernel::abstract_definition_parameters(
            &mut self.signature.arena,
            &self.signature.declarations,
            &selected,
            entry,
            &mut Default::default(),
        )
        .map_err(|why| {
            let mut refusal = reject_signature(
                id,
                "mathematical machine cannot abstract its type parameters",
            );
            refusal.detail.push_str(&format!(": {why}"));
            refusal
        })?;
        let entry = self.push(
            declaration,
            SignatureEntryKind::Function {
                machine: symbol,
                cases: None,
            },
            self.name(symbol),
        );
        self.named_machine_families.push((machine, entry));
        Ok(entry)
    }

    fn named_arguments(
        &mut self,
        id: MachineId,
        scope: &[NamedBinder],
        levels: &[SymbolHandle],
        symbol: SymbolHandle,
        arguments: &[StaticMachineArgument],
    ) -> Checked<(Vec<Level>, Vec<TermHandle>)> {
        let typed = self.program.typed;
        let (_, definition) = self
            .program
            .mathematical_definition(symbol)
            .ok_or_else(|| reject_signature(id, "unbound mathematical definition"))?;
        let binders = typed.data_type_parameters.span_or_empty(definition.binders);
        let level_binders: Vec<_> = binders
            .iter()
            .filter_map(|binder| match binder.kind {
                TypeParameterKind::Value { type_reference }
                    if is_level_type_reference(typed, type_reference) =>
                {
                    Some(binder.symbol)
                }
                _ => None,
            })
            .collect();
        let leading_levels = binders
            .iter()
            .take_while(|binder| level_binders.contains(&binder.symbol))
            .count();
        let omitted = binders
            .len()
            .checked_sub(arguments.len())
            .filter(|n| *n <= leading_levels)
            .ok_or_else(|| {
                reject_signature(id, "mathematical definition needs its static arguments")
            })?;
        let mut applied_levels = vec![None; level_binders.len()];
        let mut values = Vec::new();
        for (binder, argument) in binders.iter().skip(omitted).zip(arguments) {
            if let Some(position) = level_binders.iter().position(|&s| s == binder.symbol) {
                let level = argument
                    .const_literal
                    .as_ref()
                    .and_then(|n| u32::try_from(n.value_u64()?).ok())
                    .map(Level::Constant)
                    .or_else(|| {
                        levels
                            .iter()
                            .position(|&s| s == argument.symbol)
                            .map(|i| Level::Parameter(i as u32))
                    })
                    .ok_or_else(|| {
                        reject_signature(id, "unbound level argument to mathematical definition")
                    })?;
                applied_levels[position] = Some(level);
            } else {
                if binder.bounds != Default::default() {
                    let reference = if argument.type_reference.is_valid() {
                        argument.type_reference
                    } else {
                        typed
                            .type_reference_table
                            .find_named_type_reference(argument.symbol)
                            .ok_or_else(|| {
                                reject_signature(
                                    id,
                                    "bounded mathematical parameter needs its source type argument",
                                )
                            })?
                    };
                    self.named_argument_bounds(id, binder, reference)?;
                }
                let domain = self.named_type_argument(id, scope, levels, argument)?;
                values.push(domain);
                // Elided levels are fixed by the universe of each type argument.
                if let TypeParameterKind::Value { type_reference } = binder.kind
                    && let Some((_, TypeReferenceNode::Named { symbol: level, .. })) =
                        typed.mathematical_sort_argument(type_reference)
                    && let Some(position) =
                        level_binders.iter().take(omitted).position(|s| s == level)
                {
                    let context = self.term_context(
                        index(id, levels.len())?,
                        scope.iter().map(|binder| binder.ty),
                    );
                    let actual = mathematical_kernel::infer_sort(
                        &mut self.signature.arena,
                        &context,
                        domain,
                        &mut Default::default(),
                    )
                    .map_err(|_| {
                        reject_signature(
                            id,
                            "cannot infer mathematical universe from type argument",
                        )
                    })?
                    .level();
                    // The first carrier fixes the substitution. The kernel checks every
                    // argument against it using the calculus's equality of levels.
                    applied_levels[position].get_or_insert(actual);
                }
            }
        }
        let applied_levels = applied_levels
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| reject_signature(id, "undetermined mathematical universe level"))?;
        Ok((applied_levels, values))
    }

    pub(super) fn open_strict_result(
        &mut self,
        ty: TermHandle,
        boxed: TermHandle,
        scrutinee: TermHandle,
    ) -> TermHandle {
        let body = shift(&mut self.signature.arena, ty, 0, 1);
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: boxed,
            body,
        });
        let value = self.variable(0);
        let body = self.signature.arena.insert(Term::Lambda {
            domain: ty,
            body: value,
        });
        self.signature.arena.insert(Term::BoxElim {
            motive,
            body,
            scrutinee,
        })
    }

    fn named_recursive_call(
        &mut self,
        id: MachineId,
        scope: &[NamedBinder],
        levels: &[SymbolHandle],
        symbol: SymbolHandle,
        call: &TableCallExpression,
    ) -> Checked<TermHandle> {
        // The recursor computed this definition at a particular field with
        // the surrounding arguments. Substituting its result for any other
        // call would change the equation the source defines.
        let (universes, mut arguments) =
            self.named_arguments(id, scope, levels, symbol, &call.machine_arguments)?;
        if !universes
            .iter()
            .enumerate()
            .all(|(i, level)| *level == Level::Parameter(i as u32))
        {
            return Err(reject_signature(
                id,
                "recursive mathematical call changes its universes",
            ));
        }
        let table = &self.program.typed.expression_table;
        for &arg in table.expression_handles(call.arguments) {
            arguments.push(self.named_term(id, scope, levels, arg, None)?);
        }
        for (index, binder) in scope.iter().rev().enumerate() {
            let NamedBinding::RecursiveResult {
                definition,
                subject,
                field,
                parameters,
                strict,
            } = binder.binding
            else {
                continue;
            };
            if definition == symbol
                && arguments.len() == parameters
                && arguments.iter().enumerate().all(|(i, argument)| {
                    let position = if i == subject { field } else { i };
                    matches!(self.signature.arena.get(*argument), Term::Variable(v)
                        if v as usize == scope.len() - 1 - position)
                })
            {
                let value = self.variable(index as u32);
                if strict {
                    let boxed = shift(&mut self.signature.arena, binder.ty, 0, index as u32 + 1);
                    let Term::Box { ty } = self.signature.arena.get(boxed) else {
                        return Err(foreign_signature(
                            id,
                            "strict recursive result needs a boxed hypothesis",
                        ));
                    };
                    return Ok(self.open_strict_result(ty, boxed, value));
                }
                return Ok(value);
            }
        }
        Err(reject_signature(
            id,
            "recursive mathematical call must use a recursive field and its original parameters",
        ))
    }
}
