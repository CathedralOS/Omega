/*
    Type work belongs to the demanded computation too. A selected record's
    extent may depend on a constant even when its initializer is never read as
    an expression. Discover that dependency before probe placeholders exist.
*/

use super::{Collector, DependencyWork};
use crate::source_resolved::{
    data::{DataMember, MachineParameterContract, TypeParameter, TypeParameterKind},
    expression::StaticMachineArgument,
    signature::StateParameter,
    types::{FixedArrayLength, TypeConstraint, TypeReference},
};
use arena::{Handle, HandleSpan};
use source_text::SourceSpan;
use symbols::{SymbolHandle, SymbolKind};

impl<'program> Collector<'program, '_> {
    pub(super) fn constant(
        &mut self,
        symbol: SymbolHandle,
        reference: SourceSpan,
    ) -> Result<(), String> {
        let declaration = self.lookup_const(symbol)?;
        let source = self
            .program
            .symbols
            .symbol_source_span(symbol)
            .ok_or("constant dependency lost its declaration source")?;
        if self.deferred_machines.is_none() {
            let dependency = (reference, source);
            if self
                .seen_constants
                .insert((super::span_key(reference), super::span_key(source)))
            {
                self.dependencies.constants.push(dependency);
            }
        }
        if self.follow_dependencies && self.expanded_constants.insert(symbol) {
            if let Some(declared_type) = &declaration.declared_type {
                self.types.push(DependencyWork {
                    value: declared_type,
                    lexical_owner: symbol,
                });
            }
            let initializer = if declaration.authored_initializer.is_valid() {
                declaration.authored_initializer
            } else {
                declaration.initializer
            };
            self.expressions.push(DependencyWork {
                value: initializer,
                lexical_owner: symbol,
            });
            let work = DependencyWork {
                value: initializer,
                lexical_owner: symbol,
            };
            self.initializer_expressions.insert(work);
        }
        Ok(())
    }

    pub(super) fn type_child(&mut self, handle: Handle<TypeReference>) -> Result<(), String> {
        let work = DependencyWork {
            value: handle,
            lexical_owner: self.lexical_owner,
        };
        if !self.follow_dependencies || self.visited_type_children.contains(&work) {
            return Ok(());
        }
        let children = &self.program.tables.declarations.child_type_references;
        if !children.is_valid(handle) {
            return Err("constant dependency has a stale child type reference".to_owned());
        }
        self.visited_type_children.insert(work);
        self.queue_type(children.get(handle));
        Ok(())
    }

    pub(super) fn type_arguments(
        &mut self,
        arguments: HandleSpan<TypeReference>,
    ) -> Result<(), String> {
        if !self.follow_dependencies {
            return Ok(());
        }
        let children = self.program.child_type_references(arguments);
        if children.len() != arguments.len() {
            return Err("constant dependency has stale type arguments".to_owned());
        }
        for argument in arguments.handles() {
            self.type_child(argument)?;
        }
        Ok(())
    }

    pub(super) fn type_reference(
        &mut self,
        reference: &'program TypeReference,
    ) -> Result<(), String> {
        match reference {
            TypeReference::AliasUse {
                expansion,
                application,
                ..
            } => {
                self.queue_type(expansion);
                self.queue_type(application);
            }
            TypeReference::Callable { contract, .. } => {
                let row = self
                    .program
                    .tables
                    .declarations
                    .runtime_callable_contracts
                    .get(*contract);
                self.signature(&row.signature)?;
            }
            TypeReference::Reference(reference) => self.type_child(reference.referee)?,
            TypeReference::Slice(reference) => self.type_child(reference.element_type)?,
            TypeReference::FixedArray(array) => {
                self.type_child(array.element_type)?;
                match &array.length {
                    FixedArrayLength::ConstParameter { symbol, name }
                        if self.program.symbols.get(*symbol).kind == SymbolKind::Const =>
                    {
                        self.constant(*symbol, name.source_span())?;
                    }
                    FixedArrayLength::Expression(value) => self.type_child(*value)?,
                    FixedArrayLength::ConstCall { machine, name } => {
                        self.call(*machine, name.source_span())?;
                    }
                    FixedArrayLength::ConstParameter { .. } | FixedArrayLength::Literal(_) => {}
                }
            }
            TypeReference::Constrained(reference) => {
                self.type_child(reference.base_type)?;
                let constraints = self
                    .program
                    .tables
                    .types
                    .constraints
                    .span_or_empty(reference.constraints);
                if constraints.len() != reference.constraints.len() {
                    return Err("constant dependency has stale type constraints".to_owned());
                }
                for constraint in constraints {
                    match constraint {
                        TypeConstraint::Domain(domain) => self.type_arguments(domain.arguments)?,
                        TypeConstraint::Named(_) | TypeConstraint::ArithmeticDomain(_) => {}
                    }
                }
            }
            TypeReference::Generic(application) => {
                self.type_declaration(application.base_symbol)?;
                self.type_arguments(application.arguments)?;
            }
            TypeReference::Named { symbol, name, .. }
                if self.program.symbols.get(*symbol).kind == SymbolKind::Const =>
            {
                self.constant(*symbol, name.source_span())?;
            }
            TypeReference::Named { symbol, .. } => {
                self.type_declaration(*symbol)?;
            }
            TypeReference::ConstExpression(expression) => {
                self.queue_expression(expression.expression)
            }
            TypeReference::Unit => {}
        }
        Ok(())
    }

    pub(super) fn type_declaration(&mut self, symbol: SymbolHandle) -> Result<(), String> {
        let previous = self.lexical_owner;
        self.lexical_owner = symbol;
        let result = self.type_declaration_in_scope(symbol);
        self.lexical_owner = previous;
        result
    }

    fn mathematical_declaration(&mut self, symbol: SymbolHandle) -> Result<(), String> {
        let program = self.program;
        use crate::source_resolved::mathematical::{MathematicalBody, MathematicalType};
        let definition = program
            .mathematical_definitions
            .iter()
            .find(|d| d.symbol == symbol)
            .ok_or_else(|| {
                format!(
                    "mathematical dependency `{}` has no declaration",
                    program.symbols.display_path(symbol, "::")
                )
            })?;
        self.type_parameters(definition.binders)?;
        let mut types = vec![definition.result];
        types.extend(
            program
                .mathematical_parameters(definition.parameters)
                .iter()
                .map(|p| p.ty),
        );
        match definition.body {
            MathematicalBody::DependentArrow { binders, body } => {
                types.extend(
                    program
                        .mathematical_parameters(binders)
                        .iter()
                        .map(|p| p.ty),
                );
                self.queue_expression(body);
            }
            MathematicalBody::Definition(body) => self.queue_expression(body),
            MathematicalBody::Assumption => {}
        }
        while let Some(handle) = types.pop() {
            match program.mathematical_type(handle) {
                MathematicalType::Ordinary(reference) => self.queue_type(reference),
                MathematicalType::Arrow {
                    domain, codomain, ..
                } => types.extend([*domain, *codomain]),
                MathematicalType::Application { callee, arguments } => {
                    types.push(*callee);
                    self.queue_expressions(
                        program
                            .tables
                            .bodies
                            .expressions
                            .expression_handles(*arguments)
                            .iter()
                            .copied(),
                    );
                }
            }
        }
        Ok(())
    }

    fn proposition_declaration(&mut self, symbol: SymbolHandle) -> Result<(), String> {
        let program = self.program;
        use crate::source_resolved::proposition::{PropositionBinderKind, PropositionBody};
        let declaration = program
            .propositions
            .iter()
            .find(|d| d.symbol == symbol)
            .ok_or_else(|| {
                format!(
                    "proposition dependency `{}` has no declaration",
                    program.symbols.display_path(symbol, "::")
                )
            })?;
        for binder in program
            .tables
            .declarations
            .proposition_binders
            .span_or_empty(declaration.binders)
        {
            if let PropositionBinderKind::Const { type_reference } = &binder.kind {
                self.queue_type(type_reference);
            }
        }
        self.state_parameters(declaration.parameters)?;
        match &declaration.body {
            PropositionBody::Transparent { proposition } => self.queue_expression(*proposition),
            PropositionBody::Witness { evidence } => self.queue_type(evidence),
            PropositionBody::Primitive => {}
        }
        Ok(())
    }

    fn type_declaration_in_scope(&mut self, symbol: SymbolHandle) -> Result<(), String> {
        let kind = self.program.symbols.get(symbol).kind;
        if matches!(
            kind,
            SymbolKind::MathematicalDefinition | SymbolKind::Proposition
        ) {
            // A stored condition or quotient may be the only reference
            // to a helper. The kernel's own constructors have no source
            // body. Resolve that distinction by declaration identity.
            if !self.follow_dependencies
                || self.purpose != super::DependencyPurpose::DeclarationReadiness
                || self
                    .program
                    .symbols
                    .fixed_core_declaration_for_symbol(symbol)
                    .is_some()
                || self.program.symbols.builtin_type_member(symbol).is_some()
                || !self.visited_type_declarations.insert(symbol)
            {
                return Ok(());
            }
            return if kind == SymbolKind::MathematicalDefinition {
                self.mathematical_declaration(symbol)
            } else {
                self.proposition_declaration(symbol)
            };
        }
        if kind == SymbolKind::Conformance {
            return self.conformance_declaration(symbol);
        }
        if self.program.symbols.get(symbol).kind == SymbolKind::TypeAlias {
            if !self.follow_dependencies || self.visited_type_declarations.contains(symbol) {
                return Ok(());
            }
            let mut aliases = self
                .program
                .type_aliases
                .iter()
                .filter(|alias| alias.symbol == symbol);
            let alias = aliases
                .next()
                .ok_or("constant dependency lost its selected alias declaration")?;
            if aliases.next().is_some() {
                return Err("constant dependency has ambiguous alias declaration custody".into());
            }
            self.visited_type_declarations.insert(symbol);
            self.type_parameters(alias.type_parameters)?;
            for bound in &alias.conformance_bounds {
                self.type_arguments(bound.arguments)?;
            }
            self.queue_type(&alias.expansion);
            return Ok(());
        }
        if !self.follow_dependencies
            || self.program.symbols.get(symbol).kind != SymbolKind::Data
            || !self.visited_type_declarations.insert(symbol)
        {
            return Ok(());
        }
        let definition = self.lookup_data(symbol)?;
        self.type_parameters(definition.type_parameters)?;
        if self.purpose == super::DependencyPurpose::DeclarationReadiness {
            if let Some(application) = &definition.generic_instance {
                self.queue_type(application);
            }
            self.predicate_facts(definition.requires_facts)?;
        }
        if let Some(quotient) = &definition.quotient {
            self.queue_type(&quotient.carrier);
            if self.purpose == super::DependencyPurpose::DeclarationReadiness {
                self.type_declaration(quotient.relation_symbol)?;
                self.type_arguments(quotient.relation_arguments)?;
                if let Some(selection) = &quotient.equivalence {
                    self.type_declaration(selection.conformance_symbol)?;
                    self.type_arguments(selection.trait_arguments)?;
                    self.type_arguments(selection.conformance_arguments)?;
                }
            }
        }
        let members = self.program.data_members(definition.members);
        if members.len() != definition.members.len() {
            return Err("constant dependency has stale data members".to_owned());
        }
        for member in members {
            match member {
                DataMember::Field(field) => self.queue_type(&field.type_reference),
                DataMember::Variant(variant) => {
                    if self.purpose == super::DependencyPurpose::DeclarationReadiness {
                        self.predicate_facts(variant.requires_facts)?;
                    }
                    let fields = self.program.data_payload_fields(variant.payload);
                    if fields.len() != variant.payload.len() {
                        return Err("constant dependency has stale variant fields".to_owned());
                    }
                    self.queue_types(fields.iter().map(|field| &field.type_reference));
                }
            }
        }
        Ok(())
    }

    fn conformance_declaration(&mut self, symbol: SymbolHandle) -> Result<(), String> {
        if !self.follow_dependencies
            || self.purpose != super::DependencyPurpose::DeclarationReadiness
            || self.visited_type_declarations.contains(symbol)
        {
            return Ok(());
        }
        let definitions = self
            .program
            .conformances
            .iter()
            .filter(|definition| definition.symbol == symbol)
            .collect::<Vec<_>>();
        let [definition] = definitions.as_slice() else {
            return Err(
                "constant dependency lost its exact selected implementation declaration".into(),
            );
        };
        self.visited_type_declarations.insert(symbol);
        self.type_parameters(definition.type_parameters)?;
        self.type_arguments(definition.arguments)?;
        for row in &definition.rows {
            let machine = if row.source.owns_realization() {
                let machine = crate::names::owned_conformance_realization(self.program, row)?;
                if crate::names::owned_conformance_namespace(self.program, machine)? != symbol {
                    return Err(
                        "constant dependency implementation member lost its exact owner".into(),
                    );
                }
                machine
            } else {
                let machine = row.realization_machine;
                if !machine.is_valid() || self.program.machines.unique_by_symbol(machine).is_none()
                {
                    return Err(
                        "constant dependency reference row lost its selected machine".into(),
                    );
                }
                machine
            };
            self.machines.push(machine);
        }
        Ok(())
    }

    pub(super) fn type_parameters(
        &mut self,
        parameters: HandleSpan<TypeParameter>,
    ) -> Result<(), String> {
        let parameters_slice = self
            .program
            .tables
            .declarations
            .data_type_parameters
            .span_or_empty(parameters);
        if parameters_slice.len() != parameters.len() {
            return Err("constant dependency has stale type parameters".to_owned());
        }
        for parameter in parameters_slice {
            match &parameter.kind {
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } => self.queue_type(type_reference),
                TypeParameterKind::Proof {
                    contract: signature,
                }
                | TypeParameterKind::Machine {
                    contract: MachineParameterContract::Structural(signature),
                } => {
                    self.signature(signature)?;
                }
                TypeParameterKind::Proposition { contract } => {
                    self.state_parameters(contract.parameters)?;
                }
                TypeParameterKind::Type
                | TypeParameterKind::SomeType
                | TypeParameterKind::Implementation
                | TypeParameterKind::Machine { .. } => {}
            }
        }
        Ok(())
    }

    fn signature(
        &mut self,
        signature: &'program crate::source_resolved::signature::StateSignature,
    ) -> Result<(), String> {
        let previous = self.lexical_owner;
        self.lexical_owner = signature.symbol;
        let result = (|| {
            self.contracts(signature.contracts)?;
            self.type_parameters(signature.type_parameters)?;
            self.state_parameters(signature.parameters)?;
            if let Some(reference) = &signature.return_type {
                self.queue_type(reference);
            }
            for bound in &signature.conformance_bounds {
                self.type_arguments(bound.arguments)?;
            }
            Ok(())
        })();
        self.lexical_owner = previous;
        result
    }

    pub(super) fn state_parameters(
        &mut self,
        parameters: HandleSpan<StateParameter>,
    ) -> Result<(), String> {
        let parameters_slice = self
            .program
            .tables
            .declarations
            .state_parameters
            .span_or_empty(parameters);
        if parameters_slice.len() != parameters.len() {
            return Err("constant dependency has stale state parameters".to_owned());
        }
        self.queue_types(
            parameters_slice
                .iter()
                .map(|parameter| &parameter.type_reference),
        );
        Ok(())
    }

    pub(super) fn static_arguments(
        &mut self,
        arguments: &'program [StaticMachineArgument],
    ) -> Result<(), String> {
        if !self.follow_dependencies {
            return Ok(());
        }
        for argument in arguments {
            let selected = self.program.symbols.get(argument.symbol);
            match selected.kind {
                SymbolKind::Conformance => self.conformance_declaration(argument.symbol)?,
                SymbolKind::Machine => self.machines.push(argument.symbol),
                SymbolKind::State
                    if self.program.symbols.get(selected.parent).kind == SymbolKind::Machine =>
                {
                    self.machines.push(selected.parent);
                }
                _ => {}
            }
            if argument.type_reference.is_valid() {
                self.type_child(argument.type_reference)?;
            }
            if let Some(application) = &argument.application {
                self.static_arguments(&application.arguments)?;
            }
        }
        Ok(())
    }
}
