/*
We track typed symbol, declaration, and call-application reference occurrences
(`references`) across `TypedTrees`.
*/

use crate::source_state::expression::BuildSelectionRequest;
use crate::source_state::machine::Machine;
use crate::source_state::mathematical::MathematicalTypeHandle;
use crate::source_state::static_applications::StaticMachineApplicationHandle;
use crate::source_state::{
    TypedTrees,
    domain::ProofFact,
    expression::{
        ExpressionHandle, ExpressionNode, StaticMachineArgument, TableCallExpression,
        TableMatchArm, TableNamePath,
    },
    machine::TraitConformance,
    proposition::{PropositionApplication, PropositionBinderArgumentKind},
    signature::{AuthoredInvocationTarget, SignatureContract},
    statement::{StatementHandle, StatementNode, StatementRootRole, TransitionTargetNode},
    types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode},
};
use symbols::SymbolHandle;

/// Semantic inputs of a type, including contracts carried by machine values.
/// Physical containment walks deliberately do not use this inventory.
#[derive(Default)]
pub struct TypeReferenceInputs {
    pub types: Vec<TypeReferenceHandle>,
    pub expressions: Vec<ExpressionHandle>,
    pub symbols: Vec<SymbolHandle>,
    contracts: Vec<crate::source_state::callable_values::RuntimeCallableContractHandle>,
    expand_types: bool,
}

impl Extend<SymbolHandle> for TypeReferenceInputs {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
        for symbol in symbols {
            if symbol.is_valid() && !self.symbols.contains(&symbol) {
                self.symbols.push(symbol);
            }
        }
    }
}

impl TypedReferences for TypeReferenceInputs {
    fn derived_declaration_references(&self) -> bool {
        false
    }
    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        if self.types.contains(&reference) {
            return false;
        }
        self.types.push(reference);
        self.expand_types
    }
    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        if self.expressions.contains(&expression) {
            return false;
        }
        self.expressions.push(expression);
        true
    }
    fn callable_contract(
        &mut self,
        contract: crate::source_state::callable_values::RuntimeCallableContractHandle,
    ) -> bool {
        if self.contracts.contains(&contract) {
            return false;
        }
        self.contracts.push(contract);
        true
    }
}

pub fn type_reference_inputs(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
) -> TypeReferenceInputs {
    let mut inputs = TypeReferenceInputs {
        expand_types: true,
        ..Default::default()
    };
    visit_type_reference(program, &mut inputs, reference);
    inputs
}

pub fn signature_type_inputs(
    program: &TypedTrees,
    signature: &crate::source_state::signature::StateSignature,
) -> TypeReferenceInputs {
    let mut inputs = TypeReferenceInputs::default();
    visit_signature(program, &mut inputs, signature);
    inputs
}

pub(crate) mod source_occurrences;
pub use source_occurrences::{
    authored_type_occurrences, collect_authored_program_type_occurrences,
};

type HashSet<T> = std::collections::HashSet<T, arena::BuildIndexHasher>;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum StaticArgumentRole {
    ValueDependency,
    DeclarationDescription,
}

#[derive(Clone, Copy)]
pub enum StaticArgumentCall<'call> {
    Expression(ExpressionHandle, &'call TableCallExpression),
    Statement(&'call crate::source_state::statement::TableCall),
}

impl<'call> StaticArgumentCall<'call> {
    pub fn applications(&self) -> impl Iterator<Item = StaticMachineApplicationHandle> + use<> {
        [self.application()]
            .into_iter()
            .filter(|application| application.is_valid())
    }

    pub fn application(&self) -> StaticMachineApplicationHandle {
        match self {
            Self::Expression(_, call) => call.authored_machine_application,
            Self::Statement(call) => call.authored_machine_application,
        }
    }

    pub fn registration_operation(&self, program: &TypedTrees) -> SymbolHandle {
        let application = self.application();
        if application.is_valid() {
            return program
                .static_machine_application(application)
                .registration_operation;
        }
        match self {
            Self::Expression(_, call) => call.target_symbol,
            Self::Statement(call) => call.target_symbol,
        }
    }

    pub fn lexical_owner(&self, program: &TypedTrees) -> SymbolHandle {
        let application = self.application();
        if application.is_valid() {
            program
                .static_machine_application(application)
                .lexical_owner
        } else {
            SymbolHandle::invalid()
        }
    }

    pub fn arguments(&self, program: &'call TypedTrees) -> &'call [StaticMachineArgument] {
        let application = self.application();
        if application.is_valid() {
            return program.static_machine_application_arguments(application);
        }
        match self {
            Self::Expression(_, call) => &call.machine_arguments,
            Self::Statement(call) => &call.machine_arguments,
        }
    }
}

pub type StaticArgumentClassifier = fn(&TypedTrees, StaticArgumentCall<'_>) -> StaticArgumentRole;

pub trait TypedReferences: Extend<SymbolHandle> {
    /// A static record parameter selects the requirement signatures of its
    /// declared schema even before the caller supplies a concrete record.
    fn static_parameter_type(&mut self, _program: &TypedTrees, _reference: TypeReferenceHandle) {}

    /// A generated specialization retains its originating declaration even
    /// when its body contains no call or value reference to that declaration.
    fn specialization_origin(&mut self, template: SymbolHandle) {
        self.extend([template]);
    }

    fn callable_use(&mut self, _: SymbolHandle) {}
    fn code_selection(&mut self, symbol: SymbolHandle) {
        self.extend([symbol]);
    }
    fn machine_value_dependencies(
        &mut self,
        program: &TypedTrees,
        value: &crate::source_state::callable_values::MachineValue,
    ) where
        Self: Sized,
    {
        visit_machine_value_dependencies(program, &mut CodeSelectionReferences(self), value);
    }
    fn callable_signature(&mut self, _: &crate::source_state::signature::StateSignature) {}
    /// A nominal binder selects a requirement and supplies its trait arguments.
    /// Some visitors also walk the materialized signature at that selection.
    fn expands_nominal_callback_binders(&self) -> bool {
        true
    }
    /// Inspect the concrete member operands required by an application occurrence.
    fn applied_data_members(&mut self, _: &TypedTrees, _: TypeReferenceHandle) {}
    /// Whether to visit this exact source view, before reporting or walking it.
    fn callable_signature_contents(
        &mut self,
        _: &crate::source_state::signature::StateSignature,
    ) -> bool {
        true
    }
    fn callable_contract(
        &mut self,
        _: crate::source_state::callable_values::RuntimeCallableContractHandle,
    ) -> bool {
        true
    }
    fn enter_lexical_scope(&mut self, _: SymbolHandle) {}
    fn leave_lexical_scope(&mut self) {}
    fn authored_selection(
        &mut self,
        _: crate::source_state::AuthoredDeclarationSelectionOccurrenceId,
    ) {
    }
    /// A type or domain declaration retained in an already-formed Product selection.
    fn product_type_input(
        &mut self,
        _: crate::source_state::types::ProductTypeInput,
        symbol: SymbolHandle,
    ) {
        self.extend([symbol]);
    }
    /// The head of an application formed by an exact Product operand.
    fn product_application_head(
        &mut self,
        _: StaticMachineApplicationHandle,
        declaration: SymbolHandle,
    ) {
        self.formation_owner(declaration);
    }
    /// The forming declaration supplies the application's lexical context. It
    /// remains reachable metadata, not an authored selection by its later user.
    fn static_application(
        &mut self,
        _: StaticMachineApplicationHandle,
        formation_owner: SymbolHandle,
    ) {
        self.formation_owner(formation_owner);
    }
    /// An application keeps the declaration that supplied its lexical scope.
    /// Retaining that origin does not invoke or select the declaration.
    fn formation_owner(&mut self, owner: SymbolHandle) {
        self.declaration_description_dependency(owner);
    }
    fn declaration_description_dependency(&mut self, _: SymbolHandle) {}
    fn layout_realization_dependency(&mut self, symbol: SymbolHandle) {
        self.extend([symbol]);
    }
    fn derived_declaration_references(&self) -> bool {
        true
    }
    /// Whether this form reads the symbols the walk passes to `extend`. A
    /// form that ignores them lets the walk skip name lookups whose only
    /// result is such a symbol; every other edge is visited as before.
    fn collects_symbols(&self) -> bool {
        true
    }
    /// A semantic data declaration publishes every selected storage layout.
    /// Reading the declaration does not itself use all its representations.
    fn published_data_layouts(&self) -> bool {
        self.derived_declaration_references()
    }
    /// A carried type belongs to the typed program. Inferring it never names
    /// its declaration in the receiver's source.
    fn inferred_type_references(&self) -> bool {
        self.derived_declaration_references()
    }
    fn declaration(&mut self, _: SymbolHandle) -> bool {
        true
    }
    /// Whether this form reads the machine's implementation. Its signature,
    /// contracts and type metadata remain visible when only the header is read.
    fn machine_body(&mut self, _: &Machine) -> bool {
        true
    }
    fn expression(&mut self, _: ExpressionHandle) -> bool {
        true
    }
    fn leave_expression(&mut self, _: ExpressionHandle) {}
    fn statement_handle(&mut self, _: StatementHandle) {}
    fn statement(&mut self, _: &StatementNode) -> bool {
        true
    }
    /// A specialized body visits the guard, result and arguments that it read
    /// for this transition after resolving its static type conditions.
    fn statement_expression(&mut self, _: StatementRootRole) -> bool {
        true
    }
    fn described_type(
        &mut self,
        program: &TypedTrees,
        reference: TypeReferenceHandle,
        _: SymbolHandle,
    ) where
        Self: Sized,
    {
        visit_type_reference(program, self, reference);
    }

    fn call_operand(
        &mut self,
        program: &TypedTrees,
        _: StaticArgumentCall<'_>,
        operand: ExpressionHandle,
    ) where
        Self: Sized,
    {
        visit_expression(program, self, operand);
    }
    fn call_arguments(&mut self, _: &TypedTrees, _: StaticArgumentCall<'_>) -> bool {
        true
    }
    fn type_reference(&mut self, _: TypeReferenceHandle) -> bool {
        true
    }
    fn visit_proof_operands(&self) -> bool {
        true
    }
    fn type_alias_application(
        &mut self,
        _: &TypedTrees,
        _: &crate::source_state::type_aliases::TypeAliasApplication,
    ) -> bool {
        true
    }
    fn type_expression(&mut self, _: ExpressionHandle) -> bool {
        true
    }
    fn proof_fact(&mut self, _: arena::Handle<ProofFact>) -> bool {
        true
    }
    fn mathematical_type(&mut self, _: MathematicalTypeHandle) -> bool {
        true
    }
}

mod collectors;
mod declarations;
mod expressions;
mod machines;
mod operand_owners;
mod program_walk;
mod selection;

#[cfg(test)]
use collectors::finish_references;
use collectors::{
    CodeSelectionReferences, ReferenceCollector, TypeOccurrences, collect_program_references_from,
    visit_machine_value_dependencies,
};
pub use collectors::{
    ProgramApplicationOccurrences, ProgramReferences, TypeOccurrence,
    collect_expression_references, collect_layout_type_occurrences,
    collect_layout_type_occurrences_in, collect_program_application_occurrences,
    collect_program_conformance_occurrences, collect_program_declarations,
    collect_program_references, collect_program_references_with_roles,
    collect_program_type_occurrences, collect_selected_program_type_occurrences,
    collect_type_symbol_dependencies,
};
use declarations::{
    visit_alias, visit_applied_domain_application, visit_const, visit_contract, visit_data,
    visit_declarations_with_sidecars, visit_trait, visit_type_name,
};
pub use declarations::{visit_declarations, visit_proof_fact, visit_signature};
#[cfg(test)]
use expressions::visit_name_path;
use expressions::{
    visit_conformance, visit_described_argument, visit_expression_children, visit_statement,
    visit_type_reference_children, visit_type_reference_with_described_head,
};
pub use expressions::{visit_expression, visit_type_reference};
pub use machines::visit_machine;
use machines::{
    visit_constant_evaluation_entries, visit_machine_with_sidecars, visit_mathematical_type,
    visit_type_parameters,
};
use operand_owners::visit_applied_data_members;
pub use operand_owners::{
    ProgramOperandOwners, ScopedOccurrences, collect_program_operand_owners,
    collect_selected_program_operand_owners, collect_source_evaluation_operand_owners,
    collect_source_evaluation_references,
};
pub use program_walk::{
    MachineSidecarIndex, conformance_header_dependencies, visit_product_operand_inputs,
    visit_program, visit_program_with_sidecars, visit_static_argument,
    visit_static_machine_bindings,
};
use program_walk::{
    visit_authored_selection, visit_callable_symbol, visit_closed_conformance,
    visit_conformance_header, visit_declaration_dependencies, visit_domain_establishment_routes,
    visit_proof_facts, visit_service_reach, visit_specialization_bindings, visit_symbol,
};
use selection::ComputationDependencies;
pub use selection::{
    ComputationDependencyRows, ConstantUse, ConstantUses, DeclarationSelection,
    collect_selected_program_references, selected_storage_type_references,
};

#[cfg(test)]
#[path = "tests/scoped_occurrence_tests.rs"]
mod scoped_occurrence_tests;

#[cfg(test)]
#[path = "tests/conformance_occurrence_tests.rs"]
mod conformance_occurrence_tests;

#[cfg(test)]
#[path = "tests/declaration_description_tests.rs"]
mod declaration_description_tests;

#[cfg(test)]
#[path = "tests/designated_type_argument_tests.rs"]
mod designated_type_argument_tests;

#[cfg(test)]
#[path = "tests/cast_dependency_tests.rs"]
mod cast_dependency_tests;

#[cfg(test)]
#[path = "tests/formation_owner_tests.rs"]
mod formation_owner_tests;

#[cfg(test)]
#[path = "tests/content_projection_dependencies.rs"]
mod content_projection_dependencies;
