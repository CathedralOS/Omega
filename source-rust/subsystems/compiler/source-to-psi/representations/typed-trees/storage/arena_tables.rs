//! Tables backing typed declarations, types, expressions and statements.
use crate::*;
use arena::{Handle, HandleSpan};

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TypedTreeTables {
    pub runtime_callable_contracts:
        arena::RootedArena<crate::source_state::callable_values::RuntimeCallableContract>,
    pub runtime_callable_lowering: crate::source_state::callable_values::RuntimeCallableLowering,
    pub finite_family_tables: crate::callables::finite_family::FiniteFamilyTables,
    pub designated_static_type_arguments: arena::RootedArena<DesignatedStaticTypeArgument>,
    pub retained_product_application_handles: arena::RootedArena<Handle<ProductOperandApplication>>,
    pub product_input_selections:
        arena::RootedArena<crate::source_state::product_operand::ProductInputSelection>,
    pub product_input_argument_steps:
        arena::RootedArena<crate::source_state::product_operand::ProductArgumentStep>,
    pub product_operand_applications: arena::RootedArena<ProductOperandApplication>,
    pub(crate) authored_declaration_selections:
        crate::source_selections::AuthoredDeclarationSelections,
    pub const_declarations: ConstDeclarationTable,
    pub data_definitions: DataDefinitionTable,
    pub type_aliases: arena::RootedArena<crate::source_state::type_aliases::TypeAliasDefinition>,
    pub data_application_definitions: arena::RootedArena<DataApplicationView>,
    pub data_type_parameters: TypeParameterTable,
    pub declared_type_equations: arena::RootedArena<machine::DeclaredTypeEquation>,
    pub data_members: DataMemberTable,
    pub data_payload_fields: DataPayloadFieldTable,
    pub domain_definitions: DomainDeclarationTable,
    pub proof_facts: arena::RootedArena<domain::ProofFact>,
    pub(crate) proof_fact_source_spans: arena::RetainedRows<Option<source_text::SourceSpan>>,
    pub propositions: SymbolDeclarationTable<proposition::PropositionDefinition>,
    pub proposition_binders: arena::RootedArena<proposition::PropositionBinder>,
    pub mathematical_definitions: SymbolDeclarationTable<mathematical::MathematicalDefinition>,
    pub mathematical_parameters: arena::RootedArena<mathematical::MathematicalParameter>,
    pub mathematical_types: arena::RootedArena<mathematical::MathematicalType>,
    pub domain_path_members: arena::RootedArena<crate::source_state::name::Identifier>,
    pub operator_path_members: arena::RootedArena<crate::source_state::name::Identifier>,
    pub machines: MachineDeclarationTable,
    pub measures: arena::RootedArena<measure::MeasureDefinition>,
    pub measure_path_members: arena::RootedArena<crate::source_state::name::Identifier>,
    pub operators: OperatorDeclarationTable,
    pub machine_owned_data: arena::RootedArena<machine::OwnedData>,
    pub machine_trait_conformances: arena::RootedArena<machine::TraitConformance>,
    pub machine_states: MachineStateTable,
    pub state_parameters: StateParameterTable,
    pub traits: TraitDeclarationTable,
    pub conformances: SymbolDeclarationTable<trait_definition::Conformance>,
    pub trait_requirements: arena::RootedArena<trait_definition::TraitRequirement>,
    pub trait_machine_signatures: TraitSignatureTable,
    pub trait_fields: arena::RootedArena<data::DataField>,
    pub(crate) applied_callable_signatures: callable_applications::AppliedCallableTable,
    pub(crate) callable_substitutions:
        arena::RootedArena<callable_applications::CallableSubstitution>,
    pub(crate) trait_application_frames:
        arena::RootedArena<trait_definition::RetainedTraitApplicationFrame>,
    pub(crate) callable_argument_identities:
        arena::RootedArena<crate::source_state::type_identity::NormalizedTypeIdentity>,
    pub(crate) callable_arguments:
        arena::RootedArena<callable_applications::RequirementLocalArgument>,
    pub(crate) callable_lifetime_substitutions:
        arena::RootedArena<crate::source_state::static_applications::StaticMachineLifetimeBinding>,
    pub signature_invokes: arena::RootedArena<signature::AuthoredInvocation>,
    pub signature_contracts: arena::RootedArena<signature::SignatureContract>,
    pub expression_table: expression::ExpressionTable,
    pub statement_table: crate::source_state::statement::StatementTable,
    pub type_reference_table: types::TypeReferenceTable,
    pub wire_schemas: arena::RootedArena<wire::WireSchema>,
    pub wire_members: arena::RootedArena<wire::WireMember>,
}

impl TypedTreeTables {
    /// Writes the first third of `TypedTreeTables` (contracts, selections, consts, data).
    pub(crate) fn write_other_tables_first_third(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        use record_storage::Record;
        self.runtime_callable_contracts.write(output)?;
        self.runtime_callable_lowering.write(output)?;
        self.finite_family_tables.write(output)?;
        self.designated_static_type_arguments.write(output)?;
        self.retained_product_application_handles.write(output)?;
        self.product_input_selections.write(output)?;
        self.product_input_argument_steps.write(output)?;
        self.product_operand_applications.write(output)?;
        self.authored_declaration_selections.write(output)?;
        self.const_declarations.write(output)?;
        self.data_definitions.write(output)?;
        self.type_aliases.write(output)?;
        self.data_application_definitions.write(output)?;
        self.data_type_parameters.write(output)?;
        self.declared_type_equations.write(output)?;
        self.data_members.write(output)?;
        self.data_payload_fields.write(output)
    }

    /// Writes the second third of `TypedTreeTables` (domains, proofs, propositions, math).
    pub(crate) fn write_other_tables_second_third(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        use record_storage::Record;
        self.domain_definitions.write(output)?;
        self.proof_facts.write(output)?;
        self.proof_fact_source_spans.write(output)?;
        self.propositions.write(output)?;
        self.proposition_binders.write(output)?;
        self.mathematical_definitions.write(output)?;
        self.mathematical_parameters.write(output)?;
        self.mathematical_types.write(output)?;
        self.domain_path_members.write(output)?;
        self.operator_path_members.write(output)
    }

    /// Writes the third third of `TypedTreeTables` (machines, states, traits, conformances, signatures, wire).
    pub(crate) fn write_other_tables_third_third(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        use record_storage::Record;
        self.machines.write(output)?;
        self.measures.write(output)?;
        self.measure_path_members.write(output)?;
        self.operators.write(output)?;
        self.machine_owned_data.write(output)?;
        self.machine_trait_conformances.write(output)?;
        self.machine_states.write(output)?;
        self.state_parameters.write(output)?;
        self.traits.write(output)?;
        self.conformances.write(output)?;
        self.trait_requirements.write(output)?;
        self.trait_machine_signatures.write(output)?;
        self.trait_fields.write(output)?;
        self.applied_callable_signatures.write(output)?;
        self.callable_substitutions.write(output)?;
        self.trait_application_frames.write(output)?;
        self.callable_argument_identities.write(output)?;
        self.callable_arguments.write(output)?;
        self.callable_lifetime_substitutions.write(output)?;
        self.signature_invokes.write(output)?;
        self.signature_contracts.write(output)?;
        self.wire_schemas.write(output)?;
        self.wire_members.write(output)
    }

    pub(crate) fn read_other_tables_first_third<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        use record_storage::Record;
        Ok(Self {
            runtime_callable_contracts: Record::read(input)?,
            runtime_callable_lowering: Record::read(input)?,
            finite_family_tables: Record::read(input)?,
            designated_static_type_arguments: Record::read(input)?,
            retained_product_application_handles: Record::read(input)?,
            product_input_selections: Record::read(input)?,
            product_input_argument_steps: Record::read(input)?,
            product_operand_applications: Record::read(input)?,
            authored_declaration_selections: Record::read(input)?,
            const_declarations: Record::read(input)?,
            data_definitions: Record::read(input)?,
            type_aliases: Record::read(input)?,
            data_application_definitions: Record::read(input)?,
            data_type_parameters: Record::read(input)?,
            declared_type_equations: Record::read(input)?,
            data_members: Record::read(input)?,
            data_payload_fields: Record::read(input)?,
            ..Self::default()
        })
    }

    pub(crate) fn read_other_tables_second_third<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        use record_storage::Record;
        Ok(Self {
            domain_definitions: Record::read(input)?,
            proof_facts: Record::read(input)?,
            proof_fact_source_spans: Record::read(input)?,
            propositions: Record::read(input)?,
            proposition_binders: Record::read(input)?,
            mathematical_definitions: Record::read(input)?,
            mathematical_parameters: Record::read(input)?,
            mathematical_types: Record::read(input)?,
            domain_path_members: Record::read(input)?,
            operator_path_members: Record::read(input)?,
            ..Self::default()
        })
    }

    pub(crate) fn read_other_tables_third_third<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        use record_storage::Record;
        Ok(Self {
            machines: Record::read(input)?,
            measures: Record::read(input)?,
            measure_path_members: Record::read(input)?,
            operators: Record::read(input)?,
            machine_owned_data: Record::read(input)?,
            machine_trait_conformances: Record::read(input)?,
            machine_states: Record::read(input)?,
            state_parameters: Record::read(input)?,
            traits: Record::read(input)?,
            conformances: Record::read(input)?,
            trait_requirements: Record::read(input)?,
            trait_machine_signatures: Record::read(input)?,
            trait_fields: Record::read(input)?,
            applied_callable_signatures: Record::read(input)?,
            callable_substitutions: Record::read(input)?,
            trait_application_frames: Record::read(input)?,
            callable_argument_identities: Record::read(input)?,
            callable_arguments: Record::read(input)?,
            callable_lifetime_substitutions: Record::read(input)?,
            signature_invokes: Record::read(input)?,
            signature_contracts: Record::read(input)?,
            wire_schemas: Record::read(input)?,
            wire_members: Record::read(input)?,
            ..Self::default()
        })
    }

    pub(crate) fn merge_second_and_third(&mut self, second: Self, third: Self) {
        self.domain_definitions = second.domain_definitions;
        self.proof_facts = second.proof_facts;
        self.proof_fact_source_spans = second.proof_fact_source_spans;
        self.propositions = second.propositions;
        self.proposition_binders = second.proposition_binders;
        self.mathematical_definitions = second.mathematical_definitions;
        self.mathematical_parameters = second.mathematical_parameters;
        self.mathematical_types = second.mathematical_types;
        self.domain_path_members = second.domain_path_members;
        self.operator_path_members = second.operator_path_members;
        self.machines = third.machines;
        self.measures = third.measures;
        self.measure_path_members = third.measure_path_members;
        self.operators = third.operators;
        self.machine_owned_data = third.machine_owned_data;
        self.machine_trait_conformances = third.machine_trait_conformances;
        self.machine_states = third.machine_states;
        self.state_parameters = third.state_parameters;
        self.traits = third.traits;
        self.conformances = third.conformances;
        self.trait_requirements = third.trait_requirements;
        self.trait_machine_signatures = third.trait_machine_signatures;
        self.trait_fields = third.trait_fields;
        self.applied_callable_signatures = third.applied_callable_signatures;
        self.callable_substitutions = third.callable_substitutions;
        self.trait_application_frames = third.trait_application_frames;
        self.callable_argument_identities = third.callable_argument_identities;
        self.callable_arguments = third.callable_arguments;
        self.callable_lifetime_substitutions = third.callable_lifetime_substitutions;
        self.signature_invokes = third.signature_invokes;
        self.signature_contracts = third.signature_contracts;
        self.wire_schemas = third.wire_schemas;
        self.wire_members = third.wire_members;
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct TypedTreeTableCapacity {
    pub const_declarations: usize,
    pub data_definitions: usize,
    pub data_members: usize,
    pub data_payload_fields: usize,
    pub data_type_parameters: usize,
    pub domain_definitions: usize,
    pub proof_facts: usize,
    pub propositions: usize,
    pub mathematical_definitions: usize,
    pub machines: usize,
    pub machine_states: usize,
    pub state_parameters: usize,
    pub traits: usize,
    pub trait_requirements: usize,
    pub trait_machine_signatures: usize,
    pub signature_contracts: usize,
    pub signature_invokes: usize,
    pub expressions: usize,
    pub statements: usize,
    pub transition_targets: usize,
    pub type_references: usize,
    pub type_constraints: usize,
}

impl TypedTreeTables {
    /// Pre-size typed declaration, type, expression, and statement arenas from
    /// resolved forest counts before initial typing populates this forest.
    pub fn reserve_for_counts(&mut self, capacity: TypedTreeTableCapacity) {
        self.const_declarations.reserve(capacity.const_declarations);
        self.data_definitions.reserve(capacity.data_definitions);
        self.data_members.reserve(capacity.data_members);
        self.data_payload_fields
            .reserve(capacity.data_payload_fields);
        self.data_type_parameters
            .reserve(capacity.data_type_parameters);
        self.domain_definitions.reserve(capacity.domain_definitions);
        self.proof_facts.reserve(capacity.proof_facts);
        self.propositions.reserve(capacity.propositions);
        self.mathematical_definitions
            .reserve(capacity.mathematical_definitions);
        self.machines.reserve(capacity.machines);
        self.machine_states.reserve(capacity.machine_states);
        self.state_parameters.reserve(capacity.state_parameters);
        self.traits.reserve(capacity.traits);
        self.trait_requirements.reserve(capacity.trait_requirements);
        self.trait_machine_signatures
            .reserve(capacity.trait_machine_signatures);
        self.signature_contracts
            .reserve(capacity.signature_contracts);
        self.signature_invokes.reserve(capacity.signature_invokes);
        self.expression_table
            .reserve(expression::ExpressionTableCapacity {
                expressions: capacity.expressions,
                expression_handles: capacity.expressions / 2,
                name_path_members: capacity.expressions / 2,
                name_path_member_symbols: capacity.expressions / 2,
                ..expression::ExpressionTableCapacity::default()
            });
        self.statement_table
            .reserve(capacity.statements, capacity.transition_targets);
        self.type_reference_table
            .reserve(capacity.type_references, capacity.type_constraints);
    }

    /// Keep one declaration or completed body's expressions and statements
    /// together. A later source-application update may rewrite that owner,
    /// but must not detach unrelated bodies from the earlier completion batch.
    pub fn begin_declaration_output(&mut self) {
        self.expression_table.finish_output_page();
        self.statement_table.finish_output_page();
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TypedTreeRoots {
    pub retained_product_applications: HandleSpan<Handle<ProductOperandApplication>>,
    pub const_declarations: HandleSpan<crate::source_state::constant::ConstDeclaration>,
    pub data_definitions: HandleSpan<data::DataDefinition>,
    pub type_aliases: HandleSpan<crate::source_state::type_aliases::TypeAliasDefinition>,
    pub domain_definitions: HandleSpan<domain::DomainDefinition>,
    pub machines: HandleSpan<machine::Machine>,
    pub measures: HandleSpan<measure::MeasureDefinition>,
    pub operators: HandleSpan<crate::source_state::operator::OperatorDefinition>,
    pub machine_token_bindings: HandleSpan<crate::source_state::operator::OperatorDefinition>,
    pub propositions: HandleSpan<proposition::PropositionDefinition>,
    pub mathematical_definitions: HandleSpan<mathematical::MathematicalDefinition>,
    pub traits: HandleSpan<trait_definition::TraitDefinition>,
    pub conformances: HandleSpan<trait_definition::Conformance>,
    pub wire_schemas: HandleSpan<wire::WireSchema>,
}

impl TypedTreeRoots {
    pub fn with_roots(
        data_definitions: HandleSpan<data::DataDefinition>,
        domain_definitions: HandleSpan<domain::DomainDefinition>,
        machines: HandleSpan<machine::Machine>,
        operators: HandleSpan<crate::source_state::operator::OperatorDefinition>,
        traits: HandleSpan<trait_definition::TraitDefinition>,
    ) -> Self {
        Self {
            retained_product_applications: HandleSpan::default(),
            const_declarations: HandleSpan::default(),
            data_definitions,
            type_aliases: HandleSpan::empty(),
            domain_definitions,
            machines,
            measures: HandleSpan::default(),
            operators,
            machine_token_bindings: HandleSpan::default(),
            propositions: HandleSpan::default(),
            mathematical_definitions: HandleSpan::default(),
            traits,
            conformances: HandleSpan::default(),
            wire_schemas: HandleSpan::default(),
        }
    }
}
