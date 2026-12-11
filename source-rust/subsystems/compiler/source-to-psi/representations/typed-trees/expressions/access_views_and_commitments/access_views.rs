pub(crate) mod lifecycle_execution {
    use super::AccessLifecycleOperation;
    use crate::source_state::TypedTrees;

    use diagnostics::{Diagnostic, TypingRefusalKind};
    use source_declarations::MachineSupplyMode;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum AccessContentShape {
        Resident,
        Run,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct AccessExecutionDeclaration {
        operation: AccessLifecycleOperation,
        content: AccessContentShape,
        machine: symbols::SymbolHandle,
        state: symbols::SymbolHandle,
        template: symbols::SymbolHandle,
    }

    impl AccessExecutionDeclaration {
        pub const fn content(&self) -> AccessContentShape {
            self.content
        }

        pub const fn operation(&self) -> AccessLifecycleOperation {
            self.operation
        }

        pub const fn machine(&self) -> symbols::SymbolHandle {
            self.machine
        }

        pub const fn state(&self) -> symbols::SymbolHandle {
            self.state
        }

        pub const fn template(&self) -> symbols::SymbolHandle {
            self.template
        }

        fn type_parameter_count(&self) -> Result<usize, Diagnostic> {
            match (self.content, self.operation) {
                (AccessContentShape::Resident, AccessLifecycleOperation::View) => Ok(2),
                (
                    AccessContentShape::Resident,
                    AccessLifecycleOperation::Initialize | AccessLifecycleOperation::MoveOut,
                ) => Ok(4),
                (
                    AccessContentShape::Run,
                    AccessLifecycleOperation::Initialize | AccessLifecycleOperation::MoveOut,
                ) => Ok(3),
                (AccessContentShape::Run, AccessLifecycleOperation::Relocate) => Ok(4),
                _ => Err(Diagnostic::error(
                    "placement operation has no declared content/type-argument correspondence",
                )
                .with_refusal_kind(TypingRefusalKind::AccessViewInvalid)),
            }
        }

        pub fn authenticate(
            program: &TypedTrees,
            symbol: symbols::SymbolHandle,
        ) -> Result<Option<Self>, Diagnostic> {
            if !symbol.is_valid() {
                return Ok(None);
            }
            let Some(machine) = program
                .machine(symbol)
                .or_else(|| program.machine_holding_state(symbol))
            else {
                return Ok(None);
            };
            let declaration = program
                .machine_specialization(machine.symbol)
                .map_or(machine.symbol, |application| application.template);
            use language_core::sealed_intrinsics::{
                PlacementContent, PlacementOperation, SealedIntrinsic,
            };
            let Some(SealedIntrinsic::PlacementLifecycle { operation, content }) =
                program.symbols.sealed_intrinsic(declaration)
            else {
                return Ok(None);
            };
            let Some(template) = program.machine(declaration) else {
                return Ok(None);
            };
            // Ordinary source borrows use their retained Source/View
            // prototype. They are not the private profile-backed memory
            // operation and cannot supply a profile receipt by sharing
            // its sealed operation family.
            if program.access_borrow_factory(declaration).is_some() {
                return Ok(None);
            }
            let content = match content {
                PlacementContent::Resident => AccessContentShape::Resident,
                PlacementContent::Run => AccessContentShape::Run,
            };
            let operation = match operation {
                PlacementOperation::Initialize => AccessLifecycleOperation::Initialize,
                PlacementOperation::MoveOut => AccessLifecycleOperation::MoveOut,
                PlacementOperation::View => AccessLifecycleOperation::View,
                PlacementOperation::Relocate => AccessLifecycleOperation::Relocate,
            };
            let malformed = |reason| {
                Diagnostic::error(format!(
                    "sealed placement execution `{}` {reason}",
                    machine.name
                ))
                .with_refusal_kind(TypingRefusalKind::AccessViewInvalid)
            };
            if machine.body_is_present
                || machine.supply_mode != MachineSupplyMode::Boundary
                || machine.lifetime_parameters.len()
                    != usize::from(operation == AccessLifecycleOperation::View)
                || machine.spelling.is_some()
                || machine.suspends
                || machine.blocks
                || !program.machine_trait_conformances(machine).is_empty()
                || !machine.invokes.is_empty()
                || machine.service_reach_is_installation_bound
            {
                return Err(malformed("lost its canonical declaration envelope"));
            }
            let Some([state]) = program.machine_states(machine).as_array() else {
                return Err(malformed("must retain one entry state"));
            };
            if symbol != machine.symbol && symbol != state.symbol {
                return Err(malformed("call target is not its entry state"));
            }
            let parameters = program.state_parameters(state);
            let expected = match operation {
                AccessLifecycleOperation::Initialize => 3,
                AccessLifecycleOperation::MoveOut | AccessLifecycleOperation::View => 2,
                AccessLifecycleOperation::Relocate => 4,
            };
            if parameters.len() != expected
                || parameters
                    .iter()
                    .any(|parameter| parameter.is_const || parameter.relevance.is_erased())
            {
                return Err(malformed("lost its complete operation parameter roster"));
            }
            let execution = Self {
                operation,
                content,
                machine: machine.symbol,
                state: state.symbol,
                template: declaration,
            };
            if program.machine_type_parameters(template).len()
                != execution.type_parameter_count()?
            {
                return Err(malformed("lost its complete original type-argument roster"));
            }
            Ok(Some(execution))
        }
    }
}
pub(crate) mod primitive_selection {
    use diagnostics::{Diagnostic, TypingRefusalKind};
    use language_core::ReferenceAccess;
    use source_declarations::MachineSupplyMode;
    use symbols::SymbolHandle;

    use crate::source_state::data::TypeParameterKind;
    use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
    use crate::source_state::{AccessorTarget, ScalarAccessorDeclaration};

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum AccessorPrimitive {
        Read,
        Write,
        Take,
        Swap,
    }

    impl AccessorPrimitive {
        pub const fn operation(self) -> &'static str {
            match self {
                Self::Read => "read",
                Self::Write => "write",
                Self::Take => "take",
                Self::Swap => "swap",
            }
        }

        pub fn from_declaration(
            program: &crate::source_state::TypedTrees,
            symbol: SymbolHandle,
        ) -> Result<Option<Self>, Diagnostic> {
            let Some(machine) = program.machine(symbol) else {
                return Ok(None);
            };
            if machine.attached_data_symbol.is_valid() {
                return Ok(None);
            }
            use language_core::sealed_intrinsics::{PlacedPrimitiveOperation, SealedIntrinsic};
            let operation = match program
                .symbols
                .sealed_declaration(machine.symbol, machine.name.as_str())
            {
                Some(SealedIntrinsic::PlacedPrimitive(PlacedPrimitiveOperation::Read)) => {
                    Self::Read
                }
                Some(SealedIntrinsic::PlacedPrimitive(PlacedPrimitiveOperation::Write)) => {
                    Self::Write
                }
                Some(SealedIntrinsic::PlacedPrimitive(PlacedPrimitiveOperation::Take)) => {
                    Self::Take
                }
                Some(SealedIntrinsic::PlacedPrimitive(PlacedPrimitiveOperation::Swap)) => {
                    Self::Swap
                }
                _ => return Ok(None),
            };
            let source = program
                .symbols
                .symbol_source_span(machine.symbol)
                .and_then(|span| program.symbols.source_file(span));
            let invalid = || {
                Diagnostic::error(format!(
                    "sealed placed {} primitive has an invalid declaration contract",
                    operation.operation(),
                ))
                .with_refusal_kind(TypingRefusalKind::AccessViewInvalid)
            };
            let Some([accessor, value]) = program.machine_type_parameters(machine).as_array()
            else {
                return Err(invalid());
            };
            let Some([state]) = program.machine_states(machine).as_array() else {
                return Err(invalid());
            };
            if machine.body_is_present
                || machine.supply_mode != MachineSupplyMode::Boundary
                || !machine.lifetime_parameters.is_empty()
                || !machine.conformance_bounds.is_empty()
                || machine.suspends
                || machine.blocks
                || machine.service_reach_is_installation_bound
                || !machine.contracts.is_empty()
                || !state.contracts.is_empty()
                || !machine.invokes.is_empty()
                || !machine.owned_data.is_empty()
                || machine.admitted_same_stack_bytes != 0
                || machine.attached_data_symbol.is_valid()
                || machine.spelling.is_some()
                || !program
                    .service_reach_rows
                    .services(machine.service_reach_row)
                    .is_empty()
                || accessor.kind != TypeParameterKind::Type
                || value.kind != TypeParameterKind::Type
                || accessor.bounds != Default::default()
                || value.bounds != Default::default()
            {
                return Err(invalid());
            }
            let parameters = program.state_parameters(state);
            let Some(field) = parameters.first() else {
                return Err(invalid());
            };
            let TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } = program.type_reference_node(field.type_reference)
            else {
                return Err(invalid());
            };
            let expected_access = if operation == Self::Read {
                ReferenceAccess::Shared
            } else {
                ReferenceAccess::Mutable
            };
            let names_parameter = |reference, parameter| {
                matches!(program.type_reference_table.type_reference(reference),
            TypeReferenceNode::Named { symbol, .. } if *symbol == parameter)
            };
            if !names_parameter(*referee, accessor.symbol)
                || *access != expected_access
                || lifetime.is_some()
                || field.is_mutable != expected_access.is_exclusive()
                || parameters.iter().any(|parameter| {
                    parameter.is_const
                        || parameter.relevance != language_core::BindingRelevance::Relevant
                })
            {
                return Err(invalid());
            }
            let signature_matches = match operation {
                Self::Read | Self::Take => {
                    parameters.len() == 1 && names_parameter(state.return_type, value.symbol)
                }
                Self::Swap => {
                    parameters.len() == 2
                        && !parameters[1].is_mutable
                        && names_parameter(parameters[1].type_reference, value.symbol)
                        && names_parameter(state.return_type, value.symbol)
                }
                Self::Write => {
                    parameters.len() == 2
                        && !parameters[1].is_mutable
                        && names_parameter(parameters[1].type_reference, value.symbol)
                        && matches!(
                            program.type_reference_node(state.return_type),
                            TypeReferenceNode::Unit
                        )
                }
            };
            if !signature_matches {
                return Err(invalid());
            }
            let Some([conformance]) = program.machine_trait_conformances(machine).as_array() else {
                return Err(invalid());
            };
            let expected_trait = match operation {
                Self::Read => "Readable",
                Self::Write => "Writable",
                Self::Take => "DestructiveRead",
                Self::Swap => "Swappable",
            };
            let trait_source = program
                .symbols
                .symbol_source_span(conformance.symbol)
                .and_then(|span| program.symbols.source_file(span));
            let arguments = program.type_reference_handles(conformance.arguments);
            if program
                .trait_definition_by_symbol(conformance.symbol)
                .is_none()
                || trait_source != source
                || conformance.name.as_str().rsplit("::").next() != Some(expected_trait)
                || conformance.requirement.as_ref().map(|name| name.as_str())
                    != Some(operation.operation())
                || conformance.alias.is_some()
                || conformance.external_binding.is_some()
                || conformance.via_expression.is_valid()
                || !matches!(arguments, [first, second]
            if names_parameter(*first, accessor.symbol) && names_parameter(*second, value.symbol))
            {
                return Err(invalid());
            }
            Ok(Some(operation))
        }

        pub fn select_target(
            self,
            program: &crate::source_state::TypedTrees,
            accessor: TypeReferenceHandle,
            value: TypeReferenceHandle,
        ) -> Result<AccessorTarget, Diagnostic> {
            let invalid = |reason: &str| {
                Diagnostic::error(format!(
                    "accessor {} application for `{}` with value `{}`: {reason}",
                    self.operation(),
                    program.display_type_reference(accessor),
                    program.display_type_reference(value),
                ))
                .with_refusal_kind(TypingRefusalKind::AccessViewInvalid)
            };
            let accessor_symbol = program.type_reference_table.type_symbol(accessor);
            let mut fields = program.access_view_plans.iter().flat_map(|view| {
                view.fields
                    .iter()
                    .filter(|field| field.accessor_data_symbol == accessor_symbol)
            });
            let Some(field) = fields.next() else {
                return Err(invalid(
                    "requires an exact compiler-issued field accessor; an ordinary or unconstrained generic type grants no operation",
                ));
            };
            if fields.next().is_some() {
                return Err(invalid("accessor identity belongs to more than one field"));
            }
            let (value_leaf, accessor_leaf) = field.projection_leaf(program)?;
            if program.normalized_type_identity(accessor_leaf)
                != program.normalized_type_identity(accessor)
            {
                return Err(invalid(
                    "requires the exact accessor type, not a reference or collection of accessors",
                ));
            }
            if program.normalized_type_identity(value_leaf)
                != program.normalized_type_identity(value)
            {
                return Err(invalid(
                    "value type does not match the accessor's exact value type",
                ));
            }
            let target = field
                .accessor_targets
                .iter()
                .find(|target| target.operation == self.operation())
                .ok_or_else(|| invalid("the access plan does not permit this operation"))?;
            if ScalarAccessorDeclaration::authenticate(program, target.state_symbol)?.is_none() {
                return Err(invalid(
                    "the selected field has no admitted scalar operation declaration",
                ));
            }
            Ok(target.clone())
        }
    }
}
pub(crate) mod sealed_accessors {
    use crate::source_state::types::TypeReferenceNode;
    use diagnostics::{Diagnostic, TypingRefusalKind};
    use symbols::SymbolHandle;

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct ScalarAccessorDeclaration {
        machine: SymbolHandle,
        state: SymbolHandle,
        view: SymbolHandle,
        schema: SymbolHandle,
        policy: SymbolHandle,
        template: SymbolHandle,
        accessor: SymbolHandle,
        field: SymbolHandle,
        access_slot: u32,
        placement_commitment: [u8; 32],
        operation: ScalarAccessorOperation,
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum ScalarAccessorOperation {
        Read,
        Take,
        Write,
        Swap,
    }

    impl ScalarAccessorDeclaration {
        pub const fn machine(&self) -> SymbolHandle {
            self.machine
        }
        pub const fn state(&self) -> SymbolHandle {
            self.state
        }
        pub const fn view(&self) -> SymbolHandle {
            self.view
        }
        pub const fn schema(&self) -> SymbolHandle {
            self.schema
        }
        pub const fn policy(&self) -> SymbolHandle {
            self.policy
        }
        pub const fn template(&self) -> SymbolHandle {
            self.template
        }
        pub const fn accessor(&self) -> SymbolHandle {
            self.accessor
        }
        pub const fn field(&self) -> SymbolHandle {
            self.field
        }
        pub const fn access_slot(&self) -> u32 {
            self.access_slot
        }
        pub const fn placement_commitment(&self) -> [u8; 32] {
            self.placement_commitment
        }
        pub const fn operation(&self) -> ScalarAccessorOperation {
            self.operation
        }
        pub fn authenticate(
            typed: &crate::source_state::TypedTrees,
            symbol: SymbolHandle,
        ) -> Result<Option<Self>, Diagnostic> {
            if !symbol.is_valid() || typed.access_view_plans.is_empty() {
                return Ok(None);
            }
            let mut matches = typed.access_view_plans.iter().flat_map(|view| {
                view.fields.iter().flat_map(move |field| {
                    field.accessor_targets.iter().filter_map(move |target| {
                        (target.machine_symbol == symbol || target.state_symbol == symbol)
                            .then_some((view, field, target))
                    })
                })
            });
            let Some((view, field, target)) = matches.next() else {
                return Ok(None);
            };
            let invalid = |reason: &str| {
                Diagnostic::error(format!(
                    "sealed accessor declaration {:?}: {reason}",
                    symbol,
                ))
                .with_refusal_kind(TypingRefusalKind::AccessViewInvalid)
            };
            if matches.next().is_some() {
                return Err(invalid("target is not unique"));
            }
            if !view.template_symbol.is_valid()
                || typed.symbols.symbol_source_origin(view.template_symbol)
                    != Some(source_admission::SourceOrigin::Toolchain)
            {
                return Err(invalid(
                    "closed view has no exact toolchain template custody",
                ));
            }
            if typed.symbols.sealed_intrinsic(view.template_symbol)
                != Some(language_core::sealed_intrinsics::SealedIntrinsic::PlacedAccessorTemplate)
            {
                return Err(invalid(
                    "template does not belong to the sealed layout interface",
                ));
            }
            let entry = view
                .placement
                .access()
                .plan()
                .entries()
                .get(field.access_key.slot() as usize)
                .ok_or_else(|| invalid("field access slot is absent"))?;
            if entry.key() != field.access_key || entry.access() != &field.access {
                return Err(invalid(
                    "field policy does not rejoin the normalized placement",
                ));
            }
            if typed.primitive_type_reference(field.value_type).is_none()
                && !matches!(field.access, access_vocabulary::FieldAccess::Region { .. })
            {
                return Ok(None);
            }
            let (value_leaf, accessor_leaf) = field.projection_leaf(typed)?;
            let data = typed
                .data_definition_by_symbol(view.data_symbol)
                .ok_or_else(|| invalid("view definition is absent"))?;
            let origin = data
                .generic_instance
                .ok_or_else(|| invalid("closed P/T application is absent"))?;
            let TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                lifetime_arguments,
                ..
            } = typed.type_reference_table.type_reference(origin)
            else {
                return Err(invalid("view origin is not an application"));
            };
            let operands = typed.type_reference_handles(*arguments);
            if *base_symbol != view.template_symbol
                || !lifetime_arguments.is_empty()
                || !matches!(operands, [policy, schema]
            if typed.type_reference_table.type_symbol(*policy) == view.policy_symbol
                && typed.type_reference_table.type_symbol(*schema) == view.schema_symbol)
            {
                return Err(invalid(
                    "view application substituted template, policy or schema",
                ));
            }
            let machine = typed
                .machine(target.machine_symbol)
                .ok_or_else(|| invalid("generated machine is absent"))?;
            let Some([state]) = typed.machine_states(machine).as_array() else {
                return Err(invalid("generated machine has no unique entry"));
            };
            if state.symbol != target.state_symbol
                || machine.body_is_present
                || machine.supply_mode != source_declarations::MachineSupplyMode::Boundary
                || !typed.machine_type_parameters(machine).is_empty()
                || !machine.lifetime_parameters.is_empty()
                || machine.suspends
                || machine.blocks
                || machine.service_reach_is_installation_bound
            {
                return Err(invalid(
                    "generated boundary declaration does not rejoin its target",
                ));
            }
            let operation = match target.operation.as_str() {
                "read" => ScalarAccessorOperation::Read,
                "take" => ScalarAccessorOperation::Take,
                "write" => ScalarAccessorOperation::Write,
                "swap" => ScalarAccessorOperation::Swap,
                _ => return Ok(None),
            };
            if !field
                .access
                .operation_names()
                .contains(&target.operation.as_str())
            {
                return Err(invalid(
                    "normalized field policy does not admit the operation",
                ));
            }
            let parameters = typed.state_parameters(state);
            let Some(first) = parameters.first() else {
                return Err(invalid("accessor argument is absent"));
            };
            let TypeReferenceNode::Reference {
                referee, access, ..
            } = typed.type_reference_node(first.type_reference)
            else {
                return Err(invalid("accessor argument is not borrowed"));
            };
            if typed.normalized_type_identity(*referee)
                != typed.normalized_type_identity(accessor_leaf)
                || *access
                    != if operation == ScalarAccessorOperation::Read {
                        language_core::ReferenceAccess::Shared
                    } else {
                        language_core::ReferenceAccess::Mutable
                    }
            {
                return Err(invalid(
                    "accessor carrier or borrow polarity was substituted",
                ));
            }
            if first.is_mutable != access.is_exclusive()
                || parameters.iter().any(|parameter| {
                    parameter.is_const
                        || parameter.relevance != language_core::BindingRelevance::Relevant
                })
                || parameters
                    .iter()
                    .skip(1)
                    .any(|parameter| parameter.is_mutable)
            {
                return Err(invalid(
                    "scalar parameter modifiers or runtime relevance were substituted",
                ));
            }
            let value_identity = typed.normalized_type_identity(value_leaf);
            let signature_matches = match operation {
                ScalarAccessorOperation::Read | ScalarAccessorOperation::Take => {
                    parameters.len() == 1
                        && typed.normalized_type_identity(state.return_type) == value_identity
                }
                ScalarAccessorOperation::Swap => {
                    parameters.len() == 2
                        && typed.normalized_type_identity(parameters[1].type_reference)
                            == value_identity
                        && typed.normalized_type_identity(state.return_type) == value_identity
                }
                ScalarAccessorOperation::Write => {
                    parameters.len() == 2
                        && typed.normalized_type_identity(parameters[1].type_reference)
                            == value_identity
                        && !state.return_type.is_valid()
                }
            };
            if !signature_matches {
                return Err(invalid("scalar callable signature was substituted"));
            }
            Ok(Some(Self {
                machine: machine.symbol,
                state: state.symbol,
                view: view.data_symbol,
                schema: view.schema_symbol,
                policy: view.policy_symbol,
                template: view.template_symbol,
                accessor: field.accessor_data_symbol,
                field: field.field_symbol,
                access_slot: field.access_key.slot(),
                placement_commitment: view.placement.content_interpretation().commitment(),
                operation,
            }))
        }
    }
}
pub use lifecycle_execution::{AccessContentShape, AccessExecutionDeclaration};
pub use primitive_selection::AccessorPrimitive;
pub use sealed_accessors::{ScalarAccessorDeclaration, ScalarAccessorOperation};

use crate::source_state::types::TypeReferenceHandle;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum AccessLifecyclePlan {
    #[default]
    Absent,
    Evaluated {
        callable: symbols::SymbolHandle,
        operation: AccessLifecycleOperation,
        policy: symbols::SymbolHandle,
        schema: symbols::SymbolHandle,
        policy_machine: symbols::SymbolHandle,
        invocations: arena::HandleSpan<source_text::SourceSpan>,
        target: Option<layout_plans::LayoutTargetFacts>,
        placement: access_admission::ValidatedPlacement,
        storage: AccessLifecycleStorage,
        profile_carrier: Option<TypeReferenceHandle>,
    },
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct AccessLifecycleStorage {
    pub carrier: TypeReferenceHandle,
    pub base: crate::source_state::data::DataField,
    pub length: crate::source_state::data::DataField,
    pub granted: semantic_vocabulary::SemanticDomainId,
    pub vacant: Option<semantic_vocabulary::SemanticDomainId>,
    pub occupied: Option<semantic_vocabulary::SemanticDomainId>,
    pub owner: AccessLifecycleOwner,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum AccessLifecycleOwner {
    #[default]
    Extent,
    Run {
        carrier: TypeReferenceHandle,
        storage: crate::source_state::data::DataField,
        count: crate::source_state::data::DataField,
        singleton: Option<semantic_vocabulary::SemanticDomainId>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum AccessLifecycleOperation {
    Initialize,
    MoveOut,
    View,
    Relocate,
}

impl AccessLifecyclePlan {}

impl crate::source_state::TypedTrees {
    pub fn access_borrow_factory(
        &self,
        mut selected: symbols::SymbolHandle,
    ) -> Option<&crate::source_state::expression::AccessBorrowOperationRequest> {
        let mut visited = Vec::new();
        loop {
            if !self.symbols.symbols().nodes().is_valid(selected) || visited.contains(&selected) {
                return None;
            }
            visited.push(selected);
            // Calls enter the declaration's real first state. Its unique
            // machine owns the factory; a matching name or parent alone
            // cannot supply that correspondence.
            if self.symbols.get(selected).kind == symbols::SymbolKind::State {
                selected = self
                    .unique_machine_by_entry_state_symbol(selected)?
                    .0
                    .symbol;
                continue;
            }
            let mut factories = self
                .access_borrow_factories
                .iter()
                .filter(|row| row.factory == selected);
            if let Some(factory) = factories.next() {
                return factories.next().is_none().then_some(factory);
            }
            let mut applications = self.machine_specializations.for_instance(selected);
            let (Some(application), None) = (applications.next(), applications.next()) else {
                return None;
            };
            selected = application.template;
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct AccessViewPlan {
    pub template_symbol: symbols::SymbolHandle,
    pub data_name: String,
    pub data_symbol: symbols::SymbolHandle,
    pub policy_name: String,
    pub policy_symbol: symbols::SymbolHandle,
    pub policy_plan_machine_symbol: symbols::SymbolHandle,
    pub schema_name: String,
    pub schema_symbol: symbols::SymbolHandle,
    pub placement: access_admission::ValidatedPlacement,
    pub fields: Vec<AccessFieldPlan>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct AccessFieldPlan {
    pub access_key: access_admission::AccessFieldKey,
    pub view_field_symbol: symbols::SymbolHandle,
    pub field_name: String,
    pub member_identity: Option<u64>,
    pub field_symbol: symbols::SymbolHandle,
    pub accessor_name: String,
    pub accessor_type: TypeReferenceHandle,
    pub accessor_data_symbol: symbols::SymbolHandle,
    pub accessor_targets: Vec<AccessorTarget>,
    pub value_type: TypeReferenceHandle,
    pub access: access_vocabulary::FieldAccess,
    pub atomic_resident: Option<AccessAtomicResidentContract>,
}

impl AccessFieldPlan {
    pub fn projection_leaf(
        &self,
        program: &crate::source_state::TypedTrees,
    ) -> Result<(TypeReferenceHandle, TypeReferenceHandle), diagnostics::Diagnostic> {
        let mut value = self.value_type;
        let mut accessor = self.accessor_type;
        loop {
            use crate::source_state::types::TypeReferenceNode;
            match (
                program.type_reference_table.type_reference(value),
                program.type_reference_table.type_reference(accessor),
            ) {
                (
                    TypeReferenceNode::FixedArray {
                        element_type: value_element,
                        ..
                    },
                    TypeReferenceNode::FixedArray {
                        element_type: accessor_element,
                        ..
                    },
                ) if program
                    .closed_fixed_array_length(value)
                    .is_some_and(|count| {
                        count != 0 && program.closed_fixed_array_length(accessor) == Some(count)
                    }) =>
                {
                    value = *value_element;
                    accessor = *accessor_element;
                }
                (_, TypeReferenceNode::Named { symbol, .. })
                    if *symbol == self.accessor_data_symbol
                        && (program.primitive_type_reference(value).is_some()
                            || (matches!(
                                self.access,
                                access_vocabulary::FieldAccess::Region {
                                    observation: access_vocabulary::ObservationModel::Stable,
                                    ..
                                }
                            ) && program
                                .data_definition_by_symbol(
                                    program.type_reference_table.type_symbol(value),
                                )
                                .is_some_and(|data| {
                                    data.supply_mode == language_core::DataSupplyMode::CheckedShape
                                }))) =>
                {
                    return Ok((value, accessor));
                }
                _ => {
                    return Err(diagnostics::Diagnostic::error(format!(
                        "access field `{}` requires corresponding fixed-array dimensions with one exact accessor value",
                        self.field_name,
                    ))
                    .with_refusal_kind(diagnostics::TypingRefusalKind::AccessViewInvalid));
                }
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct AccessAtomicResidentContract {
    pub field_symbol: symbols::SymbolHandle,
    pub resident_type: TypeReferenceHandle,
    pub multiplicity: language_core::Multiplicity,
    pub transfer_width_bits: u16,
    pub compare_exchange: bool,
    pub compare_exchange_once: bool,
    pub observing_results: Vec<AccessAtomicObservingResultContract>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct AccessAtomicObservingResultContract {
    pub operation: language_core::atomic::AtomicObservingCompareExchangeOperation,
    pub result_shape: language_core::atomic::AtomicObservingCompareExchangeResultShape,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct AccessorTarget {
    pub operation: String,
    pub machine_symbol: symbols::SymbolHandle,
    pub state_symbol: symbols::SymbolHandle,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PlanLaidLayout {
    /// The original storage application retains the semantic type and the
    /// complete selected policy arguments. A report of that selection
    /// cannot replace this source occurrence.
    pub application: TypeReferenceHandle,
    pub semantic_type: TypeReferenceHandle,
    pub target_inputs: Vec<layout_plans::LayoutTargetFacts>,
    pub data_name: String,
    pub data_symbol: symbols::SymbolHandle,
    pub field_symbols: Vec<symbols::SymbolHandle>,
    pub schema_symbol: symbols::SymbolHandle,
    pub schema_field_symbols: Vec<symbols::SymbolHandle>,
    pub policy_symbol: symbols::SymbolHandle,
    pub policy_plan_machine_symbol: symbols::SymbolHandle,
    pub schema_argument: Option<PlanLaidSchemaArgument>,
    pub realizations: PlanLaidRealizations,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct PlanLaidSchemaArgument {
    pub abi_version: u16,
    pub fields: arena::HandleSpan<PlanLaidSchemaField>,
    pub cases: arena::HandleSpan<PlanLaidSchemaCase>,
    pub retired_identities: arena::HandleSpan<PlanLaidRetiredIdentity>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct PlanLaidSchemaCase {
    pub symbol: symbols::SymbolHandle,
    pub key: u64,
    pub identity: Option<u64>,
    pub ordinal: u32,
    pub fields: arena::HandleSpan<PlanLaidSchemaField>,
    pub retired: arena::HandleSpan<PlanLaidRetiredIdentity>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct PlanLaidRetiredIdentity {
    pub identity: u64,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct PlanLaidSchemaField {
    pub schema_field: symbols::SymbolHandle,
    pub key: u64,
    pub declaration_position: u32,
    pub identity: Option<u64>,
    pub byte_size: u64,
    pub byte_alignment: u64,
    pub kind: PlanLaidSchemaFieldKind,
    pub layout_source: PlanLaidFieldLayoutSource,
}

impl PlanLaidSchemaField {
    /// A member has one whole-field placement or a complete set of fragments.
    /// A fragmented member has no single addressable byte offset.
    pub fn record_storage(
        &self,
        report: &layout_plans::LayoutPlanReport,
        name: &str,
    ) -> Result<semantic_vocabulary::AuthoredFieldStorage, &'static str> {
        use layout_plans::LayoutPlacementReport;
        use semantic_vocabulary::{
            AuthoredBitFragment, AuthoredBitFragments, AuthoredFieldStorage,
        };
        let mut placements = report
            .entries
            .iter()
            .filter(|entry| {
                entry.member_identity == self.identity
                    && (self.identity.is_some() || entry.field == name)
            })
            .map(|entry| entry.placement)
            .peekable();
        match placements.peek() {
            None => return Err("layout omits a field from its exact schema"),
            Some(LayoutPlacementReport::At { offset }) => {
                let storage = AuthoredFieldStorage::Direct {
                    byte_offset: *offset,
                };
                placements.next();
                return if placements.next().is_none() {
                    Ok(storage)
                } else {
                    Err("layout mixes or repeats whole-field placements")
                };
            }
            _ => {}
        }
        let fragments = placements
            .map(|placement| match placement {
                LayoutPlacementReport::Bits {
                    container,
                    container_width,
                    destination_lsb,
                    source_lsb,
                    width,
                } => Ok(AuthoredBitFragment {
                    container_byte_offset: container,
                    container_width_bits: container_width,
                    destination_lsb,
                    source_lsb,
                    width,
                }),
                _ => Err("layout mixes or repeats whole-field placements"),
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(AuthoredFieldStorage::Fragmented(AuthoredBitFragments::new(
            fragments,
        )))
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum PlanLaidFieldLayoutSource {
    #[default]
    Default,
    Scalar,
    Explicit,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum PlanLaidSchemaFieldKind {
    #[default]
    Scalar,
    Nested,
    Repeated,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum PlanLaidRealizations {
    Invariant(PlanLaidGeometry),
    TargetInputs(arena::HandleSpan<PlanLaidTargetLayout>),
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct PlanLaidTargetLayout {
    pub schema_argument: Option<PlanLaidSchemaArgument>,
    pub target_facts: layout_plans::LayoutTargetFacts,
    pub target: crate::source_state::name::Identifier,
    pub machine: symbols::SymbolHandle,
    pub geometry: PlanLaidGeometry,
}

impl PlanLaidLayout {
    pub fn geometry_for_target<'a>(
        &'a self,
        typed: &'a crate::source_state::TypedTrees,
        target: Option<&str>,
    ) -> Option<&'a PlanLaidGeometry> {
        match &self.realizations {
            PlanLaidRealizations::Invariant(geometry) => Some(geometry),
            PlanLaidRealizations::TargetInputs(span) => {
                let target = target?;
                typed
                    .plan_laid_target_layouts
                    .span(*span)?
                    .iter()
                    .find(|row| row.target.as_str() == target)
                    .map(|row| &row.geometry)
            }
        }
    }

    pub fn geometries<'a>(
        &'a self,
        typed: &'a crate::source_state::TypedTrees,
    ) -> impl Iterator<Item = &'a PlanLaidGeometry> {
        let invariant = match &self.realizations {
            PlanLaidRealizations::Invariant(geometry) => Some(geometry),
            PlanLaidRealizations::TargetInputs(_) => None,
        };
        invariant
            .into_iter()
            .chain(self.target_layouts(typed).iter().map(|row| &row.geometry))
    }

    pub fn target_layouts<'a>(
        &self,
        typed: &'a crate::source_state::TypedTrees,
    ) -> arena::RootRows<'a, PlanLaidTargetLayout> {
        match self.realizations {
            PlanLaidRealizations::Invariant(_) => Default::default(),
            PlanLaidRealizations::TargetInputs(span) => {
                typed.plan_laid_target_layouts.span_or_empty(span)
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PrivateCallbackSlotApplication {
    pub application: crate::source_state::ClosedConformanceApplication,
    pub selection: application_identity::callback_declarations::PrivateCallbackSlotSelection,
}

/// The selected geometry for an exact policy application and target. Consumers
/// that use record offsets must establish that the plan represents a record.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum FixedStoragePlan {
    Record(layout_plans::LayoutPlanReport),
    Tagged(layout_plans::tagged::TaggedSumLayout),
    Overlay {
        record: layout_plans::LayoutPlanReport,
        /// (schema field key, group) in the supplying schema's field order.
        members: Vec<(u64, u64)>,
    },
}

impl FixedStoragePlan {
    pub fn record(&self) -> Result<&layout_plans::LayoutPlanReport, &'static str> {
        match self {
            Self::Record(record) => Ok(record),
            Self::Overlay { .. } => Err("operation requires disjoint record storage"),
            Self::Tagged(_) => {
                Err("operation requires a record layout, but the plan describes a tagged sum")
            }
        }
    }

    pub fn extent(&self) -> Option<layout_plans::StorageGeometry> {
        match self {
            Self::Record(record) | Self::Overlay { record, .. } => {
                Some(layout_plans::StorageGeometry {
                    byte_size: record.size?,
                    byte_alignment: record.align,
                })
            }
            Self::Tagged(sum) => Some(sum.storage),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct PlanLaidGeometry {
    pub validated_layout: FixedStoragePlan,
    pub private_callback_demands:
        Vec<layout_plans::PrivateCallbackLayoutDemandReport<PrivateCallbackSlotApplication>>,
}

impl PlanLaidGeometry {
    pub fn native_layout_report(
        &self,
    ) -> Result<
        layout_plans::NativeLayoutPlanReport<
            application_identity::callback_declarations::PrivateCallbackSlotSelection,
        >,
        &'static str,
    > {
        Ok(layout_plans::NativeLayoutPlanReport {
            layout: match &self.validated_layout {
                FixedStoragePlan::Record(record) | FixedStoragePlan::Overlay { record, .. } => {
                    record.clone()
                }
                FixedStoragePlan::Tagged(_) => return Err("a tagged sum requires its case layout"),
            },
            private_callback_demands: self
                .private_callback_demands
                .iter()
                .map(|demand| layout_plans::PrivateCallbackLayoutDemandReport {
                    slot_application: demand.slot_application.selection.clone(),
                    slot_identity: demand.slot_identity.clone(),
                    layout_subject_identity: demand.layout_subject_identity.clone(),
                    callback_requirement_identity: demand.callback_requirement_identity.clone(),
                    placements: demand.placements.clone(),
                })
                .collect(),
        })
    }
}

impl Default for PlanLaidGeometry {
    fn default() -> Self {
        Self {
            validated_layout: FixedStoragePlan::Record(layout_plans::LayoutPlanReport {
                schema_report_fingerprint: 0,
                entries: Vec::new(),
                offsets: None,
                size: None,
                align: 0,
            }),
            private_callback_demands: Vec::new(),
        }
    }
}
