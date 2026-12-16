use super::applied_identities::{AppliedTypeIdentityScope, normalized_domain_index};
use super::constraint_identity::{atom, compound};
use super::coordinates::CoordinateTag;
use super::identity_context::{
    SubstitutionSemantics, TypeIdentityContext, TypeIdentityQualification, normalize_type_identity,
};
use super::lifetime_parameters::{
    LifetimeParameterIdentity, declaration_lifetime_parameters, lifetime_parameter_name,
};
use super::normalized_identities::{
    NormalizedResultDispatchSet, NormalizedTypeIdentity, TypeIdentityId,
};
use super::result_dispatch_terms::collect_result_dispatch_terms;
use super::{
    callable_identity, derived_declarations, identity_context, portable_machine_applications,
    program_intern_type_identity, storage_identity,
};
use crate::source_state::TypedTrees;
use crate::source_state::data;
use crate::source_state::trait_definition::TraitDefinition;
use crate::source_state::types::TypeReferenceHandle;
use application_identity::type_identity::vocabulary::{Label, TypeForm};
use std::cell::Cell;
use symbols::SymbolHandle;

#[derive(Clone, Copy)]
pub struct TypeIdentityRequest<'a> {
    pub type_reference: TypeReferenceHandle,
    pub binders: &'a [(SymbolHandle, String)],
    pub substitutions: &'a [(SymbolHandle, TypeReferenceHandle)],
    pub qualification: TypeIdentityQualification,
}

impl TypeIdentityRequest<'_> {
    pub const fn ordinary(type_reference: TypeReferenceHandle) -> Self {
        Self {
            type_reference,
            binders: &[],
            substitutions: &[],
            qualification: TypeIdentityQualification::Ordinary,
        }
    }

    pub const fn package_qualified(type_reference: TypeReferenceHandle) -> Self {
        Self {
            type_reference,
            binders: &[],
            substitutions: &[],
            qualification: TypeIdentityQualification::PackageQualified,
        }
    }
}

#[derive(Clone, Copy)]
pub struct ExactOwnerTypeIdentityRequest<'a> {
    pub type_reference: TypeReferenceHandle,
    /// Enclosing declaration and lifetime parameters, used to resolve unnamed
    /// lifetimes in scope. `None` computes a type-only identity.
    pub lifetime_scope: Option<(SymbolHandle, &'a [(LifetimeParameterIdentity, usize)])>,
    pub binders: &'a [(SymbolHandle, String)],
    pub substitutions: &'a [(SymbolHandle, TypeReferenceHandle)],
    pub exact_toolchain_sources: &'a [(source_text::SourceId, [u8; 32])],
}

impl TypedTrees {
    /// Returns the slice of child type references owned by `span`.
    #[inline]
    pub fn type_reference_handles(
        &self,
        span: arena::HandleSpan<TypeReferenceHandle>,
    ) -> &[TypeReferenceHandle] {
        self.tables.type_reference_handles(span)
    }

    /// Returns whether `reference` is a live handle in this typed forest.
    #[inline]
    pub fn contains_type_reference(&self, reference: TypeReferenceHandle) -> bool {
        self.type_reference_table.contains_type_reference(reference)
    }

    /// Strips any outer domain constraints from `reference`.
    #[inline]
    pub fn unconstrained_type_reference(
        &self,
        reference: TypeReferenceHandle,
    ) -> TypeReferenceHandle {
        self.type_reference_table
            .unconstrained_type_reference(reference)
    }

    /// Reads the resolved type-reference row for `reference`.
    #[inline]
    pub fn type_reference(
        &self,
        reference: TypeReferenceHandle,
    ) -> &crate::source_state::types::TypeReferenceNode {
        self.type_reference_table.type_reference(reference)
    }

    /// Returns the domain constraints attached to a constrained type reference.
    #[inline]
    pub fn type_reference_constraints(
        &self,
        constraints: arena::HandleSpan<crate::source_state::types::TypeConstraintNode>,
    ) -> &[crate::source_state::types::TypeConstraintNode] {
        self.type_reference_table.constraints(constraints)
    }

    /// Returns the resolved operand lifetime identities attached to `reference`.
    #[inline]
    pub fn operand_lifetimes(
        &self,
        reference: TypeReferenceHandle,
    ) -> &[LifetimeParameterIdentity] {
        self.type_reference_table.operand_lifetimes(reference)
    }

    /// Returns the declaration symbol owning elided/named lifetimes on `reference`.
    #[inline]
    pub fn operand_lifetime_owner(&self, reference: TypeReferenceHandle) -> SymbolHandle {
        self.type_reference_table.operand_lifetime_owner(reference)
    }

    /// If `reference` is a bare named type, returns its declaration symbol.
    pub fn named_type_symbol(&self, reference: TypeReferenceHandle) -> Option<SymbolHandle> {
        let crate::source_state::types::TypeReferenceNode::Named { symbol, .. } =
            self.type_reference_table.type_reference(reference)
        else {
            return None;
        };
        Some(*symbol)
    }

    /// Returns the nominal carrier symbol if `reference` is either a bare named type
    /// (when `lifetimes` is empty) or a lifetime-only generic application matching `lifetimes`.
    pub fn nominal_carrier_with_lifetimes(
        &self,
        reference: TypeReferenceHandle,
        lifetimes: &[crate::source_state::name::Identifier],
    ) -> Option<SymbolHandle> {
        use crate::source_state::types::TypeReferenceNode;
        match self.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Named { symbol, .. } if lifetimes.is_empty() => Some(*symbol),
            TypeReferenceNode::Generic {
                base_symbol,
                lifetime_arguments,
                arguments,
                ..
            } if arguments.is_empty() && lifetime_arguments.as_slice() == lifetimes => {
                Some(*base_symbol)
            }
            _ => None,
        }
    }

    /// If `reference` is a single-domain-constrained bare named type, returns
    /// `(base_symbol, domain_constraint)`.
    pub fn single_domain_constrained_named(
        &self,
        reference: TypeReferenceHandle,
    ) -> Option<(SymbolHandle, &crate::source_state::types::DomainConstraint)> {
        use crate::source_state::types::{TypeConstraintNode, TypeReferenceNode};
        let TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } = self.type_reference_table.type_reference(reference)
        else {
            return None;
        };
        let TypeReferenceNode::Named { symbol, .. } =
            self.type_reference_table.type_reference(*base_type)
        else {
            return None;
        };
        let [TypeConstraintNode::Domain(domain)] =
            self.type_reference_table.constraints(*constraints)
        else {
            return None;
        };
        Some((*symbol, domain))
    }

    /// Validates a data declaration's `cleanup_selection` and returns its nominal
    /// cleanup operation symbol when it has no explicit application arguments.
    pub fn nominal_data_cleanup_operation(
        &self,
        definition: &data::DataDefinition,
    ) -> Result<Option<SymbolHandle>, &'static str> {
        let Some(selection) = definition.cleanup_selection else {
            return Ok(None);
        };
        let table = &self.expression_table;
        if !table.static_machine_application_is_valid(selection.application) {
            return Err("the selected data cleanup application");
        }
        let app = table.static_machine_application(selection.application);
        let bindings = table.static_machine_application_lifetimes(selection.application);
        let nominal_cleanup = self
            .machine_by_symbol(app.registration_operation)
            .is_some_and(|machine| {
                let ordered_lifetimes = bindings.len() == machine.lifetime_parameters.len()
                    && bindings.len() == definition.lifetime_parameters.len()
                    && bindings
                        .iter()
                        .zip(&machine.lifetime_parameters)
                        .zip(&definition.lifetime_parameters)
                        .all(|((binding, parameter), own)| {
                            binding.parameter == *parameter && binding.argument == *own
                        });
                machine.type_parameters.is_empty()
                    && machine.conformance_bounds.is_empty()
                    && (bindings.is_empty() || ordered_lifetimes)
            });
        if app.lexical_owner != definition.symbol
            || app.registration_operation != app.binding_declaration
            || !app.arguments.is_empty()
            || !nominal_cleanup
            || !app.bindings.is_empty()
            || !app.input_selections.is_empty()
            || !app.selected_machine_arguments.is_empty()
            || app.conformance_selection.is_some()
        {
            return Err("a data cleanup with explicit application arguments");
        }
        Ok(Some(app.registration_operation))
    }

    pub fn closed_data_field_definition(
        &self,
        reference: TypeReferenceHandle,
    ) -> Option<&data::DataDefinition> {
        self.closed_field_owner(reference).map(|(_, data)| data)
    }

    /// Unwraps constraints and `LayoutStorage` wrappers to find the underlying
    /// record type and definition whose fields this value exposes.
    pub(crate) fn closed_field_owner(
        &self,
        mut reference: TypeReferenceHandle,
    ) -> Option<(TypeReferenceHandle, &data::DataDefinition)> {
        for _ in 0..=self.type_reference_table.type_reference_count() {
            if !self.type_reference_table.contains_type_reference(reference) {
                return None;
            }
            if let crate::source_state::types::TypeReferenceNode::Constrained {
                base_type, ..
            } = self.type_reference_table.type_reference(reference)
            {
                reference = *base_type;
                continue;
            }
            match self.layout_storage_arguments(reference) {
                Some(storage) => reference = storage.semantic_type,
                None => return Some((reference, self.closed_data_definition(reference)?)),
            }
        }
        None
    }

    pub fn closed_data_definition(
        &self,
        reference: TypeReferenceHandle,
    ) -> Option<&data::DataDefinition> {
        use crate::source_state::types::TypeReferenceNode;

        if !self.type_reference_table.contains_type_reference(reference) {
            return None;
        }
        if let Some(application) = self.data_application_definition(reference) {
            return self
                .data_application_is_closed(reference)
                .then_some(application);
        }
        let data = match self.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Named { symbol, .. } => {
                self.unique_data_definition_by_symbol(*symbol)?
            }
            TypeReferenceNode::Generic {
                base_symbol,
                lifetime_arguments,
                arguments,
                ..
            } => {
                let owner = self.unique_data_definition_by_symbol(*base_symbol)?;
                if lifetime_arguments.len() != owner.lifetime_parameters.len() {
                    return None;
                }
                let arguments = self.type_reference_table.type_reference_handles(*arguments);
                if arguments.is_empty() {
                    owner
                } else {
                    if arguments.len() != self.data_type_parameters(owner).len() {
                        return None;
                    }
                    let identity = self.normalized_type_identity(reference);
                    let mut instances = self.data_definitions().iter().filter(|data| {
                        let Some(origin) = data.generic_instance else {
                            return false;
                        };
                        data.lifetime_parameters == owner.lifetime_parameters
                            && self.type_reference_table.contains_type_reference(origin)
                            && matches!(self.type_reference_table.type_reference(origin),
                                TypeReferenceNode::Generic { base_symbol: origin_owner, lifetime_arguments, .. }
                                    if origin_owner == base_symbol && lifetime_arguments.is_empty())
                            && self.normalized_type_identity(origin) == identity
                    });
                    let instance = instances.next()?;
                    if instances.next().is_some() {
                        return None;
                    }
                    self.unique_data_definition_by_symbol(instance.symbol)?
                }
            }
            _ => return None,
        };
        data.type_parameters.is_empty().then_some(data)
    }

    pub fn closed_data_constructor_definition(
        &self,
        reference: TypeReferenceHandle,
        authored: SymbolHandle,
    ) -> Option<&data::DataDefinition> {
        self.closed_data_field_definition(reference)?;
        self.data_constructor_definition(reference, authored)
    }

    pub fn data_constructor_definition(
        &self,
        reference: TypeReferenceHandle,
        authored: SymbolHandle,
    ) -> Option<&data::DataDefinition> {
        if !self.type_reference_table.contains_type_reference(reference) {
            return None;
        }
        let reference = self
            .type_reference_table
            .unconstrained_type_reference(reference);
        if let Some(storage) = self.layout_storage_arguments(reference) {
            return self.data_constructor_definition(
                self.type_reference_table
                    .unconstrained_type_reference(storage.semantic_type),
                authored,
            );
        }
        let instance = self
            .data_application_definition(reference)
            .or_else(|| self.closed_data_definition(reference))
            .or_else(|| {
                let crate::source_state::types::TypeReferenceNode::Generic { base_symbol, .. } =
                    self.type_reference_table.type_reference(reference)
                else {
                    return None;
                };
                (base_symbol.is_valid()
                    && self.symbols.symbols().nodes().is_valid(*base_symbol)
                    && self.symbols.get(*base_symbol).kind == symbols::SymbolKind::Trait)
                    .then(|| self.unique_data_definition_by_symbol(*base_symbol))
                    .flatten()
            })?;
        if authored == instance.symbol {
            return Some(instance);
        }
        let identity = self.normalized_type_identity(reference);
        let declaration = |symbol| {
            let nominal = self.unique_data_definition_by_symbol(symbol)?;
            let Some(origin) = nominal.generic_instance else {
                return Some(symbol);
            };
            if !self.type_reference_table.contains_type_reference(origin) {
                return None;
            }
            let crate::source_state::types::TypeReferenceNode::Generic { base_symbol, .. } =
                self.type_reference_table.type_reference(origin)
            else {
                return None;
            };
            (self.normalized_type_identity(origin) == identity).then_some(*base_symbol)
        };
        (declaration(instance.symbol)? == declaration(authored)?).then_some(instance)
    }

    pub fn data_constructor_case(
        &self,
        reference: TypeReferenceHandle,
        authored: SymbolHandle,
        retained: SymbolHandle,
    ) -> Option<&data::DataVariant> {
        use data::DataMember;
        let instance = self.data_constructor_definition(reference, authored)?;
        if !retained.is_valid() || self.symbols.get(retained).kind != symbols::SymbolKind::Variant {
            return None;
        }
        let source_owner = self.symbols.get(retained).parent;
        if source_owner != authored {
            self.data_constructor_definition(reference, source_owner)?;
        }
        let source = if source_owner == instance.symbol {
            instance
        } else {
            self.unique_data_definition_by_symbol(source_owner)?
        };
        let (ordinal, original) = self.data_members(source).iter().enumerate().find_map(
            |(ordinal, member)| match member {
                DataMember::Variant(case) if case.symbol == retained => Some((ordinal, case)),
                _ => None,
            },
        )?;
        let DataMember::Variant(selected) = self.data_members(instance).get(ordinal)? else {
            return None;
        };
        (original.name == selected.name
            && original.identity == selected.identity
            && selected.symbol.is_valid())
        .then_some(selected)
    }

    pub fn data_constructor_field(
        &self,
        reference: TypeReferenceHandle,
        authored: SymbolHandle,
        retained: SymbolHandle,
    ) -> Option<&data::DataField> {
        use data::DataMember;
        let instance = self.data_constructor_definition(reference, authored)?;
        if !self.is_record_field_declaration(retained) {
            return None;
        }
        if self.symbols.get(instance.symbol).kind == symbols::SymbolKind::Trait
            && self.symbols.get(retained).kind == symbols::SymbolKind::State
        {
            return self.data_members(instance).iter().find_map(|member| {
                let DataMember::Field(selected) = member else {
                    return None;
                };
                (selected.symbol == retained
                    && selected.symbol.is_valid()
                    && self.contains_type_reference(selected.type_reference))
                .then_some(selected)
            });
        }
        let parent = self.symbols.get(retained).parent;
        let source_owner = if self.symbols.get(parent).kind == symbols::SymbolKind::Variant {
            self.symbols.get(parent).parent
        } else {
            parent
        };
        if source_owner != authored {
            self.data_constructor_definition(reference, source_owner)?;
        }
        let source = if source_owner == instance.symbol {
            instance
        } else {
            self.unique_data_definition_by_symbol(source_owner)?
        };
        let corresponding_field = |original: &data::DataField, selected: &data::DataField| {
            original.name == selected.name
                && original.identity == selected.identity
                && original.relevance == selected.relevance
                && selected.symbol.is_valid()
                && self.contains_type_reference(selected.type_reference)
        };
        for (ordinal, member) in self.data_members(source).iter().enumerate() {
            match member {
                DataMember::Field(original) if original.symbol == retained => {
                    let DataMember::Field(selected) = self.data_members(instance).get(ordinal)?
                    else {
                        return None;
                    };
                    return corresponding_field(original, selected).then_some(selected);
                }
                DataMember::Variant(original_case) => {
                    let Some((field_ordinal, original)) = self
                        .data_payload_fields(original_case)
                        .iter()
                        .enumerate()
                        .find(|(_, field)| field.symbol == retained)
                    else {
                        continue;
                    };
                    let DataMember::Variant(selected_case) =
                        self.data_members(instance).get(ordinal)?
                    else {
                        return None;
                    };
                    if original_case.name != selected_case.name
                        || original_case.identity != selected_case.identity
                    {
                        return None;
                    }
                    let selected = self.data_payload_fields(selected_case).get(field_ordinal)?;
                    return corresponding_field(original, selected).then_some(selected);
                }
                _ => {}
            }
        }
        None
    }

    fn data_field_declaration_symbol(
        &self,
        mut symbol: SymbolHandle,
    ) -> Result<SymbolHandle, String> {
        if !symbol.is_valid() || self.symbols.get(symbol).kind != symbols::SymbolKind::Field {
            return Ok(symbol);
        }
        for _ in 0..=self.data_definitions().len() {
            let parent = self.symbols.get(symbol).parent;
            if !parent.is_valid() {
                return Err("a field declaration has no retained owner".to_owned());
            }
            let owner = if self.symbols.get(parent).kind == symbols::SymbolKind::Variant {
                self.symbols.get(parent).parent
            } else {
                parent
            };
            if !owner.is_valid() || self.symbols.get(owner).kind != symbols::SymbolKind::Data {
                return Ok(symbol);
            }
            let data = self
                .unique_data_definition_by_symbol(owner)
                .ok_or_else(|| "a field has no unique retained declaration owner".to_owned())?;
            let Some(origin) = data.generic_instance else {
                return Ok(symbol);
            };
            if !self.contains_type_reference(origin) {
                return Err("a specialized field lost its owner application".to_owned());
            }
            if self
                .closed_data_definition(origin)
                .is_none_or(|instance| instance.symbol != data.symbol)
            {
                return Err(
                    "a specialized field origin does not retain its exact data instance".to_owned(),
                );
            }
            let crate::source_state::types::TypeReferenceNode::Generic { base_symbol, .. } =
                self.type_reference_table.type_reference(origin)
            else {
                return Err("a specialized field owner is not a generic application".to_owned());
            };
            let template = self
                .unique_data_definition_by_symbol(*base_symbol)
                .ok_or_else(|| {
                    "a specialized field has no unique original declaration owner".to_owned()
                })?;
            let mut correspondence = None;
            for (ordinal, member) in self.data_members(data).iter().enumerate() {
                match member {
                    data::DataMember::Field(selected) if selected.symbol == symbol => {
                        if let Some(data::DataMember::Field(original)) =
                            self.data_members(template).get(ordinal)
                        {
                            correspondence = Some((selected, original, template.symbol));
                        }
                        break;
                    }
                    data::DataMember::Variant(selected_case) if selected_case.symbol == parent => {
                        if let Some(data::DataMember::Variant(original_case)) =
                            self.data_members(template).get(ordinal)
                            && selected_case.name == original_case.name
                            && selected_case.identity == original_case.identity
                            && let Some((field_ordinal, selected)) = self
                                .data_payload_fields(selected_case)
                                .iter()
                                .enumerate()
                                .find(|(_, field)| field.symbol == symbol)
                            && let Some(original) =
                                self.data_payload_fields(original_case).get(field_ordinal)
                        {
                            correspondence = Some((selected, original, original_case.symbol));
                        }
                        break;
                    }
                    _ => {}
                }
            }
            let Some((selected, original, original_parent)) = correspondence else {
                return Err("a specialized field lost its original member coordinate".to_owned());
            };
            if selected.name != original.name
                || selected.identity != original.identity
                || selected.relevance != original.relevance
                || !original.symbol.is_valid()
                || self.symbols.get(original.symbol).parent != original_parent
                || !self
                    .symbols
                    .same_symbol_source_package(symbol, original.symbol)
            {
                return Err(
                    "a specialized field changed its original declaration custody".to_owned(),
                );
            }
            symbol = original.symbol;
        }
        Err("a field declaration has a cyclic specialization origin".to_owned())
    }

    /// Prefixes a declaration path with its owning file's logical name.
    pub(super) fn file_declaration_path(
        &self,
        symbol: SymbolHandle,
        path: String,
    ) -> Result<String, String> {
        let source = self
            .symbols
            .symbol_provenance_source_span(symbol)
            .and_then(|span| self.symbols.source_file(span));
        self.file_declaration_path_with_source(symbol, source, path)
    }

    pub(super) fn file_declaration_path_with_source(
        &self,
        symbol: SymbolHandle,
        source: Option<&source_admission::SourceFile>,
        path: String,
    ) -> Result<String, String> {
        let Some(source) = source else {
            return Ok(path);
        };
        use language_core::bundled_files::BundledFile;
        // ISA modules publish independent Feature types and query declarations.
        let isa_module = match self
            .symbols
            .bundled_core_file(source.source_span(Default::default()))
        {
            Some(BundledFile::CoreX86_64) => Some("x86_64"),
            Some(BundledFile::CoreAarch64) => Some("aarch64"),
            _ => None,
        };
        if let Some(isa_module) = isa_module {
            return Ok(format!("{isa_module}::{path}"));
        }
        // Core and toolchain-contract declarations keep catalog paths; installed
        // libraries use file-based paths like user packages.
        if matches!(
            source.origin,
            source_admission::SourceOrigin::Toolchain
                | source_admission::SourceOrigin::ToolchainContract
        ) {
            return Ok(path);
        }
        let filename = match self.symbols.source_logical_filename(source.source_id) {
            Some(Ok(name)) => std::borrow::Cow::Borrowed(name),
            Some(Err(error)) => return Err(error.to_owned()),
            None => std::borrow::Cow::Owned(source.logical_filename()?),
        };
        let local = self.symbols.file_member_path(symbol, &path);
        let mut combined = String::with_capacity(filename.len() + 2 + local.len());
        combined.push_str(&filename);
        combined.push_str("::");
        combined.push_str(local);
        Ok(combined)
    }

    /// Returns the declaration path used by the ABI and package review.
    /// Core and toolchain-contract declarations keep catalog paths.
    pub fn authored_declaration_path(&self, symbol: SymbolHandle) -> Result<String, String> {
        if !self.symbols.symbols().nodes().is_valid(symbol) {
            return Err("an authored path contains a stale declaration".to_owned());
        }
        let path = self.file_declaration_path(symbol, self.symbols.display_path(symbol, "::"))?;
        // Disambiguate same-named domains in one file by their subject type.
        if self.symbols.get(symbol).kind == symbols::SymbolKind::Domain {
            self.domain_declaration_path(symbol, path)
        } else {
            Ok(path)
        }
    }

    pub fn normalized_hermetic_symbol_identity(
        &self,
        symbol: SymbolHandle,
    ) -> Result<String, String> {
        if !symbol.is_valid() {
            return Err("a hermetic identity contains an unresolved declaration".to_owned());
        }
        if !self.symbols.symbols().nodes().is_valid(symbol) {
            return Err("a hermetic identity contains a stale declaration".to_owned());
        }
        let symbol = self.data_field_declaration_symbol(symbol)?;
        if let Some(application) = self.closed_requirement_application(symbol) {
            return self.closed_requirement_declaration_identity(symbol, application);
        }
        if let Some(identity) = derived_declarations::nominal_name(
            self,
            symbol,
            &TypeIdentityContext {
                qualification: TypeIdentityQualification::PackageQualified,
                ..Default::default()
            },
            true,
        )
        .map_err(str::to_owned)?
        {
            return Ok(identity);
        }
        let path = self.authored_declaration_path(symbol)?;
        // Append the callable signature so overloads at the same path get
        // distinct declaration identities.
        let callable = if self.symbols.get(symbol).kind == symbols::SymbolKind::Machine {
            let machine = self
                .machine_declaration_for_lexical_scope(symbol)
                .ok_or("a machine identity has no retained declaration")?;
            Some(
                self.machine_callable_identity_text(machine)
                    .ok_or("a machine declaration has no complete callable identity")?,
            )
        } else if let Some((owner, signature)) = self.trait_machine_signature(symbol) {
            Some(self.trait_requirement_callable_identity_text(owner, signature))
        } else {
            None
        };
        let path = match callable {
            Some(callable) => {
                application_identity::type_identity::encoding::callable_declaration_path(
                    &path, &callable,
                )
            }
            // Tag constants and conformances so they do not collide with
            // same-named types in the same file.
            None if self.symbols.get(symbol).kind == symbols::SymbolKind::Const => {
                atom(CoordinateTag::Const, &path)
            }
            None if self.symbols.get(symbol).kind == symbols::SymbolKind::Conformance => {
                atom(CoordinateTag::Conformance, &path)
            }
            None if self.symbols.get(symbol).kind == symbols::SymbolKind::CallableContract => {
                self.callable_contract_source_path(symbol, path)?
            }
            None => path,
        };
        if let Some(package) = self.symbols.symbol_package_identity(symbol) {
            return Ok(
                application_identity::type_identity::package_declaration_identity(package, &path),
            );
        }
        match self.symbols.symbol_source_origin(symbol) {
            Some(source_admission::SourceOrigin::Toolchain) => Ok(format!("toolchain::{path}")),
            Some(source_admission::SourceOrigin::ToolchainLibrary) => {
                Ok(format!("toolchain-library::{path}"))
            }
            Some(source_admission::SourceOrigin::ToolchainContract) => {
                Ok(format!("toolchain-contract::{path}"))
            }
            Some(origin) => Err(format!(
                "declaration `{path}` has non-hermetic source origin `{origin:?}`"
            )),
            None => Err(format!(
                "declaration `{path}` has no retained source/package provenance"
            )),
        }
    }

    fn callable_contract_source_path(
        &self,
        symbol: SymbolHandle,
        path: String,
    ) -> Result<String, String> {
        let span = self
            .symbols
            .symbol_provenance_source_span(symbol)
            .ok_or("a callable declaration has no authored source occurrence")?;
        let source = self
            .symbols
            .source_file(span)
            .ok_or("a callable declaration lost its immutable source custody")?;
        if span.span.start >= span.span.end
            || source.source.get(span.span.start..span.span.end).is_none()
        {
            return Err("a callable declaration has an invalid authored source occurrence".into());
        }
        // Identify each callable type by its package-relative file path and span;
        // publication verifies file contents separately.
        let virtual_path = source.path.components().count() == 1
            && source
                .path
                .to_str()
                .is_some_and(|path| path.starts_with('<') && path.ends_with('>'));
        if matches!(
            source.origin,
            source_admission::SourceOrigin::ToolchainContract
                | source_admission::SourceOrigin::ToolchainLibrary
        ) && virtual_path
        {
            return Err("installed toolchain files require an owned source path".into());
        }
        if source.origin == source_admission::SourceOrigin::User
            && source.package_identity.is_none()
        {
            return Err("a callable declaration has no reconciled package identity".into());
        }
        let virtual_source =
            source.origin == source_admission::SourceOrigin::Toolchain && virtual_path;
        let relative = if virtual_source {
            source.path.as_path()
        } else {
            source
                .path
                .strip_prefix(&source.package_root)
                .map_err(|_| "a callable declaration source is outside its owning root")?
        };
        let components =
            source_admission::source_identity::canonical_path_components(relative, &source.path)?;
        let namespace = if source.origin.is_toolchain() && !virtual_source {
            let namespace = source
                .package_root
                .file_name()
                .and_then(|name| name.to_str())
                .ok_or("a callable declaration toolchain root has no canonical UTF-8 namespace")?;
            atom(CoordinateTag::Owner, namespace)
        } else {
            String::new()
        };
        let relative = compound(
            CoordinateTag::Path,
            components
                .iter()
                .map(|component| atom(CoordinateTag::Name, component)),
        );
        let occurrence = format!(
            "source-occurrence-v1:{namespace}{relative}@{}..{}",
            span.span.start, span.span.end
        );
        Ok(compound(
            CoordinateTag::Declaration,
            [
                atom(CoordinateTag::Path, &path),
                atom(CoordinateTag::Owner, &occurrence),
            ],
        ))
    }

    fn domain_declaration_path(
        &self,
        symbol: SymbolHandle,
        path: String,
    ) -> Result<String, String> {
        let declaration = self
            .domain_definition(symbol)
            .ok_or("a domain identity has no retained declaration")?;
        let subject = crate::source_state::reflection::construction::schema_type_identity(
            self,
            declaration.target_type,
            declaration.symbol,
        )
        .map_err(|detail| format!("a domain identity lost its declared subject: {detail}"))?;
        // Include the domain's full subject type so declarations sharing a name
        // across different types stay distinct.
        Ok(compound(
            CoordinateTag::Declaration,
            [
                atom(CoordinateTag::Path, &path),
                compound(CoordinateTag::Owner, [subject]),
            ],
        ))
    }

    fn closed_requirement_declaration_identity(
        &self,
        symbol: SymbolHandle,
        application: crate::source_state::ClosedRequirementApplication<'_>,
    ) -> Result<String, String> {
        let live = |symbol| self.symbols.symbols().nodes().is_valid(symbol);
        if !live(application.template)
            || !live(application.declaring_trait)
            || self.symbols.get(symbol).generated_from != application.template
            || application.signature.symbol != symbol
        {
            return Err("a closed requirement identity lost its declaration origin".into());
        }
        let owner = self
            .trait_definition_by_symbol(application.declaring_trait)
            .ok_or("a closed requirement identity lost its declaring trait")?;
        let declared = self
            .trait_machine_signature_by_symbol(owner, application.template)
            .ok_or("a closed requirement identity lost its original requirement")?;
        if !self
            .expression_table
            .static_machine_application_is_valid(application.application)
        {
            return Err("a closed requirement identity has a stale application".into());
        }
        let source = self.static_machine_application(application.application);
        if source.registration_operation != application.template
            || source.binding_declaration != application.template
            || !live(source.lexical_owner)
        {
            return Err("a closed requirement identity applies another declaration".into());
        }
        let parameters = self.state_signature_type_parameters(declared);
        let bindings = self.static_machine_application_bindings(application.application);
        if parameters.len() != bindings.len()
            || parameters.len()
                != self
                    .static_machine_application_arguments(application.application)
                    .len()
            || parameters.len() != application.local_arguments.len()
            || parameters.len() != application.portable_local_arguments.len()
            || parameters.len() != application.invocation_contract_parameters.len()
            || self.trait_type_parameters(owner).len() != application.trait_arguments.len()
        {
            return Err("a closed requirement identity has an incomplete argument tuple".into());
        }
        if application
            .trait_arguments
            .iter()
            .copied()
            .chain(
                application
                    .local_arguments
                    .iter()
                    .map(|argument| argument.type_reference()),
            )
            .any(|reference| !self.contains_type_reference(reference))
        {
            return Err("a closed requirement identity has a stale argument".into());
        }
        let outer = self
            .type_identity_text(application.portable_trait_application_identity)
            .filter(|identity| !identity.is_empty())
            .ok_or("a closed requirement identity lost its portable trait application")?;
        let mut arguments = Vec::with_capacity(parameters.len());
        for (ordinal, parameter) in parameters.iter().enumerate() {
            let binding = &bindings[ordinal];
            if !live(parameter.symbol) || binding.parameter != parameter.symbol {
                return Err("a closed requirement identity binds another parameter".into());
            }
            let kind = match (&parameter.kind, &binding.value) {
                (
                    crate::source_state::data::TypeParameterKind::Value { .. },
                    crate::source_state::static_applications::StaticMachineBindingValue::RuntimeValue { .. },
                ) => "runtime-carrier",
                _ => portable_machine_applications::static_binding_operand(
                    &parameter.kind,
                    &binding.value,
                )?
                .0,
            };
            if matches!(
                application.local_arguments[ordinal],
                crate::source_state::RequirementLocalArgument::RuntimeValue { .. }
            ) != matches!(
                binding.value,
                crate::source_state::static_applications::StaticMachineBindingValue::RuntimeValue { .. }
            ) {
                return Err("a closed requirement identity changes an argument's category".into());
            }
            let identity = application.portable_local_arguments[ordinal];
            if self
                .type_identities
                .text(identity)
                .is_none_or(|text| text.is_empty())
            {
                return Err("a closed requirement identity lost a portable argument".into());
            }
            let argument = self
                .requirement_argument_identity_text(application.local_arguments[ordinal], identity)
                .ok_or("a closed requirement identity lost a portable argument")?;
            arguments.push(compound(
                CoordinateTag::Parameter,
                [atom(Label::Kind, kind), argument],
            ));
        }
        // A transparent refinement closes a second instance of the same
        // requirement with a narrower contract, so its applications are
        // part of the instance's identity.
        let refinements = application
            .trait_scope
            .scope(self)
            .and_then(|scope| scope.portable_refinement_identities(self))
            .ok_or("a closed requirement identity lost its contract scope")?;
        // Closed requirement instances share a display name, so encode the
        // template, trait application, and local arguments instead.
        let mut parts = vec![
            atom(
                CoordinateTag::Template,
                &self.normalized_hermetic_symbol_identity(application.template)?,
            ),
            atom(CoordinateTag::TraitApplication, &outer),
            compound(CoordinateTag::LocalArguments, arguments),
        ];
        if !refinements.is_empty() {
            parts.push(compound(CoordinateTag::Refinements, refinements));
        }
        Ok(compound(CoordinateTag::ClosedRequirement, parts))
    }

    pub fn normalized_type_identity(
        &self,
        type_reference: TypeReferenceHandle,
    ) -> NormalizedTypeIdentity {
        self.type_identity(TypeIdentityRequest::ordinary(type_reference))
    }

    pub fn type_identity_text(&self, identity: TypeIdentityId) -> Option<String> {
        self.type_identities.text(identity).map(str::to_owned)
    }

    pub fn requirement_argument_identity_text(
        &self,
        argument: crate::source_state::RequirementLocalArgument,
        identity: NormalizedTypeIdentity,
    ) -> Option<String> {
        let text = self.type_identity_text(identity)?;
        Some(match argument {
            crate::source_state::RequirementLocalArgument::Static(_) => text,
            crate::source_state::RequirementLocalArgument::RuntimeValue { .. } => {
                atom(CoordinateTag::RuntimeValueCarrier, &text)
            }
        })
    }

    pub fn normalized_type_identity_text(&self, type_reference: TypeReferenceHandle) -> String {
        self.type_identity_text(self.normalized_type_identity(type_reference))
            .unwrap_or_default()
    }

    /// Formats a domain application using `declaration_identity` and the
    /// domain's canonical type and const arguments.
    pub fn domain_application_identity(
        &self,
        declaration: SymbolHandle,
        identity: semantic_vocabulary::SemanticDomainId,
        declaration_identity: &str,
        toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    ) -> Result<String, &'static str> {
        self.domain_application_identity_in_scope(
            declaration,
            identity,
            declaration_identity,
            toolchain_sources,
            &[],
            &[],
        )
    }

    pub fn domain_application_identity_in_scope(
        &self,
        declaration: SymbolHandle,
        identity: semantic_vocabulary::SemanticDomainId,
        declaration_identity: &str,
        toolchain_sources: &[(source_text::SourceId, [u8; 32])],
        substitutions: &[(SymbolHandle, TypeReferenceHandle)],
        scope_starts: &[usize],
    ) -> Result<String, &'static str> {
        let parts = self.canonical_domain_arguments(
            declaration,
            identity,
            toolchain_sources,
            substitutions,
            scope_starts,
        )?;
        if parts.is_empty() {
            return Ok(declaration_identity.to_owned());
        }
        Ok(compound(
            TypeForm::Generic,
            std::iter::once(atom(Label::Name, declaration_identity)).chain(parts),
        ))
    }

    /// Returns a domain instance's canonical arguments in declaration order,
    /// including the base type and any type or value indices.
    pub fn canonical_domain_arguments(
        &self,
        declaration: SymbolHandle,
        identity: semantic_vocabulary::SemanticDomainId,
        toolchain_sources: &[(source_text::SourceId, [u8; 32])],
        substitutions: &[(SymbolHandle, TypeReferenceHandle)],
        scope_starts: &[usize],
    ) -> Result<Vec<String>, &'static str> {
        let arguments = self
            .domain_arguments_for_instance(declaration, identity)
            .ok_or("domain identity lost its complete application")?;
        if arguments.is_empty() {
            return Ok(Vec::new());
        }
        let definition = self
            .domain_definition(declaration)
            .ok_or("domain identity lost its declaration")?;
        let parameters = self.domain_type_parameters(definition);
        if parameters.len() != arguments.len() {
            return Err("domain identity has an incomplete declaration telescope");
        }
        let invalid = Cell::new(false);
        let context = TypeIdentityContext {
            qualification: TypeIdentityQualification::PackageQualified,
            exact_toolchain_sources: toolchain_sources,
            missing_exact_nominal_owner: Some(&invalid),
            invalid_application: Some(&invalid),
            invalid_index_argument: Some(&invalid),
            substitutions,
            substitution_scope_starts: scope_starts,
            ..Default::default()
        };
        let parts = parameters
            .iter()
            .zip(arguments)
            .map(|(parameter, argument)| {
                normalized_domain_index(self, parameter, *argument, &context)
            })
            .collect();
        if invalid.get() {
            return Err("domain identity has an unresolved or unowned application argument");
        }
        Ok(parts)
    }

    pub fn validate_runtime_membership_application(
        &self,
        membership: &crate::source_state::domain::ProofMembershipFact,
        substitutions: &[(SymbolHandle, TypeReferenceHandle)],
        scope_starts: &[usize],
    ) -> Result<(), &'static str> {
        if !membership.domain_symbol.is_valid() || !membership.semantic_domain.is_valid() {
            return Err("runtime membership has no exact domain application");
        }
        let supplied = self
            .type_reference_table
            .type_reference_handles(membership.domain_arguments);
        let retained = self
            .domain_arguments_for_instance(membership.domain_symbol, membership.semantic_domain)
            .ok_or("runtime membership has no retained domain index arguments")?;
        let family = self
            .domain_definition(membership.domain_symbol)
            .ok_or("runtime membership lost its domain family")?;
        let parameters = self.domain_type_parameters(family);
        if parameters.len() != retained.len() {
            return Err("runtime membership lost its complete domain telescope");
        }
        let retained = &retained[usize::from(
            crate::source_state::domain::has_carrier_parameter(self, family),
        )..];
        if supplied.len() != retained.len() {
            return Err("runtime membership changes its domain index arguments");
        }
        if let Some(occurrence) = membership.authored_domain_selection {
            let selected = self
                .authored_declaration_selections()
                .get(occurrence)
                .and_then(|selection| selection.target().as_resolved().copied())
                .map(|selected| selected.selected_symbol());
            let selected_leaf = selected.is_some_and(|symbol| {
                self.domain_definition(symbol)
                    .is_some_and(|domain| domain.alias.is_some())
                    && crate::source_state::domain::expanded_alias_members(self, symbol).is_ok_and(
                        |members| {
                            members.into_iter().any(|(member, identity)| {
                                member.symbol == membership.domain_symbol
                                    && identity == membership.semantic_domain
                            })
                        },
                    )
            });
            if selected != Some(membership.domain_symbol) && !selected_leaf {
                return Err("runtime membership changes its authored domain declaration");
            }
        }
        let invalid = Cell::new(false);
        let context = TypeIdentityContext {
            qualification: TypeIdentityQualification::PackageQualified,
            substitutions,
            substitution_scope_starts: scope_starts,
            invalid_application: Some(&invalid),
            invalid_index_argument: Some(&invalid),
            ..Default::default()
        };
        self.domain_definition_for_instance(membership.domain_symbol, membership.semantic_domain)
            .ok_or("runtime membership lost its domain definition")?;
        if supplied.iter().zip(retained).any(|(actual, expected)| {
            let actual = normalize_type_identity(self, *actual, &context);
            let expected = normalize_type_identity(self, *expected, &context);
            !actual.is_valid() || !expected.is_valid() || actual != expected
        }) || invalid.get()
        {
            return Err("runtime membership changes or loses its exact domain index arguments");
        }
        Ok(())
    }

    /// Returns true if `fact` merely repeats a domain already written on one of
    /// `formals`. Parameter type checks and `signature_predicates` already cover
    /// that domain; facts on other values or domains still need checking.
    pub fn fact_restates_formal_domain(
        &self,
        formals: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
        fact: &crate::source_state::domain::ProofFact,
    ) -> bool {
        use crate::source_state::domain::ProofFact;
        use crate::source_state::expression::ExpressionNode;
        use crate::source_state::types::{
            DomainConstraintSubject, TypeConstraintNode, TypeReferenceNode,
        };
        let typed = self;
        if formals.is_empty() {
            return false;
        }
        let ProofFact::Membership(membership) = fact else {
            return false;
        };
        if !membership.domain_symbol.is_valid()
            || !typed.expression_table.expression_is_valid(membership.value)
        {
            return false;
        }
        let identity = if membership.semantic_domain.is_valid() {
            membership.semantic_domain
        } else {
            let Some(declaration) = typed
                .domain_definition(membership.domain_symbol)
                .filter(|declaration| typed.domain_type_parameters(declaration).is_empty())
            else {
                return false;
            };
            declaration.semantic_id
        };
        if typed
            .domain_arguments_for_instance(membership.domain_symbol, identity)
            .is_none()
        {
            return false;
        }
        let ExpressionNode::Name(path) = typed.expression_table.expression(membership.value) else {
            return false;
        };
        if path.static_application.is_valid()
            || path.reserved_result_of.is_valid()
            || typed.expression_table.name_path_members(path.members).len() != 1
        {
            return false;
        }
        let Some(formal) = path
            .resolved_symbol()
            .and_then(|symbol| formals.iter().find(|parameter| parameter.symbol == symbol))
        else {
            return false;
        };
        let mut reference = formal.type_reference;
        while reference.is_valid() {
            match typed.type_reference_table.type_reference(reference) {
                // Unwrap references to check domains on the referent type.
                TypeReferenceNode::Reference { referee, .. } => reference = *referee,
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => {
                    if typed
                        .type_reference_table
                        .constraints(*constraints)
                        .iter()
                        .any(|constraint| {
                            matches!(constraint, TypeConstraintNode::Domain(domain)
                            if domain.subject == DomainConstraintSubject::Declared
                                && domain.symbol == membership.domain_symbol
                                && domain.semantic_id == identity)
                        })
                    {
                        return true;
                    }
                    reference = *base_type;
                }
                _ => return false,
            }
        }
        false
    }

    pub fn runtime_membership_domain_identity(
        &self,
        membership: &crate::source_state::domain::ProofMembershipFact,
        toolchain_sources: &[(source_text::SourceId, [u8; 32])],
        substitutions: &[(SymbolHandle, TypeReferenceHandle)],
        scope_starts: &[usize],
    ) -> Result<String, &'static str> {
        self.validate_runtime_membership_application(membership, substitutions, scope_starts)?;
        let declaration = self
            .exact_owner_nominal_identity(membership.domain_symbol, toolchain_sources)
            .and_then(|identity| self.type_identity_text(identity))
            .filter(|identity| !identity.is_empty())
            .ok_or("runtime membership has no exact domain declaration identity")?;
        self.domain_application_identity_in_scope(
            membership.domain_symbol,
            membership.semantic_domain,
            &declaration,
            toolchain_sources,
            substitutions,
            scope_starts,
        )
    }

    pub fn normalized_nominal_type_identity(
        &self,
        symbol: SymbolHandle,
    ) -> Option<NormalizedTypeIdentity> {
        if !symbol.is_valid() || self.symbols.display_path(symbol, "::").is_empty() {
            return None;
        }
        derived_declarations::nominal_name(self, symbol, &TypeIdentityContext::default(), false)
            .ok()?;
        if let Some(origin) = self
            .data_definition_by_symbol(symbol)
            .and_then(|data| data.generic_instance)
        {
            return Some(self.normalized_type_identity(origin));
        }
        Some(program_intern_type_identity(
            self,
            compound(
                TypeForm::Named,
                [identity_context::normalize_const_or_nominal_name(
                    self,
                    symbol,
                    "",
                    Label::Name,
                    &TypeIdentityContext::default(),
                )],
            ),
        ))
    }

    pub fn package_qualified_type_identity(
        &self,
        type_reference: TypeReferenceHandle,
    ) -> NormalizedTypeIdentity {
        self.type_identity(TypeIdentityRequest::package_qualified(type_reference))
    }

    pub fn package_qualified_type_identity_text(
        &self,
        type_reference: TypeReferenceHandle,
    ) -> String {
        self.type_identity_text(self.package_qualified_type_identity(type_reference))
            .unwrap_or_default()
    }

    pub fn type_identity_request_text(&self, request: TypeIdentityRequest<'_>) -> String {
        self.type_identity_text(self.type_identity(request))
            .unwrap_or_default()
    }

    pub fn type_identity(&self, request: TypeIdentityRequest<'_>) -> NormalizedTypeIdentity {
        self.type_identity_with_substitution_semantics(
            request,
            SubstitutionSemantics::Transitive,
            &[],
        )
    }

    pub fn storage_type_identity(
        &self,
        request: TypeIdentityRequest<'_>,
    ) -> NormalizedTypeIdentity {
        normalize_type_identity(
            self,
            request.type_reference,
            &TypeIdentityContext {
                storage_value_indices: true,
                binders: request.binders,
                substitutions: request.substitutions,
                qualification: request.qualification,
                ..TypeIdentityContext::default()
            },
        )
    }

    pub fn type_identity_with_simultaneous_substitutions(
        &self,
        request: TypeIdentityRequest<'_>,
    ) -> NormalizedTypeIdentity {
        self.type_identity_with_substitution_semantics(
            request,
            SubstitutionSemantics::Simultaneous,
            &[],
        )
    }

    /// Checks whether `actual` matches `declared` under `substitutions`, comparing
    /// unevaluated const expressions if their evaluated identities differ.
    pub fn same_formed_member_type(
        &self,
        declared: TypeReferenceHandle,
        actual: TypeReferenceHandle,
        substitutions: &[(SymbolHandle, TypeReferenceHandle)],
    ) -> bool {
        if self.type_identity_with_simultaneous_substitutions(TypeIdentityRequest {
            substitutions,
            ..TypeIdentityRequest::ordinary(declared)
        }) == self.normalized_type_identity(actual)
        {
            return true;
        }
        let invalid = Cell::new(false);
        let identity = |reference, bindings| {
            normalize_type_identity(
                self,
                reference,
                &TypeIdentityContext {
                    substitutions: bindings,
                    substitution_semantics: SubstitutionSemantics::Simultaneous,
                    formation_source: true,
                    invalid_index_argument: Some(&invalid),
                    ..Default::default()
                },
            )
        };
        let expected = identity(declared, substitutions);
        expected == identity(actual, &[]) && !invalid.get()
    }

    pub fn independent_value_index(
        &self,
        owner: SymbolHandle,
        parameter: &data::TypeParameter,
    ) -> bool {
        storage_identity::independent_value_index(self, owner, parameter)
    }

    pub fn scoped_type_identity(
        &self,
        request: TypeIdentityRequest<'_>,
        scope_starts: &[usize],
    ) -> NormalizedTypeIdentity {
        self.type_identity_with_substitution_semantics(
            request,
            SubstitutionSemantics::Transitive,
            scope_starts,
        )
    }

    pub fn scoped_storage_type_identity(
        &self,
        request: TypeIdentityRequest<'_>,
        scope_starts: &[usize],
    ) -> NormalizedTypeIdentity {
        normalize_type_identity(
            self,
            request.type_reference,
            &TypeIdentityContext {
                storage_value_indices: true,
                binders: request.binders,
                substitutions: request.substitutions,
                substitution_scope_starts: scope_starts,
                qualification: request.qualification,
                ..TypeIdentityContext::default()
            },
        )
    }

    pub fn scoped_declared_carrier_identity(
        &self,
        request: TypeIdentityRequest<'_>,
        scope_starts: &[usize],
    ) -> Option<NormalizedTypeIdentity> {
        self.scoped_source_identity(request, scope_starts, None, false)
    }

    pub fn scoped_carrier_identity_in_region_scope(
        &self,
        request: TypeIdentityRequest<'_>,
        scope_starts: &[usize],
        owner: SymbolHandle,
    ) -> Option<NormalizedTypeIdentity> {
        self.scoped_source_identity(request, scope_starts, Some(owner), true)
    }

    pub(crate) fn scoped_type_identity_in_region_scope(
        &self,
        request: TypeIdentityRequest<'_>,
        scope_starts: &[usize],
        owner: SymbolHandle,
    ) -> Option<NormalizedTypeIdentity> {
        self.scoped_source_identity(request, scope_starts, Some(owner), false)
    }

    fn scoped_source_identity(
        &self,
        request: TypeIdentityRequest<'_>,
        scope_starts: &[usize],
        owner: Option<SymbolHandle>,
        erase_constraints: bool,
    ) -> Option<NormalizedTypeIdentity> {
        if !self.contains_type_reference(request.type_reference) {
            return None;
        }
        let invalid = Cell::new(false);
        let identity = normalize_type_identity(
            self,
            request.type_reference,
            &TypeIdentityContext {
                declared_carrier: owner.is_none(),
                erase_constraints,
                substitutions: request.substitutions,
                substitution_scope_starts: scope_starts,
                application_owner: owner.unwrap_or_else(SymbolHandle::invalid),
                application_argument_owner: owner.unwrap_or_else(SymbolHandle::invalid),
                invalid_application: Some(&invalid),
                encountered_elided_regions: Some(&invalid),
                invalid_index_argument: Some(&invalid),
                qualification: request.qualification,
                ..TypeIdentityContext::default()
            },
        );
        (!invalid.get()).then_some(identity)
    }

    pub fn region_free_scoped_type_identity(
        &self,
        request: TypeIdentityRequest<'_>,
        scope_starts: &[usize],
    ) -> Option<NormalizedTypeIdentity> {
        if !self.contains_type_reference(request.type_reference) {
            return None;
        }
        let encountered_regions = Cell::new(false);
        let identity = normalize_type_identity(
            self,
            request.type_reference,
            &TypeIdentityContext {
                binders: request.binders,
                substitutions: request.substitutions,
                substitution_scope_starts: scope_starts,
                encountered_regions: Some(&encountered_regions),
                qualification: request.qualification,
                ..TypeIdentityContext::default()
            },
        );
        (!encountered_regions.get()).then_some(identity)
    }

    fn type_identity_with_substitution_semantics(
        &self,
        request: TypeIdentityRequest<'_>,
        substitution_semantics: SubstitutionSemantics,
        substitution_scope_starts: &[usize],
    ) -> NormalizedTypeIdentity {
        normalize_type_identity(
            self,
            request.type_reference,
            &TypeIdentityContext {
                binders: request.binders,
                substitutions: request.substitutions,
                substitution_semantics,
                substitution_scope_starts,
                active_const_substitutions: &[],
                exact_toolchain_sources: &[],
                missing_exact_nominal_owner: None,
                qualification: request.qualification,
                ..TypeIdentityContext::default()
            },
        )
    }

    pub fn exact_owner_type_identity(
        &self,
        request: ExactOwnerTypeIdentityRequest<'_>,
    ) -> Option<NormalizedTypeIdentity> {
        self.exact_applied_owner_type_identity(request, &[])
    }

    /// Normalizes an applied declaration argument using the enclosing scope's
    /// binders and exact source-owner identities.
    pub fn exact_applied_owner_type_identity(
        &self,
        request: ExactOwnerTypeIdentityRequest<'_>,
        scopes: &[AppliedTypeIdentityScope<'_>],
    ) -> Option<NormalizedTypeIdentity> {
        let missing_exact_nominal_owner = Cell::new(false);
        let invalid = Cell::new(false);
        let (lifetime_owner, lifetime_binders) = request
            .lifetime_scope
            .unwrap_or((SymbolHandle::invalid(), &[]));
        if request.lifetime_scope.is_some() && !lifetime_owner.is_valid() {
            return None;
        }
        if request.lifetime_scope.is_some_and(|(_, binders)| {
            binders
                .iter()
                .any(|(region, _)| lifetime_parameter_name(self, *region).is_none())
        }) {
            return None;
        }
        let identity = normalize_type_identity(
            self,
            request.type_reference,
            &TypeIdentityContext {
                binders: request.binders,
                application_scopes: scopes,
                application_owner: scopes
                    .last()
                    .map_or(lifetime_owner, |scope| scope.declaration),
                application_argument_owner: lifetime_owner,
                lifetime_binders,
                invalid_application: request.lifetime_scope.map(|_| &invalid),
                encountered_elided_regions: request.lifetime_scope.map(|_| &invalid),
                substitutions: request.substitutions,
                substitution_semantics: SubstitutionSemantics::Transitive,
                active_const_substitutions: &[],
                exact_toolchain_sources: request.exact_toolchain_sources,
                missing_exact_nominal_owner: Some(&missing_exact_nominal_owner),
                qualification: TypeIdentityQualification::PackageQualified,
                ..TypeIdentityContext::default()
            },
        );
        (!missing_exact_nominal_owner.get() && !invalid.get()).then_some(identity)
    }

    pub fn exact_owner_nominal_identity(
        &self,
        symbol: SymbolHandle,
        exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    ) -> Option<NormalizedTypeIdentity> {
        if !symbol.is_valid() || !self.symbols.symbols().nodes().is_valid(symbol) {
            return None;
        }
        let path = self.symbols.display_path(symbol, "::");
        if path.is_empty() {
            return None;
        }
        let path = if self.symbols.get(symbol).kind == symbols::SymbolKind::Domain {
            self.domain_declaration_path(symbol, path).ok()?
        } else {
            path
        };
        let missing_exact_nominal_owner = Cell::new(false);
        let identity = program_intern_type_identity(
            self,
            TypeIdentityContext {
                binders: &[],
                substitutions: &[],
                substitution_semantics: SubstitutionSemantics::Transitive,
                active_const_substitutions: &[],
                exact_toolchain_sources,
                missing_exact_nominal_owner: Some(&missing_exact_nominal_owner),
                qualification: TypeIdentityQualification::PackageQualified,
                ..TypeIdentityContext::default()
            }
            .qualify_non_binder_name(self, symbol, path),
        );
        (!missing_exact_nominal_owner.get()).then_some(identity)
    }

    pub fn normalized_result_dispatch_set(
        &self,
        type_reference: TypeReferenceHandle,
    ) -> NormalizedResultDispatchSet {
        let mut terms = Vec::new();
        collect_result_dispatch_terms(self, type_reference, &mut terms, &mut Vec::new());
        if terms.len() > 1 {
            if !terms.is_sorted() {
                terms.sort_unstable();
            }
            terms.dedup();
        }
        NormalizedResultDispatchSet { terms }
    }

    pub(super) fn machine_callable_identity_parts(
        &self,
        machine: &crate::source_state::machine::Machine,
    ) -> Option<callable_identity::CallableIdentityParts> {
        let entry = self.machine_states(machine).first()?;
        let module = self.symbols.symbol_module(machine.symbol);
        let parent = self.symbols.get(machine.symbol).parent;
        let lexical_path =
            if parent.is_valid() && self.symbols.get(parent).kind == symbols::SymbolKind::Machine {
                let owner = self.machine_declaration_for_lexical_scope(parent)?;
                let owner_identity = self.machine_callable_identity_text(owner)?;
                let owner_digest = wire::digest_encoder::DomainDigestEncoder::content(
                    b"omega.nested-machine-owner.v1\0",
                    owner_identity.as_bytes(),
                );
                let owner_tag = format!(
                    "{}#{}",
                    owner.name,
                    wire::digest_encoder::hex(&owner_digest)
                );
                compound(
                    CoordinateTag::NestedMachine,
                    [
                        atom(CoordinateTag::Owner, &owner_tag),
                        atom(CoordinateTag::Name, machine.name.as_str()),
                    ],
                )
            } else if module.is_valid() {
                format!(
                    "{}::{}",
                    self.symbols.display_path(module, "::"),
                    machine.name
                )
            } else {
                machine.name.as_str().to_owned()
            };
        Some(self.named_callable_identity_parts(
            &lexical_path,
            machine.symbol,
            self.machine_type_parameters(machine),
            &[(machine.symbol, machine.lifetime_parameters.len())],
            self.state_parameters(entry),
            entry.return_type,
        ))
    }

    pub fn trait_declaration_path(&self, trait_definition: &TraitDefinition) -> String {
        if self
            .symbols
            .symbol_module(trait_definition.symbol)
            .is_valid()
        {
            self.symbols.display_path(trait_definition.symbol, "::")
        } else {
            trait_definition.name.as_str().to_owned()
        }
    }

    /// Normalizes a trait requirement's parameter types with the same binder
    /// positions as its callable key, applying trait arguments from `scope`.
    pub(crate) fn requirement_operand_type_identities(
        &self,
        scope: &crate::source_state::trait_definition::AppliedTraitScope<'_>,
        signature: &crate::source_state::signature::StateSignature,
    ) -> Vec<NormalizedTypeIdentity> {
        let owner = scope.declaration;
        let trait_params = self.trait_type_parameters(owner);
        let sig_params = self.state_signature_type_parameters(signature);
        let combined;
        let type_parameters = if trait_params.is_empty() {
            sig_params
        } else if sig_params.is_empty() {
            trait_params
        } else {
            combined = trait_params
                .iter()
                .chain(sig_params.iter())
                .cloned()
                .collect::<Vec<_>>();
            (&combined).into()
        };
        let binders = callable_type_binders(owner.symbol, type_parameters);
        self.state_signature_parameters(signature)
            .iter()
            .map(|formal| {
                self.scoped_type_identity(
                    TypeIdentityRequest {
                        binders: &binders,
                        substitutions: &scope.substitutions,
                        ..TypeIdentityRequest::ordinary(formal.type_reference)
                    },
                    &scope.substitution_scope_starts,
                )
            })
            .collect()
    }

    pub(super) fn trait_requirement_callable_identity_parts(
        &self,
        trait_definition: &TraitDefinition,
        requirement: &crate::source_state::signature::StateSignature,
    ) -> callable_identity::CallableIdentityParts {
        let trait_params = self.trait_type_parameters(trait_definition);
        let req_params = self.state_signature_type_parameters(requirement);
        let combined;
        let type_parameters = if trait_params.is_empty() {
            req_params
        } else if req_params.is_empty() {
            trait_params
        } else {
            combined = trait_params
                .iter()
                .chain(req_params.iter())
                .cloned()
                .collect::<Vec<_>>();
            (&combined).into()
        };
        let mut identity = self.named_callable_identity_parts(
            &format!(
                "{}::{}",
                self.trait_declaration_path(trait_definition),
                requirement.name
            ),
            trait_definition.symbol,
            type_parameters,
            &[
                (
                    trait_definition.symbol,
                    trait_definition.lifetime_parameters.len(),
                ),
                (requirement.symbol, requirement.lifetime_parameters.len()),
            ],
            self.state_signature_parameters(requirement),
            requirement.return_type,
        );
        if let Some(application) = self.closed_requirement_application(requirement.symbol) {
            let template =
                self.trait_machine_signature_by_symbol(trait_definition, application.template);
            let template_identity = template
                .map(|template| {
                    self.trait_requirement_callable_identity_text(trait_definition, template)
                })
                .unwrap_or_default();
            let outer = self
                .type_identity_text(application.portable_trait_application_identity)
                .unwrap_or_default();
            let local = application
                .portable_local_arguments
                .iter()
                .zip(application.local_arguments)
                .map(|(identity, argument)| {
                    self.requirement_argument_identity_text(*argument, *identity)
                        .unwrap_or_default()
                })
                .collect::<Vec<_>>();
            identity.parameters = compound(
                CoordinateTag::ClosedRequirement,
                [
                    atom(CoordinateTag::Template, &template_identity),
                    atom(CoordinateTag::TraitApplication, &outer),
                    compound(CoordinateTag::LocalArguments, local),
                    atom(CoordinateTag::Parameters, &identity.parameters),
                ],
            );
        }
        identity
    }

    #[cfg(test)]
    pub(super) fn operator_callable_identity_parts(
        &self,
        operator: &crate::source_state::operator::OperatorDefinition,
    ) -> Option<callable_identity::CallableIdentityParts> {
        let path = self.operator_path_string(operator.name);
        let operator_params = self.operator_parameters(operator);
        let mut flags = String::with_capacity(operator_params.len() * 26);
        for (index, parameter) in operator_params.iter().enumerate() {
            if index > 0 {
                flags.push(',');
            }
            flags.push_str(match (parameter.is_mutable, parameter.is_const) {
                (true, true) => "mutable=true;const=true",
                (true, false) => "mutable=true;const=false",
                (false, true) => "mutable=false;const=true",
                (false, false) => "mutable=false;const=false",
            });
        }
        Some(callable_identity::CallableIdentityParts {
            path,
            parameters: format!(
                "operands({});flags({flags})",
                crate::source_state::operator::operator_operand_signature(self, operator).ok()?
            ),
            result_dispatch: self.normalized_result_dispatch_set(operator.return_type),
        })
    }

    fn named_callable_identity_parts(
        &self,
        path: &str,
        owner_symbol: SymbolHandle,
        type_parameters: arena::RootRows<'_, data::TypeParameter>,
        lifetime_owners: &[(SymbolHandle, usize)],
        parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
        return_type: TypeReferenceHandle,
    ) -> callable_identity::CallableIdentityParts {
        let parameters = if parameters.is_empty() {
            String::new()
        } else {
            let binders = callable_type_binders(owner_symbol, type_parameters);
            // Bind enclosing lifetime parameters before encoding callback parameters
            // to avoid recursively re-entering this callable key.
            let lifetimes = signature_lifetime_binders(self, lifetime_owners.iter().copied());
            let context = TypeIdentityContext {
                binders: &binders,
                lifetime_binders: &lifetimes,
                application_owner: lifetime_owners
                    .last()
                    .map_or(owner_symbol, |&(owner, _)| owner),
                ..TypeIdentityContext::default()
            };
            parameters
                .iter()
                .map(|parameter| {
                    compound(
                        CoordinateTag::Parameter,
                        [
                            atom(
                                CoordinateTag::Mutable,
                                if parameter.is_mutable { "yes" } else { "no" },
                            ),
                            atom(
                                CoordinateTag::Const,
                                if parameter.is_const { "yes" } else { "no" },
                            ),
                            identity_context::normalize_type_reference(
                                self,
                                parameter.type_reference,
                                &context,
                            ),
                        ],
                    )
                })
                .collect::<Vec<_>>()
                .join(",")
        };
        callable_identity::CallableIdentityParts {
            path: TypeIdentityContext::default().qualify_non_binder_name(
                self,
                owner_symbol,
                path.to_owned(),
            ),
            parameters,
            result_dispatch: self.normalized_result_dispatch_set(return_type),
        }
    }
}

pub(super) fn signature_lifetime_binders(
    program: &TypedTrees,
    owners: impl IntoIterator<Item = (SymbolHandle, usize)>,
) -> Vec<(LifetimeParameterIdentity, usize)> {
    let mut binders = Vec::new();
    for (owner, count) in owners {
        if count == 0 {
            continue;
        }
        let original = program.lifetime_declaration_owner(owner);
        let declared = if original == owner {
            count
        } else {
            declaration_lifetime_parameters(program, original).map_or(count, <[_]>::len)
        };
        binders.reserve(count);
        for ordinal in 0..count {
            let slot = binders.len();
            binders.push((
                LifetimeParameterIdentity {
                    declaration: if ordinal < declared { original } else { owner },
                    ordinal,
                },
                slot,
            ));
        }
    }
    binders
}

pub(super) fn callable_type_binders(
    owner: SymbolHandle,
    parameters: arena::RootRows<'_, data::TypeParameter>,
) -> Vec<(SymbolHandle, String)> {
    let mut binders = Vec::with_capacity(parameters.len() + 1);
    if owner.is_valid() {
        binders.push((owner, "$Self".to_owned()));
    }
    binders.extend(
        parameters
            .iter()
            .enumerate()
            .filter(|(_, parameter)| parameter.symbol.is_valid())
            .map(|(index, parameter)| (parameter.symbol, format!("$T{index}"))),
    );
    binders
}
