// Support resolver that checks and describes a Build's direct Product parameter or field operand without running any Product code.

use super::member_identities::{field_identities, parameter_identities};
use super::policy::declaration_lookup::authored_requests::refusal;
use crate::SideTablePipelineRequest;
use crate::declaration_selection::{BuildOperation, ProductDeclarationRequest};
use crate::driver::compile_build::resolve_and_type_declarations;
use crate::source_inputs::SourceMap;
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::{FieldInfoDescription, ParameterDescription};
use source_admission::source_identity::canonical_source_entry;
use source_provenance::DependencyScope;
use source_text::{SourceId, SourceSpan};
use symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram;
use syntax_trees::SyntaxTrees;
use syntax_trees::item::{DataMember, Item, ItemHandle, StateSignatureHandle};
use syntax_trees_to_symbol_resolved_trees::MemberTypes;

#[derive(Debug)]
pub enum CheckedProductMember {
    Parameter(ParameterDescription), // Closed formal parameter on a non-generic boundary trait requirement.
    Field(FieldInfoDescription),     // Closed field on a non-generic checked-shape data record.
}

impl SideTablePipelineRequest {
    /// The companion supplies the Build declaration's original name span.
    /// All three source coordinates have been rejoined to this mount.
    pub fn checked_product_member(
        self,
        request: &ProductDeclarationRequest,
        selecting_machine: SourceSpan,
    ) -> Result<CheckedProductMember, Vec<Diagnostic>> {
        let invalid = |reason| {
            refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                reason,
            )
        };
        request.validate_shape().map_err(invalid)?;
        let files = self.resolution.sources.clone().ok_or_else(|| {
            invalid("Product declaration lookup lost its selected sources".to_owned())
        })?;
        let [operand] = request.operands.as_ref() else {
            return Err(invalid(
                "Product description requires one operand".to_owned(),
            ));
        };
        let occurrence = request.source_span;
        let author = files
            .file_at(occurrence)
            .filter(|file| {
                files.source_is_selected(file.source_id)
                    && file.dependency_scope == DependencyScope::Build
                    && !file.text_at(occurrence.span).is_empty()
            })
            .ok_or_else(|| invalid("Product description lost its Build author".to_owned()))?;
        // Require the selecting machine and operand span to live inside the
        // same Build file and call occurrence so a cross-file or forged span
        // cannot piggyback on an unrelated Build request.
        if selecting_machine.source_id != author.source_id
            || operand.source_span.source_id != author.source_id
            || operand.source_span.span.start < occurrence.span.start
            || operand.source_span.span.end > occurrence.span.end
            || author.text_at(operand.source_span.span).is_empty()
            || operand.application.is_some()
        {
            return Err(invalid(
                "Product description needs a direct authored operand".to_owned(),
            ));
        }
        let Some(path) = semantic_vocabulary::SourceLocator::parse(&operand.path) else {
            return Err(invalid("invalid Product member path".to_owned()));
        };
        let Some(alias) = path.alias else {
            return Err(invalid(
                "Product description requires a file-qualified name".to_owned(),
            ));
        };
        let mut targets = self
            .resolution
            .top_level_bindings
            .iter()
            .filter_map(|binding| {
                let (name, target) = binding.file_alias_target()?;
                (binding.reference_source() == author.source_id
                    && name == alias
                    && files.source_is_selected(target)
                    && files.get(target)?.dependency_scope == DependencyScope::Product)
                    .then_some(target)
            });
        let target_source = targets
            .next()
            .ok_or_else(|| invalid("Product description has no selected module".to_owned()))?;
        if targets.next().is_some() {
            return Err(invalid(
                "Product declaration lost its unique imported file".to_owned(),
            ));
        }
        let frontier = MemberFrontier {
            files: &files,
            occurrence,
            target_source,
        };
        let member = frontier
            .select(&self.resolution.syntax, request.operation, path)
            .map_err(invalid)?;
        let typed = resolve_and_type_declarations(self.resolution, &member.types)?;
        let program = typed.declarations();
        let mut authors = program
            .ast
            .root_item_handles()
            .iter()
            .copied()
            .filter(|&handle| {
                matches!(program.ast.root_item(handle), Item::Machine(machine)
                if machine.name.source_span() == selecting_machine)
            });
        let Some(author) = authors.next() else {
            return Err(invalid(
                "Product declaration has no selecting machine".to_owned(),
            ));
        };
        if authors.next().is_some()
            || program
                .resolved
                .item_symbol(&program.dense_index, author)
                .is_none()
        {
            return Err(invalid(
                "Product declaration lost its selecting machine identity".to_owned(),
            ));
        }
        frontier.describe(program, member).map_err(invalid)
    }
}

struct SelectedMember {
    types: MemberTypes, // Owner item and all type references that must be typed in Stage 03.
    requirement: Option<StateSignatureHandle>, // `Some` for boundary trait parameters, `None` for data fields.
    position: usize, // Zero-based declaration ordinal among formals or record fields.
}

struct MemberFrontier<'program> {
    files: &'program SourceMap,
    occurrence: SourceSpan, // Rejoined Build call span used for package and stratum visibility checks.
    target_source: SourceId, // Unique imported Product file resolved from the operand's `|alias|`.
}

impl MemberFrontier<'_> {
    fn select(
        &self,
        syntax: &SyntaxTrees,
        operation: BuildOperation,
        operand: semantic_vocabulary::SourceLocator<'_>,
    ) -> Result<SelectedMember, String> {
        let target = self
            .files
            .get(self.target_source)
            .ok_or("Product module is absent")?;
        let supplier = self
            .files
            .product_owner_at(self.occurrence)
            .ok_or("Product description has no named package")?;
        let path = operand.declaration;
        let (parent, member) = operand.member().ok_or("Product member has no owner")?;
        let (owner_name, requirement) = match operation {
            BuildOperation::ParameterDescription => {
                let (owner, machine) = parent
                    .direct_member()
                    .ok_or("Product parameter requires one requirement owner")?;
                (owner, Some(machine))
            }
            BuildOperation::FieldDescription if parent.member().is_none() => {
                (parent.declaration, None)
            }
            _ => return Err("Product member has an invalid owner".into()),
        };
        let mut owners = syntax
            .root_item_handles()
            .iter()
            .copied()
            .filter_map(|handle| {
                let (name, public) = match (operation, syntax.root_item(handle)) {
                    (BuildOperation::ParameterDescription, Item::Trait(owner))
                        if owner.is_boundary =>
                    {
                        (&owner.name, owner.is_public)
                    }
                    (BuildOperation::FieldDescription, Item::Data(owner)) => {
                        (&owner.name, owner.is_public)
                    }
                    _ => return None,
                };
                let span = name.source_span();
                (span.source_id == self.target_source && name.as_str(syntax) == owner_name)
                    .then_some((handle, span, public))
            });
        let missing = || match operation {
            BuildOperation::ParameterDescription => {
                format!(
                    "product parameter `{path}` names no formal in this build occurrence's package"
                )
            }
            _ => {
                format!("product field `{path}` names no field in this build occurrence's package")
            }
        };
        let (owner, declaration, public) = owners.next().ok_or_else(missing)?;
        if owners.next().is_some() {
            return Err("Product description requires one resolved declaration owner".into());
        }
        if !self
            .files
            .product_description_visible(supplier, target, public)
            || !self
                .files
                .reference_can_see_stratum(self.occurrence, declaration)
        {
            return Err("Product declaration is not visible from this Build occurrence".into());
        }
        match requirement {
            Some(machine) => Self::parameter(syntax, owner, machine, member),
            None => Self::field(syntax, owner, member),
        }
    }

    fn parameter(
        syntax: &SyntaxTrees,
        owner: ItemHandle,
        machine: &str,
        formal: &str,
    ) -> Result<SelectedMember, String> {
        let Item::Trait(declaration) = syntax.root_item(owner) else {
            return Err("Product parameter needs a boundary trait".into());
        };
        let mut requirements = syntax
            .items
            .state_signatures(declaration.machines)
            .iter()
            .copied()
            .filter(|&handle| syntax.items.state_signature(handle).name.as_str(syntax) == machine);
        let requirement = requirements
            .next()
            .ok_or("Product parameter names no boundary requirement")?;
        let signature = syntax.items.state_signature(requirement);
        if requirements.next().is_some()
            || !declaration.type_parameters.is_empty()
            || !declaration.lifetime_parameters.is_empty()
            || !signature.type_parameters.is_empty()
            || !signature.lifetime_parameters.is_empty()
        {
            return Err("Product parameter requires one closed requirement application".into());
        }
        let mut parameters = syntax
            .items
            .state_parameters(signature.parameters)
            .iter()
            .map(|&handle| syntax.items.state_parameter(handle))
            .enumerate()
            .filter(|(_, parameter)| parameter.name.as_str(syntax) == formal);
        let (position, parameter) = parameters
            .next()
            .ok_or("Product parameter names no formal in this build occurrence's package")?;
        if parameters.next().is_some() || parameter.relevance.is_erased() {
            return Err("Product parameter requires one live formal".into());
        }
        // Callable identity includes every declared parameter, even when
        // the selected formal is not the first one.
        let mut references = syntax
            .items
            .state_parameters(signature.parameters)
            .iter()
            .map(|&handle| {
                let parameter = syntax.items.state_parameter(handle);
                (parameter.type_reference, parameter.name.source_span())
            })
            .collect::<Vec<_>>();
        if signature.return_type.is_valid() {
            references.push((signature.return_type, signature.name.source_span()));
        }
        Ok(SelectedMember {
            types: MemberTypes { owner, references },
            requirement: Some(requirement),
            position,
        })
    }

    fn field(
        syntax: &SyntaxTrees,
        owner: ItemHandle,
        name: &str,
    ) -> Result<SelectedMember, String> {
        let Item::Data(declaration) = syntax.root_item(owner) else {
            return Err("Product field needs a data declaration".into());
        };
        if !declaration.type_parameters.is_empty()
            || !declaration.lifetime_parameters.is_empty()
            || declaration.generic_instance.is_some()
            || declaration.supply_mode != language_core::DataSupplyMode::CheckedShape
        {
            return Err("Product field requires a closed checked data owner".into());
        }
        let mut fields = syntax
            .items
            .data_members(declaration.members)
            .iter()
            .filter_map(|member| match member {
                DataMember::Field(field) => Some(field),
                DataMember::Variant(_) | DataMember::Retired(_) => None,
            })
            .enumerate()
            .filter(|(_, field)| field.name.as_str(syntax) == name);
        let (position, field) = fields
            .next()
            .ok_or("Product query names no field in this build occurrence's package")?;
        if fields.next().is_some() {
            return Err("Product description requires one field".into());
        }
        Ok(SelectedMember {
            types: MemberTypes {
                owner,
                references: vec![(field.type_reference, field.name.source_span())],
            },
            requirement: None,
            position,
        })
    }

    fn describe(
        &self,
        program: &TypedSyntaxProgram,
        member: SelectedMember,
    ) -> Result<CheckedProductMember, String> {
        let syntax = &program.ast;
        let owner = member.types.owner;
        if program
            .resolved
            .item_symbol(&program.dense_index, owner)
            .is_none()
            || member
                .types
                .references
                .iter()
                .any(|&(reference, _)| program.type_reference_type(reference).is_none())
        {
            return Err("Product description lost its checked declaration types".into());
        }
        let position = member.position;
        let source_revision = canonical_source_entry(
            self.files
                .get(self.target_source)
                .ok_or("Product module is absent")?,
        )?;
        match (syntax.root_item(owner), member.requirement) {
            (Item::Trait(declaration), Some(requirement)) => {
                let signature = syntax.items.state_signature(requirement);
                let handle = syntax
                    .items
                    .state_parameters(signature.parameters)
                    .get(position)
                    .ok_or("Product description lost its formal")?;
                let parameter = syntax.items.state_parameter(*handle);
                let identities =
                    parameter_identities(program, self.files, declaration, signature, parameter)?;
                if identities.requirement_identity.is_empty()
                    || identities.requirement_application.is_empty()
                    || identities.parameter_identity.is_empty()
                    || identities.qualified_type.is_empty()
                {
                    return Err("Product parameter lost its checked signature identity".into());
                }
                Ok(CheckedProductMember::Parameter(ParameterDescription {
                    requirement_identity: identities.requirement_identity,
                    requirement_application: identities.requirement_application,
                    parameter_identity: identities.parameter_identity,
                    qualified_type: identities.qualified_type,
                    declaration_position: position as u64,
                    source_revision,
                }))
            }
            (Item::Data(declaration), None) => {
                let field = syntax
                    .items
                    .data_members(declaration.members)
                    .iter()
                    .filter_map(|member| match member {
                        DataMember::Field(field) => Some(field),
                        DataMember::Variant(_) | DataMember::Retired(_) => None,
                    })
                    .nth(position)
                    .ok_or("Product description lost its record field")?;
                let identities = field_identities(program, self.files, declaration, field)?;
                if identities.owner_identity.is_empty()
                    || identities.owner_application.is_empty()
                    || identities.member_identity.is_empty()
                    || identities.qualified_type.is_empty()
                {
                    return Err("Product field lost its checked member identity".into());
                }
                Ok(CheckedProductMember::Field(FieldInfoDescription {
                    member_identity: identities.member_identity,
                    case_identity: Vec::new(),
                    owner_identity: identities.owner_identity,
                    owner_application: identities.owner_application,
                    name: field.name.as_str(syntax).as_bytes().to_vec(),
                    qualified_type: identities.qualified_type,
                    declaration_position: position as u64,
                    has_stable_number: field.identity.is_some(),
                    is_erased: field.relevance.is_erased(),
                    stable_number: field.identity.unwrap_or_default(),
                    source_revision,
                }))
            }
            _ => Err("Product description changed its checked owner".into()),
        }
    }
}
