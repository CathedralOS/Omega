// Support resolver that checks and describes a Build's direct or applied Product parameter, field, or case operand without running any Product code.

use super::super::member_identities::{
    case_identities, encode_nominal_type, field_identities, parameter_identities,
};
use super::super::policy::declaration_lookup::authored_requests::refusal;
use crate::SideTablePipelineRequest;
use crate::declaration_selection::product_operands::{
    ProductStaticEnvironment, ProductStaticOperand, ProductStaticOperandGraph,
};
use crate::declaration_selection::{BuildOperation, ProductDeclarationRequest};
use crate::driver::compile_build::{
    resolve_and_type_declarations, resolve_and_type_declarations_with_base,
};
use crate::source_inputs::SourceMap;
use crate::source_symbols::SourceScopedTopLevelBinding;
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::{
    CaseInfoDescription, FieldInfoDescription, PackageKeyIdentity, ParameterDescription,
};
use source_admission::source_identity::canonical_source_entry;
use source_provenance::DependencyScope;
use source_text::{SourceId, SourceSpan};
use symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram;
use syntax_trees::SyntaxTrees;
use syntax_trees::item::{DataMember, Item, ItemHandle, StateSignatureHandle};
use syntax_trees::types::TypeReferenceNode;
use syntax_trees_to_symbol_resolved_trees::MemberTypes;

#[derive(Debug)]
pub enum CheckedProductMember {
    Parameter(ParameterDescription), // Closed formal parameter on a non-generic boundary trait requirement.
    Field(FieldInfoDescription),     // Closed field on a record or variant payload.
    Case(CaseInfoDescription),       // Closed sum variant case.
}

#[derive(Clone, Copy, Default)]
struct StaticTypeEnv<'a> {
    selecting_machine_def: Option<&'a syntax_trees::item::Machine>,
    static_environment: Option<&'a ProductStaticEnvironment>,
}

#[derive(Clone, Copy)]
struct ProductMemberTarget<'a> {
    owner: ItemHandle,
    target_source: SourceId,
    supplier: PackageKeyIdentity,
    full_path: &'a str,
    app_info: Option<(
        &'a ProductStaticOperandGraph,
        &'a crate::declaration_selection::product_operands::ProductStaticApplication,
    )>,
    static_environment: Option<&'a ProductStaticEnvironment>,
}

/// Pre-indexed Product query mount retained across repeated member queries
/// within a single Build activation so syntax materialization and Stage 02
/// declaration indexing run once per distinct query frontier.
pub struct RetainedProductMemberMount {
    base: syntax_trees_to_symbol_resolved_trees::MemberQueryBase,
    sources: std::sync::Arc<SourceMap>,
    top_level_bindings: std::sync::Arc<[SourceScopedTopLevelBinding]>,
}

impl RetainedProductMemberMount {
    pub fn sources(&self) -> &SourceMap {
        &self.sources
    }

    pub fn checked_product_member(
        &mut self,
        request: &ProductDeclarationRequest,
        selecting_machine: SourceSpan,
        static_environment: Option<&ProductStaticEnvironment>,
        dependency_aliases: &[(Box<str>, PackageKeyIdentity)],
    ) -> Result<CheckedProductMember, Vec<Diagnostic>> {
        let invalid = |reason| {
            refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                reason,
            )
        };
        request.validate_shape().map_err(invalid)?;
        let files = std::sync::Arc::clone(&self.sources);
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
        if selecting_machine.source_id != author.source_id
            || operand.source_span.source_id != author.source_id
            || operand.source_span.span.start < occurrence.span.start
            || operand.source_span.span.end > occurrence.span.end
            || author.text_at(operand.source_span.span).is_empty()
        {
            return Err(invalid(
                "Product description needs a direct authored operand".to_owned(),
            ));
        }
        let Some(path) = semantic_vocabulary::SourceLocator::parse(&operand.path) else {
            return Err(invalid("invalid Product member path".to_owned()));
        };

        let bindings = &self.top_level_bindings;
        let (target_scope, declaration_path) = if let Some(alias) = path.alias {
            let target_source =
                resolve_file_alias(bindings, &files, author.source_id, alias).map_err(invalid)?;
            (
                TargetScope::File(target_source),
                path.declaration.to_owned(),
            )
        } else {
            let Some((dep_alias, rest)) = path.declaration.split_once("::") else {
                return Err(invalid(
                    "Product description requires a file-qualified name".to_owned(),
                ));
            };
            let Some((_, package)) = dependency_aliases
                .iter()
                .find(|(alias, _)| alias.as_ref() == dep_alias)
            else {
                return Err(invalid(
                    "Product description requires a file-qualified name".to_owned(),
                ));
            };
            (TargetScope::Package(*package), rest.to_owned())
        };

        let frontier = MemberFrontier {
            files: &files,
            bindings,
            occurrence,
            author_source: author.source_id,
            selecting_machine,
            target_scope,
            dependency_aliases,
        };
        let member = frontier
            .select(
                self.base.syntax(),
                request.operation,
                &operand.path,
                &declaration_path,
                operand.application.as_deref(),
                static_environment,
            )
            .map_err(invalid)?;
        let typed = resolve_and_type_declarations_with_base(&mut self.base, &member.types)?;
        let result = {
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
            let author_check = match (authors.next(), authors.next()) {
                (None, _) => Err(invalid(
                    "Product declaration has no selecting machine".to_owned(),
                )),
                (Some(_), Some(_)) => Err(invalid(
                    "Product declaration lost its selecting machine identity".to_owned(),
                )),
                (Some(author_item), None) => {
                    if program
                        .resolved
                        .item_symbol(&program.dense_index, author_item)
                        .is_none()
                    {
                        Err(invalid(
                            "Product declaration lost its selecting machine identity".to_owned(),
                        ))
                    } else {
                        Ok(())
                    }
                }
            };
            author_check
                .and_then(|()| describe_selected_member(&files, program, member).map_err(invalid))
        };
        let program = typed.into_declarations();
        self.base.restore(program.ast, program.dense_index);
        result
    }
}

impl SideTablePipelineRequest {
    /// Index declarations once so repeated member queries over the same mount
    /// reuse the assembled syntax forest and Stage 02 declaration table.
    pub fn into_retained_member_mount(self) -> Result<RetainedProductMemberMount, Vec<Diagnostic>> {
        let sources = self.resolution.sources.clone().ok_or_else(|| {
            vec![Diagnostic::error(
                "Product query assembled without a source map",
            )]
        })?;
        let top_level_bindings =
            std::sync::Arc::from(self.resolution.top_level_bindings.as_slice());
        let base =
            syntax_trees_to_symbol_resolved_trees::prepare_member_query_base(self.resolution);
        Ok(RetainedProductMemberMount {
            base,
            sources,
            top_level_bindings,
        })
    }

    /// The companion supplies the Build declaration's original name span.
    /// All three source coordinates have been rejoined to this mount.
    pub fn checked_product_member(
        self,
        request: &ProductDeclarationRequest,
        selecting_machine: SourceSpan,
        static_environment: Option<&ProductStaticEnvironment>,
        dependency_aliases: &[(Box<str>, PackageKeyIdentity)],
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
        {
            return Err(invalid(
                "Product description needs a direct authored operand".to_owned(),
            ));
        }
        let Some(path) = semantic_vocabulary::SourceLocator::parse(&operand.path) else {
            return Err(invalid("invalid Product member path".to_owned()));
        };

        let bindings = &self.resolution.top_level_bindings;
        let (target_scope, declaration_path) = if let Some(alias) = path.alias {
            let target_source =
                resolve_file_alias(bindings, &files, author.source_id, alias).map_err(invalid)?;
            (
                TargetScope::File(target_source),
                path.declaration.to_owned(),
            )
        } else {
            // Bare package-alias selector such as `api::Status::Ready`.
            let Some((dep_alias, rest)) = path.declaration.split_once("::") else {
                return Err(invalid(
                    "Product description requires a file-qualified name".to_owned(),
                ));
            };
            let Some((_, package)) = dependency_aliases
                .iter()
                .find(|(alias, _)| alias.as_ref() == dep_alias)
            else {
                return Err(invalid(
                    "Product description requires a file-qualified name".to_owned(),
                ));
            };
            (TargetScope::Package(*package), rest.to_owned())
        };

        let frontier = MemberFrontier {
            files: &files,
            bindings,
            occurrence,
            author_source: author.source_id,
            selecting_machine,
            target_scope,
            dependency_aliases,
        };
        let member = frontier
            .select(
                &self.resolution.syntax,
                request.operation,
                &operand.path,
                &declaration_path,
                operand.application.as_deref(),
                static_environment,
            )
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
        let Some(author_item) = authors.next() else {
            return Err(invalid(
                "Product declaration has no selecting machine".to_owned(),
            ));
        };
        if authors.next().is_some()
            || program
                .resolved
                .item_symbol(&program.dense_index, author_item)
                .is_none()
        {
            return Err(invalid(
                "Product declaration lost its selecting machine identity".to_owned(),
            ));
        }
        describe_selected_member(&files, program, member).map_err(invalid)
    }
}

#[derive(Clone, Copy)]
enum TargetScope {
    File(SourceId),
    Package(PackageKeyIdentity),
}

impl TargetScope {
    fn contains(&self, files: &SourceMap, source_id: SourceId) -> bool {
        match *self {
            Self::File(expected) => source_id == expected,
            Self::Package(expected) => {
                files.source_is_selected(source_id)
                    && files.get(source_id).is_some_and(|file| {
                        file.dependency_scope == DependencyScope::Product
                            && file.package_identity == Some(expected)
                    })
            }
        }
    }
}

fn resolve_file_alias(
    bindings: &[SourceScopedTopLevelBinding],
    files: &SourceMap,
    author_source: SourceId,
    alias: &str,
) -> Result<SourceId, String> {
    let mut targets = bindings.iter().filter_map(|binding| {
        let (name, target) = binding.file_alias_target()?;
        (binding.reference_source() == author_source
            && name == alias
            && files.source_is_selected(target)
            && files.get(target)?.dependency_scope == DependencyScope::Product)
            .then_some(target)
    });
    let target_source = targets
        .next()
        .ok_or_else(|| "Product description has no selected module".to_owned())?;
    if targets.next().is_some() {
        return Err("Product declaration lost its unique imported file".to_owned());
    }
    Ok(target_source)
}

enum SelectedKind {
    Parameter {
        requirement: StateSignatureHandle,
        position: usize,
    },
    RecordField {
        position: usize,
        applied_lifetimes: Vec<Box<str>>,
        applied_types: Vec<Box<str>>,
        substituted_type: Option<Box<str>>,
    },
    VariantCase {
        variant_index: usize,
        applied_lifetimes: Vec<Box<str>>,
        applied_types: Vec<Box<str>>,
    },
    VariantField {
        variant_index: usize,
        field_index: usize,
        applied_lifetimes: Vec<Box<str>>,
        applied_types: Vec<Box<str>>,
        substituted_type: Option<Box<str>>,
    },
}

struct SelectedMember {
    types: MemberTypes, // Owner item and all type references that must be typed in Stage 03.
    target_source: SourceId,
    kind: SelectedKind,
}

struct MemberFrontier<'program> {
    files: &'program SourceMap,
    bindings: &'program [SourceScopedTopLevelBinding],
    occurrence: SourceSpan, // Rejoined Build call span used for package and stratum visibility checks.
    author_source: SourceId,
    selecting_machine: SourceSpan,
    target_scope: TargetScope,
    dependency_aliases: &'program [(Box<str>, PackageKeyIdentity)],
}

impl MemberFrontier<'_> {
    fn select(
        &self,
        syntax: &SyntaxTrees,
        operation: BuildOperation,
        full_path: &str,
        declaration_path: &str,
        application: Option<&ProductStaticOperandGraph>,
        static_environment: Option<&ProductStaticEnvironment>,
    ) -> Result<SelectedMember, String> {
        let supplier = self
            .files
            .product_owner_at(self.occurrence)
            .ok_or("Product description has no named package")?;

        // Extract owner name, chained member names, and any explicit static application.
        let (owner_name, member_chain, app_info) = if let Some(graph) = application {
            let root = graph.operands.get(graph.root);
            let mut chain = Vec::new();
            let mut app_ref = None;
            if root.application.is_valid() {
                let app = graph.applications.get(root.application);
                app_ref = Some((graph, app));
                let mut next = app.member;
                while next.is_valid() {
                    let node = graph.operands.get(next);
                    for name in graph.names.span_or_empty(node.path) {
                        chain.push(name.text.clone());
                    }
                    if node.application.is_valid() {
                        next = graph.applications.get(node.application).member;
                    } else {
                        break;
                    }
                }
            }
            (declaration_path.to_owned(), chain, app_ref)
        } else {
            let segments: Vec<&str> = declaration_path.split("::").collect();
            if segments.len() < 2 {
                return Err(match operation {
                    BuildOperation::CaseDescription => format!(
                        "product case `{full_path}` names no case in this build occurrence's package"
                    ),
                    BuildOperation::ParameterDescription => format!(
                        "product parameter `{full_path}` names no formal in this build occurrence's package"
                    ),
                    _ => format!(
                        "product field `{full_path}` names no field in this build occurrence's package"
                    ),
                });
            }
            (
                segments[0].to_owned(),
                segments[1..]
                    .iter()
                    .map(|segment| Box::from(*segment))
                    .collect(),
                None,
            )
        };

        let (requirement_name, leaf_member) = match operation {
            BuildOperation::ParameterDescription => {
                if member_chain.len() != 2 {
                    return Err(format!(
                        "product parameter `{full_path}` names no formal in this build occurrence's package"
                    ));
                }
                (Some(member_chain[0].as_ref()), member_chain[1].as_ref())
            }
            BuildOperation::FieldDescription => {
                if member_chain.is_empty() || member_chain.len() > 2 {
                    return Err(format!(
                        "product field `{full_path}` names no field in this build occurrence's package"
                    ));
                }
                (None, member_chain.last().map(Box::as_ref).unwrap_or(""))
            }
            BuildOperation::CaseDescription => {
                if member_chain.len() != 1 {
                    return Err(format!(
                        "product case `{full_path}` names no case in this build occurrence's package"
                    ));
                }
                (None, member_chain[0].as_ref())
            }
            _ => return Err("Product member has an invalid operation".into()),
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
                    (
                        BuildOperation::FieldDescription | BuildOperation::CaseDescription,
                        Item::Data(owner),
                    ) => (&owner.name, owner.is_public),
                    _ => return None,
                };
                let span = name.source_span();
                (self.target_scope.contains(self.files, span.source_id)
                    && name.as_str(syntax) == owner_name)
                    .then_some((handle, span, public))
            });
        let missing = || match operation {
            BuildOperation::ParameterDescription => {
                format!(
                    "product parameter `{full_path}` names no formal in this build occurrence's package"
                )
            }
            BuildOperation::CaseDescription => {
                format!(
                    "product case `{full_path}` names no case in this build occurrence's package"
                )
            }
            _ => {
                format!(
                    "product field `{full_path}` names no field in this build occurrence's package"
                )
            }
        };
        let (owner, declaration, public) = owners.next().ok_or_else(missing)?;
        if owners.next().is_some() {
            return Err("Product description requires one resolved declaration owner".into());
        }
        let target_source = declaration.source_id;
        let target = self
            .files
            .get(target_source)
            .ok_or("Product module is absent")?;
        if !self
            .files
            .product_description_visible(supplier, target, public)
            || !self
                .files
                .reference_can_see_stratum(self.occurrence, declaration)
        {
            return Err(match operation {
                BuildOperation::CaseDescription => format!(
                    "product case `{full_path}` is not a case visible from this build occurrence's package"
                ),
                _ => "Product declaration is not visible from this Build occurrence".to_owned(),
            });
        }
        let target = ProductMemberTarget {
            owner,
            target_source,
            supplier,
            full_path,
            app_info,
            static_environment,
        };
        match (operation, requirement_name) {
            (BuildOperation::ParameterDescription, Some(requirement)) => {
                Self::parameter(syntax, owner, target_source, requirement, leaf_member)
            }
            (BuildOperation::CaseDescription, None) => self.case(syntax, target, leaf_member),
            (BuildOperation::FieldDescription, None) => self.field(syntax, target, &member_chain),
            _ => Err("Product description lost its member kind".into()),
        }
    }

    fn resolve_application(
        &self,
        syntax: &SyntaxTrees,
        declaration: &syntax_trees::item::DataDefinition,
        supplier: PackageKeyIdentity,
        app_info: Option<(
            &ProductStaticOperandGraph,
            &crate::declaration_selection::product_operands::ProductStaticApplication,
        )>,
        static_environment: Option<&ProductStaticEnvironment>,
    ) -> Result<(Vec<Box<str>>, Vec<Box<str>>), String> {
        let expected_types = declaration.type_parameters.len();
        let expected_lifetimes = declaration.lifetime_parameters.len();
        let Some((graph, app)) = app_info else {
            if expected_types != 0 || expected_lifetimes != 0 {
                return Err(format!(
                    "`{}` needs {} type argument(s) and {} lifetime argument(s)",
                    declaration.name.as_str(syntax),
                    expected_types,
                    expected_lifetimes
                ));
            }
            return Ok((Vec::new(), Vec::new()));
        };
        let supplied_lifetimes = graph.names.span_or_empty(app.lifetimes);
        let supplied_type_handles = graph.static_arguments.span_or_empty(app.arguments);
        if supplied_type_handles.len() != expected_types {
            return Err(format!(
                "`{}` needs {expected_types} type argument(s), found {}",
                declaration.name.as_str(syntax),
                supplied_type_handles.len()
            ));
        }
        if supplied_lifetimes.len() != expected_lifetimes {
            return Err(format!(
                "`{}` needs {expected_lifetimes} lifetime argument(s), found {}",
                declaration.name.as_str(syntax),
                supplied_lifetimes.len()
            ));
        }

        // Find selecting machine's lifetime and type parameters so generic Build helpers
        // (`ready_case::<u64>()`, `selected<'source, 'other>`) anchor cleanly.
        let selecting_machine_def =
            syntax
                .root_item_handles()
                .iter()
                .copied()
                .find_map(|item_handle| match syntax.root_item(item_handle) {
                    Item::Machine(machine)
                        if machine.name.source_span() == self.selecting_machine =>
                    {
                        Some(machine)
                    }
                    _ => None,
                });

        let mut encoded_lifetimes = Vec::with_capacity(supplied_lifetimes.len());
        for lt in supplied_lifetimes {
            let lt_name = lt.text.trim_start_matches('\'');
            let ordinal = selecting_machine_def
                .and_then(|machine| {
                    machine
                        .lifetime_parameters
                        .iter()
                        .position(|param| param.as_str(syntax).trim_start_matches('\'') == lt_name)
                })
                .ok_or_else(|| {
                    format!(
                        "lifetime argument `'{lt_name}` is not declared on the selecting helper"
                    )
                })?;
            let author_entry = self
                .files
                .get(self.selecting_machine.source_id)
                .and_then(|file| canonical_source_entry(file).ok())
                .map(|bytes| String::from_utf8_lossy(&bytes).into_owned())
                .unwrap_or_default();
            encoded_lifetimes.push(
                format!(
                    "helper_region({author_entry}:{}:{ordinal})",
                    self.selecting_machine.span.start
                )
                .into_boxed_str(),
            );
        }

        let static_type_env = StaticTypeEnv {
            selecting_machine_def,
            static_environment,
        };
        let mut encoded_types = Vec::with_capacity(supplied_type_handles.len());
        for &arg_handle in supplied_type_handles {
            let argument = graph.operands.get(arg_handle);
            let encoded = self.encode_static_type_operand(
                syntax,
                supplier,
                graph,
                argument,
                static_type_env,
                0,
            )?;
            encoded_types.push(encoded.into_boxed_str());
        }
        Ok((encoded_lifetimes, encoded_types))
    }

    fn encode_static_type_operand(
        &self,
        syntax: &SyntaxTrees,
        supplier: PackageKeyIdentity,
        graph: &ProductStaticOperandGraph,
        operand: &ProductStaticOperand,
        env: StaticTypeEnv<'_>,
        depth: usize,
    ) -> Result<String, String> {
        if depth > 16 {
            return Err("Product type argument exceeds substitution depth".into());
        }
        let path_names = graph.names.span_or_empty(operand.path);
        let raw_text: String = if !path_names.is_empty() {
            path_names
                .iter()
                .map(|name| name.text.as_ref())
                .collect::<Vec<_>>()
                .join("::")
        } else if operand.structural_type.is_valid() {
            match graph.types.get(operand.structural_type) {
                crate::declaration_selection::product_operands::ProductOperandType::Named(id) => {
                    graph.names.get(*id).text.as_ref().to_owned()
                }
                crate::declaration_selection::product_operands::ProductOperandType::Unit => {
                    "Unit".to_owned()
                }
                _ => return Err("Product type argument uses an unsupported structural type".into()),
            }
        } else {
            return Err("Product type argument is missing its type path".into());
        };

        // Substitute a type parameter of the enclosing generic Build helper (e.g. `Payload` -> `u64`).
        if path_names.len() == 1
            && let Some(static_env) = env.static_environment
            && let Some(machine) = env.selecting_machine_def
            && let Some(param) = syntax
                .items
                .type_parameters(machine.type_parameters)
                .iter()
                .find(|param| param.name.as_str(syntax) == raw_text)
        {
            let parameter_span = param.name.source_span();
            if let Some((_, binding)) = static_env
                .bindings
                .iter()
                .find(|(_, entry)| entry.parameter == parameter_span)
            {
                let bound = static_env.graph.operands.get(binding.argument);
                return self.encode_static_type_operand(
                    syntax,
                    supplier,
                    &static_env.graph,
                    bound,
                    StaticTypeEnv::default(),
                    depth + 1,
                );
            }
        }

        // Builtin scalar primitive types.
        if matches!(
            raw_text.as_str(),
            "u8" | "u16"
                | "u32"
                | "u64"
                | "u128"
                | "i8"
                | "i16"
                | "i32"
                | "i64"
                | "i128"
                | "f32"
                | "f64"
                | "address"
                | "Unit"
                | "Never"
        ) || raw_text
            .strip_prefix("bool")
            .and_then(numerics::integer_carrier::positive_decimal_width)
            .is_some()
        {
            return Ok(format!("scalar({raw_text})"));
        }

        // File-qualified or package-qualified nominal Product type argument.
        let locator = semantic_vocabulary::SourceLocator::parse(&raw_text)
            .ok_or_else(|| format!("invalid type argument `{raw_text}`"))?;
        let argument_scope = if let Some(alias) = locator.alias {
            let resolved_source =
                resolve_file_alias(self.bindings, self.files, self.author_source, alias)?;
            TargetScope::File(resolved_source)
        } else if let Some((dep_alias, _)) = locator.declaration.split_once("::")
            && let Some((_, pkg)) = self
                .dependency_aliases
                .iter()
                .find(|(alias, _)| alias.as_ref() == dep_alias)
        {
            TargetScope::Package(*pkg)
        } else {
            return Err(format!(
                "type argument `{raw_text}` is not a visible Product type"
            ));
        };
        let declaration_name = if locator.alias.is_some() {
            locator.declaration
        } else {
            locator
                .declaration
                .split_once("::")
                .map(|(_, rest)| rest)
                .unwrap_or(locator.declaration)
        };
        let mut matches = syntax
            .root_item_handles()
            .iter()
            .copied()
            .filter_map(|item_handle| {
                let Item::Data(data) = syntax.root_item(item_handle) else {
                    return None;
                };
                let span = data.name.source_span();
                (argument_scope.contains(self.files, span.source_id)
                    && data.name.as_str(syntax) == declaration_name)
                    .then_some((span, data.is_public))
            });
        let (declaration_span, is_public) = matches.next().ok_or_else(|| {
            format!(
                "type argument `{raw_text}` is not visible from this build occurrence's package"
            )
        })?;
        if matches.next().is_some() {
            return Err(format!("type argument `{raw_text}` is ambiguous"));
        }
        let target_file = self
            .files
            .get(declaration_span.source_id)
            .ok_or("type argument file is absent")?;
        if !self
            .files
            .product_description_visible(supplier, target_file, is_public)
            || !self
                .files
                .reference_can_see_stratum(self.occurrence, declaration_span)
        {
            return Err(format!(
                "type argument `{raw_text}` is not visible from this build occurrence's package"
            ));
        }
        encode_nominal_type(self.files, declaration_span, declaration_name)
    }

    fn parameter(
        syntax: &SyntaxTrees,
        owner: ItemHandle,
        target_source: SourceId,
        machine: &str,
        formal: &str,
    ) -> Result<SelectedMember, String> {
        let Item::Trait(declaration) = syntax.root_item(owner) else {
            return Err("Product parameter needs a boundary trait owner".into());
        };
        if !declaration.is_boundary
            || !declaration.type_parameters.is_empty()
            || !declaration.lifetime_parameters.is_empty()
        {
            return Err("Product parameter requires a closed boundary trait owner".into());
        }
        let mut requirements = syntax
            .items
            .state_signatures(declaration.machines)
            .iter()
            .copied()
            .filter(|&handle| syntax.items.state_signature(handle).name.as_str(syntax) == machine);
        let requirement = requirements
            .next()
            .ok_or("Product parameter names no requirement in this build occurrence's package")?;
        if requirements.next().is_some() {
            return Err("Product parameter requires one requirement".into());
        }
        let signature = syntax.items.state_signature(requirement);
        if !signature.type_parameters.is_empty() || !signature.lifetime_parameters.is_empty() {
            return Err("Product parameter requires a closed requirement application".into());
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
            target_source,
            kind: SelectedKind::Parameter {
                requirement,
                position,
            },
        })
    }

    fn case(
        &self,
        syntax: &SyntaxTrees,
        target: ProductMemberTarget<'_>,
        case_name: &str,
    ) -> Result<SelectedMember, String> {
        let ProductMemberTarget {
            owner,
            target_source,
            supplier,
            full_path,
            app_info,
            static_environment,
        } = target;
        let Item::Data(declaration) = syntax.root_item(owner) else {
            return Err(format!(
                "product case `{full_path}` names no case in this build occurrence's package"
            ));
        };
        if declaration.generic_instance.is_some()
            || declaration.supply_mode != language_core::DataSupplyMode::CheckedShape
        {
            return Err("Product case requires a checked data owner".into());
        }
        let (applied_lifetimes, applied_types) =
            self.resolve_application(syntax, declaration, supplier, app_info, static_environment)?;
        let mut variants = syntax
            .items
            .data_members(declaration.members)
            .iter()
            .filter_map(|member| match member {
                DataMember::Variant(variant) => Some(variant),
                DataMember::Field(_) | DataMember::Retired(_) => None,
            })
            .enumerate()
            .filter(|(_, variant)| variant.name.as_str(syntax) == case_name);
        let (variant_index, _) = variants.next().ok_or_else(|| {
            format!("product case `{full_path}` names no case in this build occurrence's package")
        })?;
        if variants.next().is_some() {
            return Err("Product description requires one case".into());
        }
        Ok(SelectedMember {
            types: MemberTypes {
                owner,
                references: Vec::new(),
            },
            target_source,
            kind: SelectedKind::VariantCase {
                variant_index,
                applied_lifetimes,
                applied_types,
            },
        })
    }

    fn field(
        &self,
        syntax: &SyntaxTrees,
        target: ProductMemberTarget<'_>,
        member_chain: &[Box<str>],
    ) -> Result<SelectedMember, String> {
        let ProductMemberTarget {
            owner,
            target_source,
            supplier,
            full_path,
            app_info,
            static_environment,
        } = target;
        let Item::Data(declaration) = syntax.root_item(owner) else {
            return Err("Product field needs a data declaration".into());
        };
        if declaration.generic_instance.is_some()
            || declaration.supply_mode != language_core::DataSupplyMode::CheckedShape
        {
            return Err("Product field requires a closed checked data owner".into());
        }
        let (applied_lifetimes, applied_types) =
            self.resolve_application(syntax, declaration, supplier, app_info, static_environment)?;

        let substitute_type_param =
            |field_ref: syntax_trees::types::TypeReferenceHandle| -> Option<Box<str>> {
                if applied_types.is_empty() {
                    return None;
                }
                let TypeReferenceNode::Named(ident) =
                    syntax.type_references.type_reference(field_ref)
                else {
                    return None;
                };
                let name = ident.as_str(syntax);
                let index = syntax
                    .items
                    .type_parameters(declaration.type_parameters)
                    .iter()
                    .position(|param| param.name.as_str(syntax) == name)?;
                applied_types.get(index).cloned()
            };

        if member_chain.len() == 2 {
            // Variant payload field: `Owner::Case::field`
            let case_name = member_chain[0].as_ref();
            let field_name = member_chain[1].as_ref();
            let mut variants = syntax
                .items
                .data_members(declaration.members)
                .iter()
                .filter_map(|member| match member {
                    DataMember::Variant(variant) => Some(variant),
                    DataMember::Field(_) | DataMember::Retired(_) => None,
                })
                .enumerate()
                .filter(|(_, variant)| variant.name.as_str(syntax) == case_name);
            let (variant_index, variant) = variants.next().ok_or_else(|| {
                format!(
                    "product field `{full_path}` names no field in this build occurrence's package"
                )
            })?;
            let mut fields = syntax
                .items
                .data_payload_fields(variant.payload)
                .iter()
                .enumerate()
                .filter(|(_, field)| field.name.as_str(syntax) == field_name);
            let (field_index, field) = fields.next().ok_or_else(|| {
                format!(
                    "product field `{full_path}` names no field in this build occurrence's package"
                )
            })?;
            if fields.next().is_some() {
                return Err("Product description requires one field".into());
            }
            let substituted_type = substitute_type_param(field.type_reference);
            let references = if substituted_type.is_some() {
                Vec::new()
            } else {
                vec![(field.type_reference, field.name.source_span())]
            };
            return Ok(SelectedMember {
                types: MemberTypes { owner, references },
                target_source,
                kind: SelectedKind::VariantField {
                    variant_index,
                    field_index,
                    applied_lifetimes,
                    applied_types,
                    substituted_type,
                },
            });
        }

        let name = member_chain[0].as_ref();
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
        let substituted_type = substitute_type_param(field.type_reference);
        let references = if substituted_type.is_some() {
            Vec::new()
        } else {
            vec![(field.type_reference, field.name.source_span())]
        };
        Ok(SelectedMember {
            types: MemberTypes { owner, references },
            target_source,
            kind: SelectedKind::RecordField {
                position,
                applied_lifetimes,
                applied_types,
                substituted_type,
            },
        })
    }
}

fn describe_selected_member(
    files: &SourceMap,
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
    let source_revision = canonical_source_entry(
        files
            .get(member.target_source)
            .ok_or("Product module is absent")?,
    )?;
    match (syntax.root_item(owner), member.kind) {
        (
            Item::Trait(declaration),
            SelectedKind::Parameter {
                requirement,
                position,
            },
        ) => {
            let signature = syntax.items.state_signature(requirement);
            let handle = syntax
                .items
                .state_parameters(signature.parameters)
                .get(position)
                .ok_or("Product description lost its formal")?;
            let parameter = syntax.items.state_parameter(*handle);
            let identities =
                parameter_identities(program, files, declaration, signature, parameter)?;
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
        (
            Item::Data(declaration),
            SelectedKind::RecordField {
                position,
                applied_lifetimes,
                applied_types,
                substituted_type,
            },
        ) => {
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
            let identities = field_identities(
                program,
                files,
                declaration,
                None,
                field,
                &applied_lifetimes,
                &applied_types,
                substituted_type,
            )?;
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
        (
            Item::Data(declaration),
            SelectedKind::VariantCase {
                variant_index,
                applied_lifetimes,
                applied_types,
            },
        ) => {
            let variant = syntax
                .items
                .data_members(declaration.members)
                .iter()
                .filter_map(|member| match member {
                    DataMember::Variant(variant) => Some(variant),
                    DataMember::Field(_) | DataMember::Retired(_) => None,
                })
                .nth(variant_index)
                .ok_or("Product description lost its sum case")?;
            let identities = case_identities(
                program,
                files,
                declaration,
                variant,
                &applied_lifetimes,
                &applied_types,
            )?;
            Ok(CheckedProductMember::Case(CaseInfoDescription {
                member_identity: identities.member_identity,
                owner_identity: identities.owner_identity,
                owner_application: identities.owner_application,
                name: variant.name.as_str(syntax).as_bytes().to_vec(),
                declaration_position: variant_index as u64,
                has_stable_number: variant.identity.is_some(),
                stable_number: variant.identity.unwrap_or_default(),
            }))
        }
        (
            Item::Data(declaration),
            SelectedKind::VariantField {
                variant_index,
                field_index,
                applied_lifetimes,
                applied_types,
                substituted_type,
            },
        ) => {
            let variant = syntax
                .items
                .data_members(declaration.members)
                .iter()
                .filter_map(|member| match member {
                    DataMember::Variant(variant) => Some(variant),
                    DataMember::Field(_) | DataMember::Retired(_) => None,
                })
                .nth(variant_index)
                .ok_or("Product description lost its sum case")?;
            let field = syntax
                .items
                .data_payload_fields(variant.payload)
                .get(field_index)
                .ok_or("Product description lost its variant field")?;
            let case_ids = case_identities(
                program,
                files,
                declaration,
                variant,
                &applied_lifetimes,
                &applied_types,
            )?;
            let field_ids = field_identities(
                program,
                files,
                declaration,
                Some(variant),
                field,
                &applied_lifetimes,
                &applied_types,
                substituted_type,
            )?;
            Ok(CheckedProductMember::Field(FieldInfoDescription {
                member_identity: field_ids.member_identity,
                case_identity: case_ids.member_identity,
                owner_identity: field_ids.owner_identity,
                owner_application: field_ids.owner_application,
                name: field.name.as_str(syntax).as_bytes().to_vec(),
                qualified_type: field_ids.qualified_type,
                declaration_position: field_index as u64,
                has_stable_number: field.identity.is_some(),
                is_erased: field.relevance.is_erased(),
                stable_number: field.identity.unwrap_or_default(),
                source_revision,
            }))
        }
        _ => Err("Product description changed its checked owner".into()),
    }
}
