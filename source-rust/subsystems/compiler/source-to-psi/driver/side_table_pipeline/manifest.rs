// Discovers literal package product names and `build.omg` path dependencies for standalone
// side-table loads; full build evaluation owns computed dependency graphs.

use std::path::Path;
use std::sync::Arc;
use symbol_resolved_trees::side_table::SymbolId;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionHandle, ExpressionNode};
use syntax_trees::item::Item;
use syntax_trees::statement::StatementNode;

use super::{SideTableImportRoots, SideTablePipelineRequest, resolve_to_side_table};

#[derive(Default)]
struct Manifest {
    product: Option<Arc<str>>, // Declared `BuildProduct::Package { name: ... }`; None if omitted or duplicated.
    dependencies: Vec<(Option<SymbolId>, Arc<Path>)>, // `(local_binding, joined_path)`; `local_binding` links `with_alias` calls.
    aliases: Vec<(SymbolId, Arc<str>)>, // `(target_local, alias_name)` recorded from `with_alias(@mutable local, "...")`.
}

fn literal(syntax: &SyntaxTrees, expression: ExpressionHandle) -> Option<&str> {
    let ExpressionNode::String(bytes) = syntax.expressions.expression(expression) else {
        return None;
    };
    std::str::from_utf8(bytes.as_ref())
        .ok()
        .filter(|text| !text.is_empty())
}

fn field<'source>(
    syntax: &'source SyntaxTrees,
    expression: ExpressionHandle,
    constructor: &str,
    field: &str,
) -> Option<&'source str> {
    let ExpressionNode::StructLiteral(value_handle) = syntax.expressions.expression(expression)
    else {
        return None;
    };
    let value = syntax.expressions.struct_literal(*value_handle);
    if value.constructor_name.as_str(syntax) != constructor {
        return None;
    }
    let mut fields = syntax
        .expressions
        .struct_fields(value.fields)
        .iter()
        .filter(|member| member.name.as_str(syntax) == field);
    let (Some(value), None) = (fields.next(), fields.next()) else {
        return None;
    };
    literal(syntax, value.value)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DependencyOperation {
    Add,
    FromSource,
    WithAlias,
}

fn operation<'syntax>(
    syntax: &'syntax SyntaxTrees,
    expression: ExpressionHandle,
    alias: &str,
) -> Option<(DependencyOperation, &'syntax [ExpressionHandle])> {
    let ExpressionNode::Call(call) = syntax.expressions.expression(expression) else {
        return None;
    };
    let path = semantic_vocabulary::SourceLocator::parse(call.target.as_str(syntax))?;
    // Both `alias::add` and static `Build::dependency` register a dependency; we normalize
    // them to `Add` so the statement walk handles inline `from_source` calls in one arm.
    let operation = if path.alias == Some(alias) && !call.receiver.is_valid() {
        match path.declaration {
            "from_source" => DependencyOperation::FromSource,
            "with_alias" => DependencyOperation::WithAlias,
            "add" => DependencyOperation::Add,
            _ => return None,
        }
    } else if path.alias.is_none() && call.target_is_static {
        let build_dependency = if call.receiver.is_valid() {
            matches!(syntax.expressions.expression(call.receiver), ExpressionNode::Name { members, .. }
                if matches!(syntax.expressions.identifier_path_members(*members), [receiver] if receiver.as_str(syntax) == "Build"))
                && path.declaration == "dependency"
        } else {
            path.direct_member() == Some(("Build", "dependency"))
        };
        if !build_dependency {
            return None;
        }
        DependencyOperation::Add
    } else {
        return None;
    };
    Some((
        operation,
        syntax.expressions.expression_handles(call.arguments),
    ))
}

fn read_manifest(directory: &Path) -> Option<Manifest> {
    let path = directory.join("build.omg");
    let source: source_admission::SlabStr = std::fs::read_to_string(&path).ok()?.into();
    // Product resolution defers BuildPlan bodies. Resolve the manifest as Build
    // source so dependency declarations and borrowed alias targets share symbols.
    let mut sources = crate::source_inputs::SourceMap::default();
    let source_id = sources
        .add_checked_instance(
            path,
            source.clone(),
            directory.to_owned(),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Build,
        )
        .source_id;
    let mut syntax = SyntaxTrees::new(source_id);
    let mut scratch = tokens::TokenScratch::default();
    let tokens = source_lexer::lex_unit_reusing(&source, &mut scratch).ok()?;
    source_parser::parse_with_shared_source(&mut syntax, source_id, source.clone(), &tokens)
        .ok()?;
    let mut resolution = SideTablePipelineRequest::from_syntax_trees(syntax).resolution;
    resolution.sources = Some(Arc::new(sources));
    let program = resolve_to_side_table(resolution);
    let syntax = &program.ast;
    let mut entries = syntax.root_items().filter_map(|item| match item {
        Item::Machine(machine) if machine.name.as_str(syntax) == "build" => Some(machine),
        _ => None,
    });
    let (Some(entry), None) = (entries.next(), entries.next()) else {
        return None;
    };
    let mut imports = syntax.root_items().filter_map(|item| {
        let Item::Use(import) = item else { return None };
        let [directory, file] = syntax.items.identifier_path_members(import.components) else {
            return None;
        };
        (import.root.as_ref()?.as_str(syntax) == "omega"
            && directory.as_str(syntax) == "build"
            && file.as_str(syntax) == "dependency")
            .then(|| import.alias.as_str(syntax))
    });
    let dependency = imports.next().filter(|_| imports.next().is_none());
    let mut manifest = Manifest::default();
    for &state in syntax.items.state_handles(entry.states) {
        for &statement in syntax
            .items
            .statements(syntax.items.state(state).statements)
        {
            let (expression, local) = match syntax.statements.statement(statement) {
                StatementNode::Assignment(assignment) => (assignment.value, None),
                StatementNode::Call(call) => (call.expression, None),
                StatementNode::LocalData(binding_handle) => (
                    program
                        .ast
                        .statements
                        .local_data(*binding_handle)
                        .initial_value,
                    program
                        .side_table
                        .local_symbol(&program.dense_index, statement),
                ),
                StatementNode::Expression(value) => (*value, None),
                StatementNode::Assembly(_)
                | StatementNode::RootBinding(_)
                | StatementNode::AssemblyFact(_)
                | StatementNode::ProofOutputBindingStatement(_)
                | StatementNode::Transition(_)
                | StatementNode::Dispatch(_)
                | StatementNode::AuthoredAssembly(_) => continue,
            };
            if !expression.is_valid() {
                continue;
            }
            if let Some(name) = field(syntax, expression, "BuildProduct::Package", "name") {
                if manifest.product.replace(Arc::from(name)).is_some() {
                    return None;
                }
                continue;
            }
            let Some(alias) = dependency else { continue };
            let Some((kind, arguments)) = operation(syntax, expression, alias) else {
                continue;
            };
            match (kind, arguments) {
                (DependencyOperation::WithAlias, [target, name]) => {
                    let ExpressionNode::Borrow(borrow) = syntax.expressions.expression(*target)
                    else {
                        continue;
                    };
                    if let Some(symbol) = program
                        .side_table
                        .expression_symbol(&program.dense_index, borrow.target)
                        && let Some(name) = literal(syntax, *name)
                    {
                        manifest.aliases.push((symbol, Arc::from(name)));
                    }
                }
                (DependencyOperation::FromSource, [source]) => {
                    if let Some(location) = field(syntax, *source, "Source::Path", "location") {
                        manifest
                            .dependencies
                            .push((local, Arc::from(directory.join(location))));
                    }
                }
                (DependencyOperation::Add, [_, description, ..]) => {
                    if let Some((DependencyOperation::FromSource, [source])) =
                        operation(syntax, *description, alias)
                        && let Some(location) = field(syntax, *source, "Source::Path", "location")
                    {
                        manifest
                            .dependencies
                            .push((None, Arc::from(directory.join(location))));
                    }
                }
                (
                    DependencyOperation::Add
                    | DependencyOperation::FromSource
                    | DependencyOperation::WithAlias,
                    _,
                ) => {}
            }
        }
    }
    Some(manifest)
}

pub(super) fn read_package_product_name(directory: &Path) -> Option<String> {
    read_manifest(directory)?
        .product
        .map(|product| product.as_ref().to_owned())
}

impl SideTableImportRoots {
    pub fn register_build_manifest_paths(&mut self, directory: &Path) {
        let Some(manifest) = read_manifest(directory) else {
            return;
        };
        for (local, path) in manifest.dependencies {
            let path = std::fs::canonicalize(&path).unwrap_or_else(|_| path.to_path_buf());
            let declared = read_package_product_name(&path);
            let directory_name = path.file_name().and_then(|file| file.to_str());
            let aliases = manifest
                .aliases
                .iter()
                .filter_map(|(symbol, name)| (Some(*symbol) == local).then_some(name.as_ref()));
            for name in directory_name
                .into_iter()
                .chain(declared.as_deref())
                .chain(aliases)
            {
                if !self
                    .named_packages
                    .iter()
                    .any(|(selected, root)| selected.as_ref() == name && root.as_ref() == path)
                {
                    self.named_packages
                        .push((Box::from(name), path.clone().into_boxed_path()));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn import_paths_belong_to_the_dependency_local_in_the_build_entry() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/manifest/tier1/alias_collision");
        let mut imports = SideTableImportRoots::default();
        imports.register_build_manifest_paths(&root);
        let package = root.join("local_package").into_boxed_path();
        assert_eq!(
            imports.named_packages,
            vec![
                ("local_package".into(), package.clone()),
                ("kit".into(), package)
            ]
        );
    }
}
