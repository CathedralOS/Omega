/*
    The shared law for paths that name one trait requirement without a call
    signature.

    Neither visible satisfiers nor an expected call shape may select among
    overloads. Establishment routes, nominal machine binders, and lookup all
    resolve through this module.
*/

use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::signature::StateSignature;
use crate::source_resolved::trait_definition::TraitDefinition;
use crate::source_symbols::JoinedPath;

/*
    One exact trait-requirement row selected by a path that carries no call
    signature. Domain establishment routes and nominal static-machine binders
    share this resolution law: neither visible satisfiers nor an expected call
    shape may select among overloads.
*/
pub struct ExactSignatureFreeRequirement<'program> {
    pub trait_definition: &'program TraitDefinition,
    pub declaring_trait: &'program TraitDefinition,
    pub requirement: &'program StateSignature,
}

pub use crate::source_resolved::expression::SignatureFreeRequirementResolutionError;

pub fn resolve_signature_free_requirement<'program>(
    program: &'program SymbolResolvedTrees,
    path: &[DiagnosticName],
) -> Result<ExactSignatureFreeRequirement<'program>, SignatureFreeRequirementResolutionError> {
    let [trait_path @ .., requirement_name] = path else {
        return Err(SignatureFreeRequirementResolutionError::InvalidPath);
    };
    if trait_path.is_empty() {
        return Err(SignatureFreeRequirementResolutionError::InvalidPath);
    }

    let trait_name = trait_path.joined_path();
    let use_span = requirement_name.source_span();
    let matching_traits = signature_free_trait_candidates(program, &trait_name, use_span);
    let [trait_definition] = matching_traits.as_slice() else {
        return Err(SignatureFreeRequirementResolutionError::TraitNotUnique);
    };

    let matching_requirements = inherited_requirement_candidates(
        program,
        trait_definition,
        requirement_name.as_str(),
        use_span,
    );
    let [(declaring_trait, requirement)] = matching_requirements.as_slice() else {
        return Err(SignatureFreeRequirementResolutionError::RequirementNotUnique);
    };

    Ok(ExactSignatureFreeRequirement {
        trait_definition,
        declaring_trait,
        requirement,
    })
}

/*
    Inherited names keep their original declarations. Reaching one declaration
    through both sides of a diamond does not create a second overload; distinct
    declarations with the same name remain ambiguous. Typed application checking
    separately checks that every path supplies the same parent arguments.
*/
fn inherited_requirement_candidates<'program>(
    program: &'program SymbolResolvedTrees,
    selected_trait: &'program TraitDefinition,
    name: &str,
    use_span: source_text::SourceSpan,
) -> Vec<(&'program TraitDefinition, &'program StateSignature)> {
    let mut pending = vec![selected_trait];
    let mut visited = arena::HandleSet::new();
    let mut requirements = Vec::new();
    while let Some(declaration) = pending.pop() {
        if !visited.insert(declaration.symbol) {
            continue;
        }
        requirements.extend(
            program
                .trait_machine_signatures(declaration.machines)
                .iter()
                .filter(|signature| {
                    signature.name.as_str() == name
                        && program
                            .symbols
                            .source_reference_can_see_symbol(use_span, signature.symbol)
                })
                .map(|signature| (declaration, signature)),
        );
        for parent in program
            .trait_requirements(declaration.requires)
            .iter()
            .chain(declaration.refines.iter())
        {
            if let Some(parent) = program.trait_definition(parent.symbol) {
                pending.push(parent);
            }
        }
    }
    requirements
}

/*
    Share ordinary namespace selection with type and call references. Scanning
    same-leaf traits is insufficient: a loaded module grants no import exposure,
    and a package-qualified path need not equal a declaration's display spelling.
    The lookup retains two witnesses for ambiguity; callers need exactly one
    owner before checking its requirement signatures.
*/
pub(crate) fn signature_free_trait_candidates<'program>(
    program: &'program SymbolResolvedTrees,
    trait_name: &str,
    use_span: source_text::SourceSpan,
) -> Vec<&'program TraitDefinition> {
    match program
        .symbols
        .lookup_signature_free_top_level_from_source_matching(
            trait_name,
            &[symbols::SymbolKind::Trait],
            use_span,
            |_| true,
        ) {
        crate::source_symbols::SymbolLookup::NotFound => Vec::new(),
        crate::source_symbols::SymbolLookup::Unique(selected) => {
            program.trait_definition(selected).into_iter().collect()
        }
        crate::source_symbols::SymbolLookup::Ambiguous { first, second } => {
            let mut matches = Vec::with_capacity(2);
            if let Some(definition) = program.trait_definition(first) {
                matches.push(definition);
            }
            if second != first
                && let Some(definition) = program.trait_definition(second)
            {
                matches.push(definition);
            }
            matches
        }
    }
}

struct AmbiguousUse {
    trait_symbol: symbols::SymbolHandle,
    trait_name: String,
    requirement_name: String,
    use_span: source_text::SourceSpan,
    message: String,
}

/*
    Report overload additions at both sides of the compatibility break before
    either normalizer consumes authored signature-free paths.
*/
pub(crate) fn validate_signature_free_requirement_compatibility(
    program: &SymbolResolvedTrees,
    first_type_parameter: usize,
) -> Vec<diagnostics::Diagnostic> {
    let mut uses = Vec::new();
    for (_, parameter) in program
        .tables
        .declarations
        .data_type_parameters
        .iter_from(first_type_parameter)
    {
        let Some((requirement, _, rendered)) = super::authored_nominal_requirement(parameter)
        else {
            continue;
        };
        collect_ambiguous_use(
            program,
            requirement,
            format!(
                "nominal machine parameter `{}` requirement `{rendered}` does not resolve to one exact trait requirement; signature-free references reject overloads",
                parameter.name
            ),
            &mut uses,
        );
    }
    if uses.is_empty() {
        return Vec::new();
    }
    if uses.len() > 1
        && !uses.is_sorted_by_key(|use_site| {
            (
                use_site.use_span.source_id.0,
                use_site.use_span.span.start,
                use_site.use_span.span.end,
            )
        })
    {
        uses.sort_by_key(|use_site| {
            (
                use_site.use_span.source_id.0,
                use_site.use_span.span.start,
                use_site.use_span.span.end,
            )
        });
    }

    let mut families: Vec<(
        symbols::SymbolHandle,
        String,
        String,
        source_text::SourceSpan,
    )> = Vec::new();
    for use_site in &uses {
        if families.iter().any(|(symbol, requirement, _, _)| {
            *symbol == use_site.trait_symbol && requirement == &use_site.requirement_name
        }) {
            continue;
        }
        let trait_definition = program
            .trait_definition(use_site.trait_symbol)
            .expect("ambiguous signature-free family retains its declaring trait");
        families.push((
            use_site.trait_symbol,
            use_site.requirement_name.clone(),
            use_site.trait_name.clone(),
            trait_definition.name.source_span(),
        ));
    }
    if families.len() > 1
        && !families.is_sorted_by(|left, right| {
            (left.3.source_id.0, left.3.span.start, left.1.as_str())
                <= (right.3.source_id.0, right.3.span.start, right.1.as_str())
        })
    {
        families.sort_by(|left, right| {
            (left.3.source_id.0, left.3.span.start, left.1.as_str()).cmp(&(
                right.3.source_id.0,
                right.3.span.start,
                right.1.as_str(),
            ))
        });
    }

    let mut diagnostics = families
    .into_iter()
    .map(|(_, requirement, trait_name, span)| {
        diagnostics::Diagnostic::error(format!(
            "trait `{trait_name}` overloads requirement `{requirement}`, breaking unqualified references"
        ))
        .with_source_span(span)
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidRequirementReference)
    })
    .collect::<Vec<_>>();
    diagnostics.extend(uses.into_iter().map(|use_site| {
        diagnostics::Diagnostic::error(use_site.message)
            .with_source_span(use_site.use_span)
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidRequirementReference)
    }));
    diagnostics
}

fn collect_ambiguous_use(
    program: &SymbolResolvedTrees,
    path: &[DiagnosticName],
    message: String,
    uses: &mut Vec<AmbiguousUse>,
) {
    let [trait_path @ .., requirement_name] = path else {
        return;
    };
    let trait_name = trait_path.joined_path();
    let matching_traits =
        signature_free_trait_candidates(program, &trait_name, requirement_name.source_span());
    let [trait_definition] = matching_traits.as_slice() else {
        return;
    };
    let candidates = inherited_requirement_candidates(
        program,
        trait_definition,
        requirement_name.as_str(),
        requirement_name.source_span(),
    );
    if candidates.len() <= 1 {
        return;
    }
    let first_owner = candidates[0].0;
    let trait_definition = if candidates
        .iter()
        .all(|(owner, _)| owner.symbol == first_owner.symbol)
    {
        first_owner
    } else {
        trait_definition
    };
    uses.push(AmbiguousUse {
        trait_symbol: trait_definition.symbol,
        trait_name: trait_definition.name.as_str().to_owned(),
        requirement_name: requirement_name.as_str().to_owned(),
        use_span: requirement_name.source_span(),
        message,
    });
}

/// A bare trait member passed to the core callable query has no call
/// signature. Select it before the authored path records its declaration.
pub(super) fn bind_reflected_requirement_paths(
    program: &mut SymbolResolvedTrees,
    expressions: &[crate::source_resolved::expression::ExpressionHandle],
) -> Result<(), diagnostics::Diagnostic> {
    use crate::source_resolved::expression::ExpressionNode;
    use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
    use symbols::SymbolKind;

    for &expression in expressions {
        let table = &program.tables.bodies.expressions;
        let ExpressionNode::Call(call) = table.expression(expression) else {
            continue;
        };
        let mut query = call.target_symbol;
        if !program.symbols.symbols().nodes().is_valid(query) {
            continue;
        }
        if program.symbols.get(query).kind == SymbolKind::State {
            query = program.symbols.get(query).parent;
        }
        if program.symbols.core_vocabulary(query)
            != Some(CoreVocabulary::Reflection(ReflectionDeclaration::Callable))
        {
            continue;
        }
        let [operand] = table.expression_handles(call.arguments) else {
            continue;
        };
        let operand = *operand;
        let ExpressionNode::Name(path) = table.expression(operand) else {
            continue;
        };
        if path.static_application.is_valid()
            || (path.head_symbol.is_valid()
                && !matches!(
                    program.symbols.get(path.head_symbol).kind,
                    SymbolKind::Module | SymbolKind::Trait
                ))
        {
            continue;
        }
        let members = table.name_path_members(path.members);
        let selected = match resolve_signature_free_requirement(program, members) {
            Ok(selected) => selected.requirement.symbol,
            Err(SignatureFreeRequirementResolutionError::RequirementNotUnique) => {
                return Err(diagnostics::Diagnostic::error(format!(
                    "callable description `{}` must name one exact requirement without an overload signature",
                    members.joined_path()
                ))
                .with_source_span(table.source_span(operand))
                .with_refusal_kind(
                    diagnostics::ResolutionRefusalKind::InvalidRequirementReference,
                ));
            }
            Err(_) => continue,
        };
        let coordinates = path.member_symbols;
        let mut owners =
            crate::names::qualified_declaration_owners(&program.symbols, members, path.head_symbol);
        owners.push(selected);
        if owners.len() != coordinates.count() as usize {
            return Err(diagnostics::Diagnostic::error(
                "the reflected requirement is missing its qualified declaration owners",
            )
            .with_source_span(table.source_span(operand))
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
        }
        let table = &mut program.tables.bodies.expressions;
        if let ExpressionNode::Name(path) = table.expression_mut(operand) {
            path.symbol = selected;
        }
        for (offset, owner) in (0u32..).zip(owners) {
            table.set_name_path_member_symbol_at_offset(coordinates, offset, owner);
        }
    }
    Ok(())
}

/// Resolve each `(machine satisfies Trait<Args>::member)` expression's exact
/// trait and signature-free requirement symbol, enforcing ordinary visibility
/// and rejecting overloaded or missing requirements.
pub(crate) fn bind_requirement_binding_expressions(
    program: &mut SymbolResolvedTrees,
    expressions: &[crate::source_resolved::expression::ExpressionHandle],
) -> Result<(), diagnostics::Diagnostic> {
    use crate::source_resolved::expression::ExpressionNode;

    let mut updates = Vec::new();
    for &expression in expressions {
        let table = &program.tables.bodies.expressions;
        let ExpressionNode::RequirementBinding(binding) = table.expression(expression) else {
            continue;
        };
        let path = [binding.trait_name.clone(), binding.requirement.clone()];
        let exact = resolve_signature_free_requirement(program, &path).map_err(|error| {
            let rendered = format!("{}::{}", binding.trait_name, binding.requirement);
            let reason = match error {
                SignatureFreeRequirementResolutionError::InvalidPath => {
                    format!("binding expression `{rendered}` must name an exact `Trait::requirement`")
                }
                SignatureFreeRequirementResolutionError::TraitNotUnique => {
                    format!("binding expression `{rendered}` does not resolve to one exact trait")
                }
                SignatureFreeRequirementResolutionError::RequirementNotUnique => format!(
                    "binding expression `{rendered}` does not resolve to one exact trait requirement; signature-free references reject overloads"
                ),
            };
            diagnostics::Diagnostic::error(reason)
                .with_source_span(table.source_span(expression))
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidRequirementReference)
        })?;
        updates.push((
            expression,
            exact.trait_definition.symbol,
            exact.declaring_trait.symbol,
            exact.requirement.symbol,
        ));
    }
    for (expression, trait_symbol, declaring_trait_symbol, requirement_symbol) in updates {
        if let ExpressionNode::RequirementBinding(binding) =
            program.tables.bodies.expressions.expression_mut(expression)
        {
            binding.trait_symbol = trait_symbol;
            binding.declaring_trait_symbol = declaring_trait_symbol;
            binding.requirement_symbol = requirement_symbol;
        }
    }
    Ok(())
}
