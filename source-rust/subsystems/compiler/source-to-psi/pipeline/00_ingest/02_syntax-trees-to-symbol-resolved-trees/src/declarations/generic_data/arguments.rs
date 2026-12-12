/*
    Closed argument identities and lifetime-bearing type substitution.
    Closed array extents share the declared-constant reader with structural
    matching. Observe geometry for identity and display without rewriting the
    authored type: receiving resolution still owns its selected extent origin.
*/
use crate::declarations::declaration_selection;
use crate::declarations::declaration_selection::GenericApplicationSubstitution;
use crate::declarations::generic_data::ClosedArgumentIdentity;
use crate::declarations::generic_data::ClosedConstraintIdentity;
use crate::declarations::generic_data::GenericData;
use crate::declarations::generic_data::selected_data_item;
use crate::declarations::type_equations::{EquationTemplate, complete_equation_arguments};
use crate::tables::syntax_type_references;
use arena::HandleSpan;
use diagnostics::Diagnostic;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::ExpressionNode;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::DomainDefinition;
use syntax_trees::item::Item;
use syntax_trees::item::ItemHandle;
use syntax_trees::item::TypeParameter;
use syntax_trees::item::TypeParameterKind;
use syntax_trees::types::DomainConstraint;
use syntax_trees::types::FixedArrayLength;
use syntax_trees::types::TypeConstraintNode;
use syntax_trees::types::TypeReferenceHandle;
use syntax_trees::types::TypeReferenceNode;

/*
    Recover every omitted trailing binder of `base_info` from its type
    equations and verify the equations against the supplied prefix. The
    returned tuple is complete; recovered const binders are the canonical
    decimal `Named` leaves literal const arguments already use.
*/
pub(super) fn complete_argument_tuple(
    syntax: &mut SyntaxTrees,
    base_info: &GenericData,
    base_name: &Identifier,
    supplied: &[TypeReferenceHandle],
    selection: Option<&declaration_selection::ConstantSelection>,
) -> Result<Vec<TypeReferenceHandle>, Diagnostic> {
    let Some(definition) = syntax.root_item(base_info.declaration).as_data() else {
        return Err(
            Diagnostic::error("structural data equation lost its declaration")
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
        );
    };
    let template = EquationTemplate {
        kind: "data",
        name: &base_info.name,
        parameters: definition.type_parameters,
        invocation_lifetimes: &[],
        parameter_names: &base_info.parameter_names,
        const_parameter_types: &base_info.const_parameter_types,
        type_equations: &base_info.type_equations,
    };
    complete_equation_arguments(syntax, template, base_name, supplied, selection)
}

/*
    Diagnostic names for admitted closed arguments, not application identity.
    Range shells require structured observations from typed numeric evaluation;
    this syntax owner never evaluates their bounds. Substitution retains the
    original argument type and its constraints. Instance sharing uses the exact
    declaration/argument identities below, not matching rendered names.
*/
pub(crate) fn monomorphizable_argument_slugs(
    syntax: &SyntaxTrees,
    argument_handles: &[TypeReferenceHandle],
    selection: Option<&declaration_selection::ConstantSelection>,
) -> Option<Vec<String>> {
    argument_handles
        .iter()
        .map(|&argument| type_reference_slug(syntax, argument, selection))
        .collect()
}

/*
    Rebind erased lifetimes carried by an already-synthesized local instance
    from one concrete outer use to the outer template's own binder roster.

    This first exact cohort is deliberately positional: the nested instance
    must forward the complete outer lifetime application in the same order.
    That preserves one stable synthesized definition across differently named
    use-site lifetimes without inventing binders or choosing an alias/routing
    policy. Broader permutations remain on the unnormalized path.
*/
pub(super) fn canonicalize_monomorphizable_argument_handles(
    syntax: &mut SyntaxTrees,
    base_info: &GenericData,
    outer_lifetime_arguments: &[Identifier],
    argument_handles: &[TypeReferenceHandle],
) -> Option<Vec<TypeReferenceHandle>> {
    base_info
        .const_parameter_types
        .iter()
        .zip(argument_handles)
        .map(|(const_parameter_type, argument)| {
            if const_parameter_type.is_some() {
                Some(*argument)
            } else {
                canonicalize_lifetime_bearing_type_argument(
                    syntax,
                    *argument,
                    &base_info.lifetime_parameters,
                    outer_lifetime_arguments,
                )
            }
        })
        .collect()
}

pub(crate) fn canonicalize_lifetime_bearing_type_argument(
    syntax: &mut SyntaxTrees,
    type_reference: TypeReferenceHandle,
    outer_lifetime_parameters: &[Identifier],
    outer_lifetime_arguments: &[Identifier],
) -> Option<TypeReferenceHandle> {
    enum Action<A> {
        Reference(TypeReferenceHandle, A),
        Slice(TypeReferenceHandle),
        FixedArray(TypeReferenceHandle, usize),
        RebindGeneric(Identifier),
        Unchanged,
        Reject,
    }
    let action = match syntax_type_references(syntax).type_reference(type_reference) {
        TypeReferenceNode::Reference {
            referee,
            access,
            lifetime: None,
        } => Action::Reference(*referee, *access),
        TypeReferenceNode::Slice { element_type } => Action::Slice(*element_type),
        TypeReferenceNode::Generic {
            base_name,
            lifetime_arguments,
            arguments,
        } if !lifetime_arguments.is_empty()
            && arguments.is_empty()
            && exact_synthesized_lifetime_instance(
                syntax,
                base_name.as_str(syntax),
                lifetime_arguments.len(),
            ) =>
        {
            if outer_lifetime_parameters.len() != outer_lifetime_arguments.len()
                || lifetime_arguments.len() != outer_lifetime_arguments.len()
                || !lifetime_arguments
                    .iter()
                    .zip(outer_lifetime_arguments)
                    .all(|(nested, outer)| nested.as_str(syntax) == outer.as_str(syntax))
            {
                Action::Reject
            } else if lifetime_arguments
                .iter()
                .zip(outer_lifetime_parameters)
                .all(|(nested, param)| nested.as_str(syntax) == param.as_str(syntax))
            {
                Action::Unchanged
            } else {
                Action::RebindGeneric(base_name.clone())
            }
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length: FixedArrayLength::Literal(length),
        } => Action::FixedArray(*element_type, *length),
        _ => Action::Unchanged,
    };
    match action {
        Action::Unchanged => Some(type_reference),
        Action::Reject => None,
        Action::Reference(referee, access) => {
            let next = canonicalize_lifetime_bearing_type_argument(
                syntax,
                referee,
                outer_lifetime_parameters,
                outer_lifetime_arguments,
            )?;
            if next == referee {
                Some(type_reference)
            } else {
                Some(syntax.type_references.insert_reference(next, access))
            }
        }
        Action::Slice(element_type) => {
            let next = canonicalize_lifetime_bearing_type_argument(
                syntax,
                element_type,
                outer_lifetime_parameters,
                outer_lifetime_arguments,
            )?;
            if next == element_type {
                Some(type_reference)
            } else {
                Some(
                    syntax
                        .type_references
                        .insert(TypeReferenceNode::Slice { element_type: next }),
                )
            }
        }
        Action::FixedArray(element_type, length) => {
            let next = canonicalize_lifetime_bearing_type_argument(
                syntax,
                element_type,
                outer_lifetime_parameters,
                outer_lifetime_arguments,
            )?;
            if next == element_type {
                Some(type_reference)
            } else {
                Some(
                    syntax
                        .tables
                        .type_references
                        .insert(TypeReferenceNode::FixedArray {
                            element_type: next,
                            length: FixedArrayLength::Literal(length),
                        }),
                )
            }
        }
        Action::RebindGeneric(base_name) => Some(syntax.tables.type_references.insert(
            TypeReferenceNode::Generic {
                base_name,
                lifetime_arguments: outer_lifetime_parameters.to_vec(),
                arguments: HandleSpan::empty(),
            },
        )),
    }
}

pub(crate) fn exact_synthesized_lifetime_instance(
    syntax: &SyntaxTrees,
    name: &str,
    lifetime_arity: usize,
) -> bool {
    lifetime_arity > 0
        && syntax.root_items().any(|item| {
            matches!(
                item,
                Item::Data(definition)
                    if definition.name.as_str(syntax) == name
                        && definition.generic_instance.is_some()
                        && definition.type_parameters.is_empty()
                        && definition.lifetime_parameters.len() == lifetime_arity
            )
        })
}

/*
    Naming metadata for closed types, arrays, qualifications and observed ranges.
    Unsupported or open shapes remain on the ordinary generic path.
*/
pub(crate) fn type_reference_slug(
    syntax: &SyntaxTrees,
    handle: TypeReferenceHandle,
    selection: Option<&declaration_selection::ConstantSelection>,
) -> Option<String> {
    match syntax.tables.type_references.type_reference(handle) {
        TypeReferenceNode::Reference {
            referee,
            access,
            lifetime: None,
        } => {
            let access = access.borrow_prefix();
            Some(format!(
                "{access}{}",
                type_reference_slug(syntax, *referee, selection)?
            ))
        }
        TypeReferenceNode::Slice { element_type } => Some(format!(
            "[{}]",
            type_reference_slug(syntax, *element_type, selection)?
        )),
        TypeReferenceNode::Named(name) => Some(name.as_str(syntax).to_string()),
        TypeReferenceNode::ConstExpression(expression) => {
            match syntax.expressions.expression(*expression) {
                ExpressionNode::Integer(literal) => {
                    super::integer_literal_value(literal).map(|value| value.to_string())
                }
                ExpressionNode::Name {
                    members: path,
                    application: path_application,
                } if path_application.is_none() => {
                    let [member] = syntax.expressions.identifier_path_members(path.to_owned())
                    else {
                        return None;
                    };
                    Some(member.as_str(syntax).to_owned())
                }
                _ => None,
            }
        }
        TypeReferenceNode::Generic {
            base_name,
            lifetime_arguments,
            arguments,
        } if syntax_type_references(syntax)
            .type_reference_handles(*arguments)
            .is_empty()
            && exact_synthesized_lifetime_instance(
                syntax,
                base_name.as_str(syntax),
                lifetime_arguments.len(),
            ) =>
        {
            Some(base_name.as_str(syntax).to_owned())
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            let length = super::closed_fixed_array_length(
                syntax,
                length,
                &GenericApplicationSubstitution::new(),
                selection,
            )
            .ok()?;
            if length == 0 {
                return None;
            }
            Some(format!(
                "[{}; {length}]",
                type_reference_slug(syntax, *element_type, selection)?
            ))
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let base = type_reference_slug(syntax, *base_type, selection)?;
            let mut rendered = Vec::new();
            for constraint in syntax_type_references(syntax).constraints(*constraints) {
                rendered.push(constraint_slug(syntax, constraint, selection)?);
            }
            if rendered.is_empty() {
                return Some(base);
            }
            Some(format!("{base} in {}", rendered.join(" + ")))
        }
        _ => None,
    }
}

/*
    Nameable behavior/domain tags. Ranges need their exact owner observation,
    handled by the caller, rather than rendering an arbitrary expression here.
    An indexed declared domain renders its name with the index tuple.
*/
pub(crate) fn constraint_slug(
    syntax: &SyntaxTrees,
    constraint: &TypeConstraintNode,
    selection: Option<&declaration_selection::ConstantSelection>,
) -> Option<String> {
    match constraint {
        TypeConstraintNode::Named(name) => Some(name.as_str(syntax).to_string()),
        TypeConstraintNode::Domain(domain) => {
            let arguments = syntax_type_references(syntax).type_reference_handles(domain.arguments);
            if arguments.is_empty() {
                return Some(domain.name.as_str(syntax).to_string());
            }
            let indices = arguments
                .iter()
                .map(|argument| type_reference_slug(syntax, *argument, selection))
                .collect::<Option<Vec<_>>>()?;
            Some(format!(
                "{}<{}>",
                domain.name.as_str(syntax),
                indices.join(",")
            ))
        }
        TypeConstraintNode::ArithmeticDomain(domain) => Some(domain.name().to_string()),
    }
}

/*
    Classify only arguments the existing closed-shape gate has admitted. Open
    binders remain on the ordinary generic path; no unresolved name is an atom.
    The shared parameter-argument zip: each argument's closed identity —
    `Const`-kinded binders marking it const — or `None` when lengths disagree
    or any argument stays open.
*/
fn closed_argument_identities(
    syntax: &SyntaxTrees,
    selection: Option<&crate::declarations::declaration_selection::ConstantSelection>,
    parameters: &[TypeParameter],
    arguments: &[TypeReferenceHandle],
) -> Option<Vec<ClosedArgumentIdentity>> {
    if parameters.len() != arguments.len() {
        return None;
    }
    parameters
        .iter()
        .zip(arguments)
        .map(|(parameter, argument)| {
            closed_parameter_argument_identity(syntax, selection, *argument, &parameter.kind)
        })
        .collect::<Option<Vec<_>>>()
}

/*
    Close an argument under its receiving declaration's actual parameter kind.
    Implementations do not enter the data namespace; unsupported static operand
    categories stay on the ordinary resolver/checker path.
*/
pub(crate) fn closed_parameter_argument_identity(
    syntax: &SyntaxTrees,
    selection: Option<&declaration_selection::ConstantSelection>,
    handle: TypeReferenceHandle,
    kind: &TypeParameterKind,
) -> Option<ClosedArgumentIdentity> {
    match kind {
        TypeParameterKind::Type => closed_argument_identity(syntax, selection, handle, false),
        TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. } => {
            closed_argument_identity(syntax, selection, handle, true)
        }
        TypeParameterKind::Implementation => {
            let origin = syntax.type_references.generic_application_origin(handle);
            let handle = if origin.is_valid() { origin } else { handle };
            let (name, arguments) = match syntax.type_references.type_reference(handle) {
                TypeReferenceNode::Named(name) => (name, &[][..]),
                TypeReferenceNode::Generic {
                    base_name,
                    lifetime_arguments,
                    arguments,
                } if lifetime_arguments.is_empty() => (
                    base_name,
                    syntax.type_references.type_reference_handles(*arguments),
                ),
                _ => return None,
            };
            let declaration = selection?.implementation_item(syntax, name).ok()?;
            let Item::Conformance(implementation) = syntax.root_item(declaration) else {
                return None;
            };
            if !implementation.lifetime_parameters.is_empty() {
                return None;
            }
            let parameters = syntax.items.type_parameters(implementation.type_parameters);
            Some(ClosedArgumentIdentity::Implementation(
                declaration,
                closed_argument_identities(syntax, selection, parameters, arguments)?,
            ))
        }
        TypeParameterKind::SomeType
        | TypeParameterKind::Machine { .. }
        | TypeParameterKind::Proof { .. }
        | TypeParameterKind::Proposition { .. } => None,
    }
}

pub(crate) fn closed_argument_identity(
    syntax: &SyntaxTrees,
    selection: Option<&declaration_selection::ConstantSelection>,
    handle: TypeReferenceHandle,
    is_constant: bool,
) -> Option<ClosedArgumentIdentity> {
    let original = syntax.type_references.generic_application_origin(handle);
    if original.is_valid() {
        let TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } = syntax.type_references.type_reference(original)
        else {
            return None;
        };
        let declaration = selected_data_item(syntax, selection, base_name)?;
        let data = syntax.root_item(declaration).as_data()?;
        let parameters = syntax.items.type_parameters(data.type_parameters);
        let arguments = syntax.type_references.type_reference_handles(*arguments);
        let identities = closed_argument_identities(syntax, selection, parameters, arguments)?;
        return Some(ClosedArgumentIdentity::Instance(declaration, identities));
    }
    match syntax.type_references.type_reference(handle) {
        TypeReferenceNode::Reference {
            referee,
            access,
            lifetime: None,
        } => Some(ClosedArgumentIdentity::Reference(
            *access,
            Box::new(closed_argument_identity(
                syntax, selection, *referee, false,
            )?),
        )),
        TypeReferenceNode::Slice { element_type } => Some(ClosedArgumentIdentity::Slice(Box::new(
            closed_argument_identity(syntax, selection, *element_type, false)?,
        ))),
        TypeReferenceNode::Generic {
            base_name,
            lifetime_arguments,
            arguments,
        } => {
            if let Some(sign) =
                selection.and_then(|selection| selection.integer_family(syntax, base_name))
            {
                let [argument] = syntax.type_references.type_reference_handles(*arguments) else {
                    return None;
                };
                if !lifetime_arguments.is_empty() {
                    return None;
                }
                let carrier = crate::declarations::integer_widths::normalized_carrier(
                    syntax, sign, *argument,
                )?;
                return Some(ClosedArgumentIdentity::Builtin(
                    symbols::BuiltinTypeAtom::Integer(carrier),
                ));
            }
            if arguments.is_empty() {
                let base_str = base_name.as_str(syntax);
                let mut candidates = syntax.root_items().filter_map(|item| match item {
                    Item::Data(data)
                        if data.name.as_str(syntax) == base_str
                            && data.lifetime_parameters.len() == lifetime_arguments.len()
                            && data.generic_instance.is_some() =>
                    {
                        Some(data)
                    }
                    _ => None,
                });
                let instance = candidates.next()?;
                if candidates.next().is_some() {
                    return None;
                }
                return closed_argument_identity(
                    syntax,
                    selection,
                    instance.generic_instance?,
                    false,
                );
            }
            let declaration = selected_data_item(syntax, selection, base_name)?;
            let data = syntax.root_item(declaration).as_data()?;
            let parameters = syntax.items.type_parameters(data.type_parameters);
            let arguments = syntax.type_references.type_reference_handles(*arguments);
            Some(ClosedArgumentIdentity::Instance(
                declaration,
                closed_argument_identities(syntax, selection, parameters, arguments)?,
            ))
        }
        TypeReferenceNode::Named(name) if is_constant => Some(ClosedArgumentIdentity::Constant(
            name.as_str(syntax).to_owned(),
        )),
        TypeReferenceNode::ConstExpression(expression) if is_constant => {
            match syntax.expressions.expression(*expression) {
                ExpressionNode::Integer(literal) => super::integer_literal_value(literal)
                    .map(|value| ClosedArgumentIdentity::Constant(value.to_string())),
                ExpressionNode::Name {
                    members: path,
                    application: path_application,
                } if path_application.is_none() => {
                    let [member] = syntax.expressions.identifier_path_members(path.to_owned())
                    else {
                        return None;
                    };
                    Some(ClosedArgumentIdentity::Constant(
                        member.as_str(syntax).to_owned(),
                    ))
                }
                _ => None,
            }
        }
        TypeReferenceNode::Named(name) => super::closed_name_identity(syntax, selection, name),
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => Some(ClosedArgumentIdentity::Array(
            Box::new(closed_argument_identity(
                syntax,
                selection,
                *element_type,
                false,
            )?),
            super::closed_fixed_array_length(
                syntax,
                length,
                &GenericApplicationSubstitution::new(),
                selection,
            )
            .ok()?,
        )),
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let base = closed_argument_identity(syntax, selection, *base_type, false)?;
            let mut identities = Vec::with_capacity(constraints.count() as usize);
            for constraint in syntax_type_references(syntax)
                .constraints(*constraints)
                .iter()
            {
                identities.push(match constraint {
                    TypeConstraintNode::ArithmeticDomain(domain) => {
                        ClosedConstraintIdentity::Arithmetic(*domain)
                    }
                    TypeConstraintNode::Domain(domain) if !domain.arguments.is_empty() => {
                        indexed_domain_identity(
                            syntax,
                            selection,
                            &domain.name,
                            &base,
                            domain.arguments,
                        )?
                    }
                    TypeConstraintNode::Named(name)
                    | TypeConstraintNode::Domain(syntax_trees::types::DomainConstraint {
                        name,
                        arguments: _,
                    }) => {
                        let name_str = name.as_str(syntax);
                        if let Some(selection) = selection {
                            match selection.domain(syntax, name_str, name.source_span(), None) {
                                Some(domain) => {
                                    if closed_argument_identity(
                                        syntax,
                                        Some(selection),
                                        domain.target_type,
                                        false,
                                    )
                                    .as_ref()
                                        != Some(&base)
                                    {
                                        return None;
                                    }
                                    let declaration = syntax
                                        .root_item_handles()
                                        .iter()
                                        .copied()
                                        .find(|handle| {
                                            matches!(syntax.root_item(*handle), Item::Domain(candidate)
                                                if std::ptr::eq(candidate, domain))
                                        })?;
                                    ClosedConstraintIdentity::Declaration(declaration)
                                }
                                None => {
                                    if selection.contested_domain(
                                        syntax,
                                        name_str,
                                        name.source_span(),
                                    ) {
                                        return None;
                                    }
                                    let carrier = syntax_type_references(syntax)
                                        .type_reference(*base_type)
                                        .as_named()?;
                                    ClosedConstraintIdentity::RetainedDeclaration(
                                        selection
                                            .retained_domain_identity(syntax, carrier, name)?,
                                    )
                                }
                            }
                        } else {
                            let is_qualified = name_str.contains("::");
                            let mut candidates =
                                syntax.root_item_handles().iter().copied().filter(|handle| {
                                    let Some(domain) = syntax.root_item(*handle).as_domain() else {
                                        return false;
                                    };
                                    let domain_name = domain.name.as_str(syntax);
                                    let matching_name = domain_name == name_str
                                        || (!is_qualified
                                            && domain_name.rsplit("::").next() == Some(name_str));
                                    matching_name
                                        && closed_argument_identity(
                                            syntax,
                                            None,
                                            domain.target_type,
                                            false,
                                        )
                                        .as_ref()
                                            == Some(&base)
                                });
                            let declaration = candidates.next()?;
                            if candidates.next().is_some() {
                                return None;
                            }
                            ClosedConstraintIdentity::Declaration(declaration)
                        }
                    }
                });
            }
            Some(ClosedArgumentIdentity::Constrained(
                Box::new(base),
                identities,
            ))
        }
        _ => None,
    }
}

/*
    The family's index telescope and whether its leading type binder names the
    carrier: `domain<T> T::Foreign` reserves its first parameter for the
    generic carrier, while a concrete carrier like
    `domain<const C: u64> u64::AtMost<C>` keeps every declared parameter as an
    index. This is the one rule shared by identity, argument normalization and
    the structural matcher in `type_structure::applications`.
*/
pub(crate) fn domain_index_telescope(
    syntax: &SyntaxTrees,
    definition: &DomainDefinition,
) -> (Vec<TypeParameter>, bool) {
    let parameters = syntax.items.type_parameters(definition.type_parameters);
    let target_name = match syntax_type_references(syntax).type_reference(definition.target_type) {
        TypeReferenceNode::Named(target) => Some(target.as_str(syntax)),
        _ => None,
    };
    let generic_carrier = parameters.first().is_some_and(|parameter| {
        matches!(parameter.kind, TypeParameterKind::Type)
            && target_name == Some(parameter.name.as_str(syntax))
    });
    (
        parameters[usize::from(generic_carrier)..].to_vec(),
        generic_carrier,
    )
}

/*
    Rejoin an authored domain family through the shared namespace authority.
    Resolution threads the selection it built for the program to every caller;
    without one there is no authority to name the family, so none is selected.
    Never rescue a contested or inaccessible owner with a leaf-name scan.
*/
pub(crate) fn selected_domain_family(
    syntax: &SyntaxTrees,
    selection: Option<&declaration_selection::ConstantSelection>,
    name: &Identifier,
    carrier: Option<&str>,
) -> Option<ItemHandle> {
    let selection = selection?;
    let definition = selection
        .domain_family(syntax, name.as_str(syntax), name.source_span(), carrier)
        .map(|(_, definition)| definition)
        .or_else(|| selection.domain(syntax, name.as_str(syntax), name.source_span(), carrier))?;
    syntax.root_item_handles().iter().copied().find(|handle| {
        syntax
            .root_item(*handle)
            .as_domain()
            .is_some_and(|candidate| std::ptr::eq(candidate, definition))
    })
}

/*
    Identity for an indexed declared-domain application: the declaration the
    authored name selects on this carrier plus each index argument's own
    closed identity under the family's declared index telescope. Selection
    follows the shared declaration authority used by structural matching.
    Fixed families require their declared carrier; generic families retain the
    actual carrier in the enclosing constrained identity independently of the
    family's index tuple. Competing owners decline rather than equate spellings.
*/
fn indexed_domain_identity(
    syntax: &SyntaxTrees,
    selection: Option<&declaration_selection::ConstantSelection>,
    authored: &Identifier,
    carrier: &ClosedArgumentIdentity,
    arguments: HandleSpan<TypeReferenceHandle>,
) -> Option<ClosedConstraintIdentity> {
    let declaration = selected_domain_family(syntax, selection, authored, None)?;
    let definition = syntax.root_item(declaration).as_domain()?;
    let (index_parameters, generic_carrier) = domain_index_telescope(syntax, definition);
    if !generic_carrier
        && closed_argument_identity(syntax, selection, definition.target_type, false).as_ref()
            != Some(carrier)
    {
        return None;
    }
    let arguments = syntax.type_references.type_reference_handles(arguments);
    let indices = closed_argument_identities(syntax, selection, &index_parameters, arguments)?;
    Some(ClosedConstraintIdentity::IndexedDeclaration(
        declaration,
        indices,
    ))
}

/*
    One in-forest `domain` declaration selected as a carrier-qualified
    application head.
*/
pub(crate) struct DomainHead {
    pub(crate) declaration: ItemHandle,
    /*
        The declaration's own name. A generic family's retains only the domain
        segments (`domain<const C: u64> u64::AtMost<C>` declares `AtMost`),
        which is also the canonical constraint name a rewritten spelling
        carries.
    */
    pub(crate) declared_name: Identifier,
    /*
        The family's index telescope: its declared parameters minus a leading
        type binder that names a generic carrier (`domain<T> T::Foreign`).
    */
    pub(crate) index_parameters: Vec<TypeParameter>,
    /* The declared carrier, retained as the canonical constrained base. */
    pub(crate) carrier: DomainCarrier,
}

/*
    A qualified head retains its authored carrier until it can join an ordinary
    type tree. Fixed families retain their declared tree; generic families bind
    the spelled carrier independently from their index telescope.
*/
#[derive(Clone)]
pub(crate) enum DomainCarrier {
    Type(TypeReferenceHandle),
    Named(Identifier),
}

impl DomainCarrier {
    pub(crate) fn materialize(self, syntax: &mut SyntaxTrees) -> TypeReferenceHandle {
        match self {
            Self::Type(reference) => reference,
            Self::Named(name) => syntax
                .type_references
                .insert(TypeReferenceNode::Named(name)),
        }
    }

    pub(crate) fn identity(
        &self,
        syntax: &SyntaxTrees,
        selection: Option<&declaration_selection::ConstantSelection>,
    ) -> Option<ClosedArgumentIdentity> {
        match self {
            Self::Type(reference) => closed_argument_identity(syntax, selection, *reference, false),
            Self::Named(name) => super::closed_name_identity(syntax, selection, name),
        }
    }
}

/*
    Select the domain a `Carrier::Name` or bare `Name` head applies: the
    shared declaration authority owns the spelled leaf. Fixed families check
    the prefix against their declared target; generic families retain the
    explicit prefix as a type tree for ordinary structural binding. Competing
    or carrier-mismatched owners decline rather than equate spellings. Identity
    sees exactly the declaration chosen by the structural matcher.
*/
pub(crate) fn domain_application_head(
    syntax: &SyntaxTrees,
    selection: Option<&declaration_selection::ConstantSelection>,
    name: &Identifier,
) -> Option<DomainHead> {
    let spelled = name.as_str(syntax);
    let (carrier, leaf) = match spelled.rsplit_once("::") {
        Some((carrier, leaf)) => (Some(carrier), leaf),
        None => (None, spelled),
    };
    let family = Identifier::new(leaf, name.source_span());
    let declaration = selected_domain_family(syntax, selection, &family, carrier)?;
    let definition = syntax.root_item(declaration).as_domain()?;
    let (index_parameters, generic_carrier) = domain_index_telescope(syntax, definition);
    let carrier = if generic_carrier {
        DomainCarrier::Named(Identifier::new(carrier?, name.source_span()))
    } else {
        if let Some(carrier) = carrier {
            let authored = Identifier::new(carrier, name.source_span());
            if super::closed_name_identity(syntax, selection, &authored)?
                != closed_argument_identity(syntax, selection, definition.target_type, false)?
            {
                return None;
            }
        }
        DomainCarrier::Type(definition.target_type)
    };
    Some(DomainHead {
        declaration,
        declared_name: definition.name.clone(),
        index_parameters,
        carrier,
    })
}

/*
    A carrier-qualified `Carrier::Name<indices>` type spells the same domain
    application as the constrained `Carrier in Name<indices>` node. Rewrite
    every reachable head in `positions` before the closed-index
    canonicalization snapshot so a module constant inside one folds exactly as
    an authored constraint, and solving, identity, naming and substitution all
    observe the one canonical shape the constrained spelling produces.
    `positions` is the owner-position walk: every type reference reachable
    from a concrete owner or an open template member.
*/
pub(crate) fn normalize_domain_head_positions(
    syntax: &mut SyntaxTrees,
    selection: Option<&declaration_selection::ConstantSelection>,
    positions: &[TypeReferenceHandle],
) {
    for &position in positions {
        normalize_domain_head_node(syntax, selection, position);
    }
}

/*
    Machines join the same rewrite, open templates included. A signature
    `value: u64::AtMost<N>`, a local of that type, or a `requires Length ==
    u64::AtMost<Capacity>` equation is the constrained `u64 in AtMost<..>`
    spelling. Rewriting the template once means every specialization copies
    the canonical shape instead of a head no later stage reads as a domain.
    generics.md, "Structural type equations and inference".
*/
pub(crate) fn normalize_machine_domain_heads(
    syntax: &mut SyntaxTrees,
    selection: &declaration_selection::ConstantSelection,
) {
    fn type_expressions(
        syntax: &SyntaxTrees,
        expression: syntax_trees::expression::ExpressionHandle,
        positions: &mut Vec<TypeReferenceHandle>,
    ) {
        match syntax.expressions.expression(expression) {
            ExpressionNode::TypeExpression(reference) => positions.push(*reference),
            ExpressionNode::Binary(binary) => {
                type_expressions(syntax, binary.left, positions);
                type_expressions(syntax, binary.right, positions);
            }
            ExpressionNode::Unary(unary) => type_expressions(syntax, unary.operand, positions),
            _ => {}
        }
    }
    let mut positions = Vec::new();
    let mut pending = syntax.root_item_handles().to_vec();
    while let Some(declaration) = pending.pop() {
        let Item::Machine(machine) = syntax.root_item(declaration) else {
            continue;
        };
        pending.extend(
            (0..machine.nested_machines.count())
                .map(|offset| machine.nested_machines.handle_at(offset)),
        );
        for state in syntax.items.state_handles(machine.states) {
            let state = syntax.items.state(*state);
            positions.push(state.return_type);
            for parameter in syntax.items.state_parameters(state.parameters) {
                positions.push(syntax.items.state_parameter(*parameter).type_reference);
            }
            for statement in syntax.items.statements(state.statements) {
                positions.extend(super::statement_type_inputs(syntax, *statement));
            }
        }
        for fact in syntax.items.requirement_facts(machine.contracts) {
            if let syntax_trees::item::ProofFact::Expression(expression) = fact {
                type_expressions(syntax, expression, &mut positions);
            }
        }
    }
    for position in positions {
        if position.is_valid() {
            normalize_domain_head_node(syntax, Some(selection), position);
        }
    }
}

fn normalize_domain_head_node(
    syntax: &mut SyntaxTrees,
    selection: Option<&declaration_selection::ConstantSelection>,
    mut handle: TypeReferenceHandle,
) {
    loop {
        enum Action {
            Generic {
                rewrite: Option<(Identifier, HandleSpan<TypeReferenceHandle>, DomainCarrier)>,
                nested: Vec<TypeReferenceHandle>,
            },
            Constrained {
                base_type: TypeReferenceHandle,
                domain_arguments: Vec<TypeReferenceHandle>,
            },
            Done,
        }
        let action = match syntax.type_references.type_reference(handle) {
            TypeReferenceNode::Reference { referee, .. } => {
                handle = *referee;
                continue;
            }
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => {
                handle = *element_type;
                continue;
            }
            TypeReferenceNode::Generic {
                base_name,
                lifetime_arguments,
                arguments,
            } => {
                let nested = if arguments.is_empty() {
                    Vec::new()
                } else {
                    syntax_type_references(syntax)
                        .type_reference_handles(*arguments)
                        .to_vec()
                };
                let rewrite = if lifetime_arguments.is_empty()
                    && selected_data_item(syntax, selection, base_name).is_none()
                {
                    domain_application_head(syntax, selection, base_name).map(|head| {
                        let name = Identifier::new(
                            head.declared_name.as_str(syntax),
                            base_name.source_span(),
                        );
                        (name, *arguments, head.carrier)
                    })
                } else {
                    None
                };
                Action::Generic { rewrite, nested }
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                if constraints.is_empty() {
                    handle = *base_type;
                    continue;
                }
                let mut domain_arguments = Vec::new();
                for constraint in syntax.type_references.constraints(*constraints) {
                    if let TypeConstraintNode::Domain(domain) = constraint
                        && !domain.arguments.is_empty()
                    {
                        domain_arguments.extend_from_slice(
                            syntax_type_references(syntax).type_reference_handles(domain.arguments),
                        );
                    }
                }
                if domain_arguments.is_empty() {
                    handle = *base_type;
                    continue;
                }
                Action::Constrained {
                    base_type: *base_type,
                    domain_arguments,
                }
            }
            _ => Action::Done,
        };
        match action {
            Action::Generic { rewrite, nested } => {
                if let Some((name, arguments, carrier)) = rewrite {
                    let constraints =
                        syntax
                            .type_references
                            .insert_constraints([TypeConstraintNode::Domain(DomainConstraint {
                                name,
                                arguments,
                            })]);
                    let base_type = carrier.materialize(syntax);
                    syntax.type_references.replace_type_reference(
                        handle,
                        TypeReferenceNode::Constrained {
                            base_type,
                            constraints,
                        },
                    );
                }
                for nested in nested {
                    normalize_domain_head_node(syntax, selection, nested);
                }
                return;
            }
            Action::Constrained {
                base_type,
                domain_arguments,
            } => {
                normalize_domain_head_node(syntax, selection, base_type);
                for argument in domain_arguments {
                    normalize_domain_head_node(syntax, selection, argument);
                }
                return;
            }
            Action::Done => return,
        }
    }
}
