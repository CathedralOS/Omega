/*
    Decompose declared type constructors without observing runtime contents.

    Element positions bind types and length positions bind integer constants.
    Nominal const positions additionally preserve Boolean identity and kind.
    Arrays, slices, references and nominal applications share recursion;
    references compare exact access, not borrow compatibility. A selected
    callable may introduce fresh invocation regions; its declared telescope
    gives those tags binder role. Captured actual regions still require lexical
    custody, never matching names or region-erased type identity.
    `applications` selects the
    exact declaration and parameter kinds of each nominal head. Closed leaves
    use the existing identity owner. This is not an arithmetic solver or a new
    source of array-length evaluation.
    Actual array geometry uses the same closed-extent reader as instance
    identity and diagnostic names. Actual names belong to their authored scope,
    not the template's binder roster. Keep those authored nodes intact: later
    resolution and typing retain their selection and constant-origin custody.
*/

use super::{Binding, Solver, collect_expression_binder_mentions};
use crate::declarations::generic_data::{
    ClosedArgumentIdentity, closed_argument_identity, closed_fixed_array_length,
};
use crate::tables::syntax_items;
use crate::tables::syntax_type_references;
use bignum::BigInt;
use diagnostics::Diagnostic;
use source_text::SourceSpan;
use symbols::BuiltinTypeAtom;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::JoinedSyntaxPath;
use syntax_trees::item::TypeParameterKind;
use syntax_trees::types::{
    FixedArrayLength, TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode,
};

mod applications;

// Constructor identity alone can refute a branch before its index arguments
// are known. Matching the arguments still belongs to the ordinary matcher.
#[derive(PartialEq, Eq)]
enum ConstructorHead {
    Application(applications::Constructor),
    Unbounded,
    Qualified,
    Reference(language_core::ReferenceAccess),
    Array,
    Slice,
    Closed(ClosedArgumentIdentity),
}

pub(super) fn collect_binder_mentions(
    syntax: &SyntaxTrees,
    reference: TypeReferenceHandle,
    parameters: &[String],
    mentions: &mut Vec<usize>,
) {
    let mut name_mention = |name: &str| {
        if let Some(position) = parameters.iter().position(|parameter| parameter == name) {
            mentions.push(position);
        }
    };
    match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Named(name) => name_mention(name.as_str(syntax)),
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            match length {
                FixedArrayLength::ConstParameter(name) | FixedArrayLength::ConstCall(name) => {
                    name_mention(name.as_str(syntax));
                }
                FixedArrayLength::Expression(reference) => {
                    collect_binder_mentions(syntax, *reference, parameters, mentions);
                }
                FixedArrayLength::Literal(_) => {}
            }
            collect_binder_mentions(syntax, *element_type, parameters, mentions);
        }
        TypeReferenceNode::Reference {
            referee, lifetime, ..
        } => {
            if let Some(lifetime) = lifetime {
                name_mention(lifetime.as_str(syntax));
            }
            collect_binder_mentions(syntax, *referee, parameters, mentions);
        }
        TypeReferenceNode::Slice { element_type } => {
            collect_binder_mentions(syntax, *element_type, parameters, mentions);
        }
        TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } => {
            name_mention(base_name.as_str(syntax));
            for argument in syntax.type_references.type_reference_handles(*arguments) {
                collect_binder_mentions(syntax, *argument, parameters, mentions);
            }
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            collect_binder_mentions(syntax, *base_type, parameters, mentions);
            for constraint in syntax.type_references.constraints(*constraints) {
                match constraint {
                    TypeConstraintNode::Domain(domain) => {
                        if let Some(position) = parameters
                            .iter()
                            .position(|name| name == domain.name.as_str(syntax))
                        {
                            mentions.push(position);
                        }
                        for argument in
                            syntax_type_references(syntax).type_reference_handles(domain.arguments)
                        {
                            collect_binder_mentions(syntax, *argument, parameters, mentions);
                        }
                    }
                    TypeConstraintNode::Named(name) => {
                        if let Some(position) = parameters
                            .iter()
                            .position(|parameter| parameter == name.as_str(syntax))
                        {
                            mentions.push(position);
                        }
                    }
                    TypeConstraintNode::ArithmeticDomain(_) => {}
                }
            }
        }
        TypeReferenceNode::ConstExpression(expression) => {
            collect_expression_binder_mentions(syntax, *expression, parameters, mentions);
        }
        TypeReferenceNode::ConstructorCarrier(selection)
        | TypeReferenceNode::StaticSelection(selection) => {
            super::collect_static_argument_binder_mentions(syntax, selection, parameters, mentions);
        }
        TypeReferenceNode::Callable { signature } => {
            // A callable can mention an enclosing constructor in both its
            // types and its contract, but its own binders shadow that input.
            // Filter the original positions so hiding one name never
            // renumbers another constructor argument.
            let inputs = crate::declarations::callable_signatures::SignatureInputs::of(
                syntax,
                syntax.items.state_signature(*signature),
            );
            let mut nested = Vec::new();
            for (scope, reference) in &inputs.types {
                nested.clear();
                collect_binder_mentions(syntax, *reference, parameters, &mut nested);
                mentions.extend(
                    nested
                        .iter()
                        .copied()
                        .filter(|index| !inputs.hides_type(*scope, &parameters[*index])),
                );
            }
            for (scope, expression) in &inputs.expressions {
                nested.clear();
                collect_expression_binder_mentions(syntax, *expression, parameters, &mut nested);
                mentions.extend(
                    nested
                        .iter()
                        .copied()
                        .filter(|index| !inputs.hides_value(*scope, &parameters[*index])),
                );
            }
        }
        TypeReferenceNode::SomeOpening(_) | TypeReferenceNode::Unit => {}
    }
}

fn has_binder_mention(
    syntax: &SyntaxTrees,
    reference: TypeReferenceHandle,
    parameters: &[String],
) -> bool {
    let has_name = |name: &str| parameters.iter().any(|parameter| parameter == name);
    match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Named(name) => has_name(name.as_str(syntax)),
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            let length_mentions = match length {
                FixedArrayLength::ConstParameter(name) | FixedArrayLength::ConstCall(name) => {
                    has_name(name.as_str(syntax))
                }
                FixedArrayLength::Expression(reference) => {
                    has_binder_mention(syntax, *reference, parameters)
                }
                FixedArrayLength::Literal(_) => false,
            };
            length_mentions || has_binder_mention(syntax, *element_type, parameters)
        }
        TypeReferenceNode::Reference {
            referee, lifetime, ..
        } => {
            lifetime
                .as_ref()
                .is_some_and(|lifetime| has_name(lifetime.as_str(syntax)))
                || has_binder_mention(syntax, *referee, parameters)
        }
        TypeReferenceNode::Slice { element_type } => {
            has_binder_mention(syntax, *element_type, parameters)
        }
        TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } => {
            has_name(base_name.as_str(syntax))
                || syntax
                    .type_references
                    .type_reference_handles(*arguments)
                    .iter()
                    .any(|argument| has_binder_mention(syntax, *argument, parameters))
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            has_binder_mention(syntax, *base_type, parameters)
                || syntax
                    .type_references
                    .constraints(*constraints)
                    .iter()
                    .any(|constraint| match constraint {
                        TypeConstraintNode::Domain(domain) => {
                            has_name(domain.name.as_str(syntax))
                                || syntax_type_references(syntax)
                                    .type_reference_handles(domain.arguments)
                                    .iter()
                                    .any(|argument| {
                                        has_binder_mention(syntax, *argument, parameters)
                                    })
                        }
                        TypeConstraintNode::Named(name) => has_name(name.as_str(syntax)),
                        TypeConstraintNode::ArithmeticDomain(_) => false,
                    })
        }
        TypeReferenceNode::SomeOpening(_) | TypeReferenceNode::Unit => false,
        TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::Callable { .. } => {
            let mut mentions = Vec::new();
            collect_binder_mentions(syntax, reference, parameters, &mut mentions);
            !mentions.is_empty()
        }
    }
}

impl Solver<'_, '_> {
    /*
        Only the selected callable's own telescope introduces invocation variables.
        Data applications supply their regions explicitly; captured tags and named
        actuals remain subject to lexical identity rather than spelling equality.
    */
    fn require_invocation_lifetime(
        &self,
        lifetime: &syntax_trees::identifier::Identifier,
        span: SourceSpan,
    ) -> Result<(), Diagnostic> {
        if self
            .base_info
            .invocation_lifetimes
            .iter()
            .any(|parameter| parameter.as_str(self.syntax) == lifetime.as_str(self.syntax))
        {
            Ok(())
        } else {
            Err(self.type_structure_error(
                "reference region is not a declared invocation lifetime",
                span,
            ))
        }
    }

    /*
        Materialize only the type grammar retained in an ambiguous expression
        operand. Classification already established the opposite type binder;
        every resulting node rejoins the same constructor matcher below.
    */
    pub(super) fn type_operand_reference(
        &mut self,
        expression: syntax_trees::expression::ExpressionHandle,
        span: SourceSpan,
    ) -> Result<TypeReferenceHandle, Diagnostic> {
        use syntax_trees::expression::ExpressionNode;
        use syntax_trees::identifier::Identifier;
        enum Action {
            TypeExpression(TypeReferenceHandle),
            Name(arena::HandleSpan<Identifier>),
            Borrow(
                syntax_trees::expression::ExpressionHandle,
                language_core::ReferenceAccess,
            ),
            ArrayLiteral(arena::HandleSpan<syntax_trees::expression::ExpressionHandle>),
            Other,
        }
        let action = match self.syntax.expressions.expression(expression) {
            ExpressionNode::TypeExpression(reference) => Action::TypeExpression(*reference),
            ExpressionNode::Name {
                members: path,
                application: None,
            } => Action::Name(*path),
            ExpressionNode::Borrow(borrow) => Action::Borrow(borrow.target, borrow.access),
            ExpressionNode::ArrayLiteral(elements) => Action::ArrayLiteral(*elements),
            _ => Action::Other,
        };
        match action {
            Action::TypeExpression(reference) => Ok(reference),
            Action::Name(path) => {
                let parts = self.syntax.expressions.identifier_path_members(path);
                let Some(first) = parts.first() else {
                    return Err(self.type_structure_error("lost its element type name", span));
                };
                let mut name_span = first.source_span();
                if let Some(last) = parts.last() {
                    name_span.span.end = last.source_span().span.end;
                }
                let name = Identifier::new(parts.joined_path_in(self.syntax), name_span);
                Ok(self
                    .syntax
                    .type_references
                    .insert(TypeReferenceNode::Named(name)))
            }
            Action::Borrow(target, access) => {
                let referee = self.type_operand_reference(target, span)?;
                Ok(self
                    .syntax
                    .type_references
                    .insert_reference(referee, access))
            }
            Action::ArrayLiteral(elements) => {
                let [element] = self.syntax.expressions.expression_handles(elements) else {
                    return Err(
                        self.type_structure_error("requires exactly one slice element type", span)
                    );
                };
                let element_type = self.type_operand_reference(*element, span)?;
                Ok(self
                    .syntax
                    .type_references
                    .insert(TypeReferenceNode::Slice { element_type }))
            }
            Action::Other => Err(self.type_structure_error(
                "cannot use a value as a reference or slice element type",
                span,
            )),
        }
    }

    fn parameter_position(&self, name: &str) -> Option<(usize, bool)> {
        syntax_items(self.syntax)
            .type_parameters(self.base_info.parameters)
            .iter()
            .enumerate()
            .find(|(_, parameter)| parameter.name.as_str(self.syntax) == name)
            .map(|(position, parameter)| {
                (position, matches!(parameter.kind, TypeParameterKind::Type))
            })
    }

    fn type_structure_error(&self, reason: &str, span: SourceSpan) -> Diagnostic {
        self.reject(format!("requires type equation {reason}"))
            .with_source_span(span)
    }

    fn constructor_head(
        &mut self,
        reference: TypeReferenceHandle,
        span: SourceSpan,
    ) -> Result<Option<ConstructorHead>, Diagnostic> {
        let head = match self.syntax.type_references.type_reference(reference) {
            TypeReferenceNode::Generic { .. } => {
                let application = self.application(reference, false, span)?;
                if application.is_domain() {
                    ConstructorHead::Qualified
                } else {
                    ConstructorHead::Application(application.constructor)
                }
            }
            TypeReferenceNode::Constrained { .. } => ConstructorHead::Qualified,
            TypeReferenceNode::Named(name)
                if self
                    .selection
                    .and_then(|selection| selection.integer_family(self.syntax, name))
                    .is_some() =>
            {
                ConstructorHead::Unbounded
            }
            TypeReferenceNode::FixedArray { .. } => ConstructorHead::Array,
            TypeReferenceNode::Slice { .. } => ConstructorHead::Slice,
            TypeReferenceNode::Reference { access, .. } => ConstructorHead::Reference(*access),
            _ => match closed_argument_identity(self.syntax, self.selection, reference, false) {
                Some(ClosedArgumentIdentity::Builtin(BuiltinTypeAtom::Integer(integer))) => {
                    ConstructorHead::Application(applications::Constructor::Integer(integer.sign()))
                }
                Some(
                    ClosedArgumentIdentity::Instance(declaration, _)
                    | ClosedArgumentIdentity::Nominal(declaration),
                ) => ConstructorHead::Application(applications::Constructor::Declared(declaration)),
                Some(ClosedArgumentIdentity::Array(..)) => ConstructorHead::Array,
                Some(ClosedArgumentIdentity::Slice(_)) => ConstructorHead::Slice,
                Some(ClosedArgumentIdentity::Reference(access, _)) => {
                    ConstructorHead::Reference(access)
                }
                Some(ClosedArgumentIdentity::Constrained(..)) => ConstructorHead::Qualified,
                Some(identity) => ConstructorHead::Closed(identity),
                None => return Ok(None),
            },
        };
        Ok(Some(head))
    }

    pub(in crate::declarations::type_equations) fn distinct_constructors(
        &mut self,
        actual: TypeReferenceHandle,
        pattern: TypeReferenceHandle,
        span: SourceSpan,
    ) -> Result<bool, Diagnostic> {
        Ok(
            matches!((self.constructor_head(actual, span)?, self.constructor_head(pattern, span)?),
            (Some(actual_head), Some(pattern_head)) if actual_head != pattern_head),
        )
    }

    pub(super) fn match_type_structure(
        &mut self,
        pattern: TypeReferenceHandle,
        actual: TypeReferenceHandle,
        span: SourceSpan,
    ) -> Result<(), Diagnostic> {
        enum PatternKind {
            Reference {
                referee: TypeReferenceHandle,
                access: language_core::ReferenceAccess,
            },
            Slice(TypeReferenceHandle),
            Named(Option<(usize, bool)>),
            FixedArray {
                element_type: TypeReferenceHandle,
            },
            Application,
            Other,
        }
        let kind = match self.syntax.type_references.type_reference(pattern) {
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } => {
                if let Some(lifetime) = lifetime {
                    self.require_invocation_lifetime(lifetime, span)?;
                }
                PatternKind::Reference {
                    referee: *referee,
                    access: *access,
                }
            }
            TypeReferenceNode::Slice { element_type } => PatternKind::Slice(*element_type),
            TypeReferenceNode::Named(name) => {
                PatternKind::Named(self.parameter_position(name.as_str(self.syntax)))
            }
            TypeReferenceNode::FixedArray { element_type, .. } => PatternKind::FixedArray {
                element_type: *element_type,
            },
            TypeReferenceNode::Generic { .. } => PatternKind::Application,
            TypeReferenceNode::Constrained { constraints, .. }
                if matches!(
                    self.syntax.type_references.constraints(*constraints),
                    [TypeConstraintNode::Domain(_)]
                ) =>
            {
                PatternKind::Application
            }
            _ => PatternKind::Other,
        };
        match kind {
            PatternKind::Reference { referee, access } => {
                let TypeReferenceNode::Reference {
                    referee: actual_referee,
                    access: actual_access,
                    lifetime: None,
                } = self.syntax.type_references.type_reference(actual)
                else {
                    return Err(self.type_structure_error(
                        "requires the same reference constructor with an elided actual region",
                        span,
                    ));
                };
                let (actual_referee, actual_access) = (*actual_referee, *actual_access);
                if access != actual_access {
                    return Err(self.type_structure_error("has conflicting reference access", span));
                }
                self.match_type_structure(referee, actual_referee, span)
            }
            PatternKind::Slice(element_type) => {
                let TypeReferenceNode::Slice {
                    element_type: actual_element,
                } = self.syntax.type_references.type_reference(actual)
                else {
                    return Err(
                        self.type_structure_error("requires the same slice constructor", span)
                    );
                };
                let actual_element = *actual_element;
                self.match_type_structure(element_type, actual_element, span)
            }
            PatternKind::Named(Some((position, is_type))) => {
                if !is_type {
                    return Err(self.type_structure_error(
                        "mixes type and value kinds in an element position",
                        span,
                    ));
                }
                let expected = match &self.bindings[position] {
                    None => {
                        self.require_lifetime_free_argument(actual, span)?;
                        if closed_argument_identity(self.syntax, self.selection, actual, false)
                            .is_none()
                        {
                            return Err(
                                self.type_structure_error("requires a closed element type", span)
                            );
                        }
                        self.bindings[position] = Some(Binding::Type(actual));
                        return Ok(());
                    }
                    Some(Binding::Type(reference)) => *reference,
                    Some(Binding::NamedType(name)) => {
                        let name = name.clone();
                        self.syntax
                            .type_references
                            .insert(TypeReferenceNode::Named(name))
                    }
                    Some(Binding::Integer(_) | Binding::Boolean(_) | Binding::Constant(_)) => {
                        return Err(self.type_structure_error(
                            "mixes type and value kinds in an element position",
                            span,
                        ));
                    }
                };
                self.require_equal_type_structure(expected, actual, span)
            }
            PatternKind::Named(None) => self.require_equal_type_structure(pattern, actual, span),
            PatternKind::FixedArray { element_type } => {
                let (actual_element, actual_length) = match self
                    .syntax
                    .type_references
                    .type_reference(actual)
                {
                    TypeReferenceNode::FixedArray {
                        element_type: actual_element,
                        length: actual_length,
                    } => {
                        let actual_length = closed_fixed_array_length(
                            self.syntax,
                            actual_length,
                            &crate::declarations::declaration_selection::GenericApplicationSubstitution::new(),
                            self.selection,
                        )
                        .map_err(|reason| self.type_structure_error(&reason, span))?;
                        (*actual_element, actual_length)
                    }
                    _ => {
                        return Err(self.type_structure_error(
                            "requires the same fixed-array constructor",
                            span,
                        ));
                    }
                };
                self.match_type_structure(element_type, actual_element, span)?;
                let length = match self.syntax.type_references.type_reference(pattern) {
                    TypeReferenceNode::FixedArray { length, .. } => length,
                    _ => unreachable!("pattern fixed array remained valid"),
                };
                if let FixedArrayLength::ConstParameter(name) = length
                    && let Some((position, is_type)) =
                        self.parameter_position(name.as_str(self.syntax))
                {
                    if is_type || self.base_info.const_parameter_types[position].is_none() {
                        return Err(self.type_structure_error(
                            "mixes type and value kinds in an array length",
                            span,
                        ));
                    }
                    return self.bind_integer(
                        position,
                        BigInt::from_u64(actual_length as u64),
                        span,
                    );
                }
                let expected = self.closed_array_length(length, span)?.ok_or_else(|| {
                    self.type_structure_error("requires an explicit array length", span)
                })?;
                if actual_length != expected {
                    return Err(
                        self.type_structure_error("has conflicting fixed-array lengths", span)
                    );
                }
                Ok(())
            }
            PatternKind::Application => self.match_application(pattern, actual, span),
            PatternKind::Other => {
                self.require_closed_pattern(pattern, span)?;
                self.require_equal_type_structure(pattern, actual, span)
            }
        }
    }

    /*
        A global declaration with a matching spelling cannot close a reference
        to this template's binder. Only the constructors decomposed above may
        recover binders; unsupported open leaves must not fall through to the
        canonical identity owner as if they were already closed arguments.
    */
    fn require_closed_pattern(
        &self,
        pattern: TypeReferenceHandle,
        span: SourceSpan,
    ) -> Result<(), Diagnostic> {
        if has_binder_mention(self.syntax, pattern, self.base_info.parameter_names) {
            return Err(self.type_structure_error(
                "cannot decide an open or unsupported element type; supply explicit arguments",
                span,
            ));
        }
        Ok(())
    }

    pub(super) fn require_equal_type_structure(
        &mut self,
        expected: TypeReferenceHandle,
        actual: TypeReferenceHandle,
        span: SourceSpan,
    ) -> Result<(), Diagnostic> {
        self.require_lifetime_free_argument(expected, span)?;
        self.require_lifetime_free_argument(actual, span)?;
        match (
            closed_argument_identity(self.syntax, self.selection, expected, false),
            closed_argument_identity(self.syntax, self.selection, actual, false),
        ) {
            (Some(expected), Some(actual)) if expected == actual => Ok(()),
            (Some(_), Some(_)) => {
                Err(self.type_structure_error("has conflicting element types", span))
            }
            _ if self.application_shape(expected) || self.application_shape(actual) => {
                self.require_equal_application_structure(expected, actual, span)
            }
            _ => Err(self.type_structure_error(
                "cannot decide an open or unsupported element type; supply explicit arguments",
                span,
            )),
        }
    }

    /*
        The shapes the constructor matcher can decompose without a closed
        identity: a generic application, or a carrier carrying one declared
        domain constraint.
    */
    fn application_shape(&self, reference: TypeReferenceHandle) -> bool {
        match self.syntax.type_references.type_reference(reference) {
            TypeReferenceNode::Generic { .. } => true,
            TypeReferenceNode::Constrained { constraints, .. } => matches!(
                self.syntax.type_references.constraints(*constraints),
                [TypeConstraintNode::Domain(_)]
            ),
            _ => false,
        }
    }

    pub(super) fn construct_type_structure(
        &mut self,
        pattern: TypeReferenceHandle,
        span: SourceSpan,
    ) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
        enum ConstructKind {
            Reference {
                referee: TypeReferenceHandle,
                access: language_core::ReferenceAccess,
                lifetime: Option<syntax_trees::identifier::Identifier>,
            },
            Slice(TypeReferenceHandle),
            NamedParam(usize, bool),
            FixedArray(TypeReferenceHandle),
            Application,
            Closed,
        }
        let kind = match self.syntax.type_references.type_reference(pattern) {
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } => {
                if let Some(lifetime) = lifetime {
                    self.require_invocation_lifetime(lifetime, span)?;
                }
                ConstructKind::Reference {
                    referee: *referee,
                    access: *access,
                    lifetime: lifetime.clone(),
                }
            }
            TypeReferenceNode::Slice { element_type } => ConstructKind::Slice(*element_type),
            TypeReferenceNode::Named(name) => {
                match self.parameter_position(name.as_str(self.syntax)) {
                    Some((position, is_type)) => ConstructKind::NamedParam(position, is_type),
                    None => ConstructKind::Closed,
                }
            }
            TypeReferenceNode::FixedArray { element_type, .. } => {
                ConstructKind::FixedArray(*element_type)
            }
            TypeReferenceNode::Generic { .. } => ConstructKind::Application,
            TypeReferenceNode::Constrained { constraints, .. }
                if matches!(
                    self.syntax.type_references.constraints(*constraints),
                    [TypeConstraintNode::Domain(_)]
                ) =>
            {
                ConstructKind::Application
            }
            _ => ConstructKind::Closed,
        };
        match kind {
            ConstructKind::Reference {
                referee,
                access,
                lifetime,
            } => {
                let Some(referee) = self.construct_type_structure(referee, span)? else {
                    return Ok(None);
                };
                return Ok(Some(self.syntax.type_references.insert(
                    TypeReferenceNode::Reference {
                        referee,
                        access,
                        lifetime,
                    },
                )));
            }
            ConstructKind::Slice(element_type) => {
                let Some(element_type) = self.construct_type_structure(element_type, span)? else {
                    return Ok(None);
                };
                return Ok(Some(
                    self.syntax
                        .type_references
                        .insert(TypeReferenceNode::Slice { element_type }),
                ));
            }
            ConstructKind::NamedParam(position, is_type) => {
                if !is_type {
                    return Err(self.type_structure_error(
                        "mixes type and value kinds in an element position",
                        span,
                    ));
                }
                return match &self.bindings[position] {
                    None => Ok(None),
                    Some(Binding::Type(reference)) => {
                        let reference = *reference;
                        self.require_lifetime_free_argument(reference, span)?;
                        Ok(Some(reference))
                    }
                    Some(Binding::NamedType(name)) => {
                        let name = name.clone();
                        Ok(Some(
                            self.syntax
                                .type_references
                                .insert(TypeReferenceNode::Named(name)),
                        ))
                    }
                    Some(Binding::Integer(_) | Binding::Boolean(_) | Binding::Constant(_)) => {
                        Err(self.type_structure_error(
                            "mixes type and value kinds in an element position",
                            span,
                        ))
                    }
                };
            }
            ConstructKind::FixedArray(element_type) => {
                let Some(element_type) = self.construct_type_structure(element_type, span)? else {
                    return Ok(None);
                };
                let length = match self.syntax.type_references.type_reference(pattern) {
                    TypeReferenceNode::FixedArray { length, .. } => length,
                    _ => unreachable!("pattern fixed array remained valid"),
                };
                let Some(length) = self.closed_array_length(length, span)? else {
                    return Ok(None);
                };
                return Ok(Some(self.syntax.type_references.insert(
                    TypeReferenceNode::FixedArray {
                        element_type,
                        length: FixedArrayLength::Literal(length),
                    },
                )));
            }
            ConstructKind::Application => {
                return self.construct_application(pattern, span);
            }
            ConstructKind::Closed => {}
        }
        self.require_closed_pattern(pattern, span)?;
        self.require_lifetime_free_argument(pattern, span)?;
        if closed_argument_identity(self.syntax, self.selection, pattern, false).is_none() {
            return Err(self.type_structure_error(
                "cannot construct an open or unsupported element type; supply explicit arguments",
                span,
            ));
        }
        Ok(Some(pattern))
    }

    fn closed_array_length(
        &self,
        length: &FixedArrayLength,
        span: SourceSpan,
    ) -> Result<Option<usize>, Diagnostic> {
        let integer = match length {
            FixedArrayLength::Literal(length) => return Ok(Some(*length)),
            FixedArrayLength::ConstCall(_) | FixedArrayLength::Expression(_) => {
                return Err(self.type_structure_error(
                    "requires an array length normalized by constant evaluation",
                    span,
                ));
            }
            FixedArrayLength::ConstParameter(name) => {
                if let Some((position, is_type)) = self.parameter_position(name.as_str(self.syntax))
                {
                    if is_type || self.base_info.const_parameter_types[position].is_none() {
                        return Err(self.type_structure_error(
                            "mixes type and value kinds in an array length",
                            span,
                        ));
                    }
                    match &self.bindings[position] {
                        None => return Ok(None),
                        Some(Binding::Integer(value)) => value,
                        Some(_) => {
                            return Err(self.type_structure_error(
                                "requires an integer const array length",
                                span,
                            ));
                        }
                    }
                } else if let Some(selection) = self.selection {
                    return selection
                        .selected_array_length(name.source_span())
                        .map(Some)
                        .map_err(|reason| self.type_structure_error(&reason, name.source_span()));
                } else {
                    return Err(self.type_structure_error("requires a closed array length", span));
                }
            }
        };
        integer
            .to_u64()
            .and_then(|value| usize::try_from(value).ok())
            .map(Some)
            .ok_or_else(|| {
                self.type_structure_error("has an array length outside the supported extent", span)
            })
    }
}
