use super::{Diagnostic, resolved};
use arena::{Handle, HandleSpan};
use resolved::name::DiagnosticName;
use resolved::types::{FixedArrayLength, TypeConstraint, TypeReference};
use symbols::{SymbolHandle, SymbolKind};

pub(crate) fn validate_computed_arguments(
    source: &resolved::SymbolResolvedTrees,
) -> Result<(), Diagnostic> {
    if source.tables.types.generic_application_origins.is_empty()
        || (!source
            .tables
            .bodies
            .expressions
            .iter_expressions()
            .any(|(expression, _)| {
                source
                    .tables
                    .bodies
                    .expressions
                    .materialization_source(expression)
                    .is_valid()
            }))
    {
        return Ok(());
    }
    let mut origins = Vec::new();
    let mut malformed_origin = false;
    for (_, origin) in source.tables.types.generic_application_origins.iter() {
        let references = &source.tables.declarations.child_type_references;
        if !references.is_valid(origin.instance) || !references.is_valid(origin.application) {
            malformed_origin = true;
            break;
        }
        let instance = source
            .tables
            .declarations
            .child_type_references
            .get(origin.instance);
        let (name, symbol) = match instance {
            TypeReference::Named { name, symbol, .. } => (name, *symbol),
            TypeReference::Generic(value) => (&value.base_name, value.base_symbol),
            _ => {
                malformed_origin = true;
                break;
            }
        };
        origins.push((name, symbol, origin));
    }
    if origins.is_empty() && malformed_origin {
        if let Some((_, origin)) = source
            .tables
            .types
            .generic_application_origins
            .iter()
            .next()
        {
            match source.child_type_reference(origin.instance) {
                TypeReference::Named { name, .. } => return Err(mismatch(name)),
                TypeReference::Generic(value) => return Err(mismatch(&value.base_name)),
                _ => {}
            }
        }
        return Err(
            Diagnostic::error("generated instance lost its retained type")
                .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect),
        );
    }
    let unique_definition = |name: &DiagnosticName, symbol: SymbolHandle| {
        let Some((position, duplicate)) = source.data_definitions.symbol_position(symbol) else {
            return Err(mismatch(name));
        };
        if duplicate {
            return Err(mismatch(name));
        }
        Ok(&source.data_definitions[position as usize])
    };
    if let [(name, symbol, origin)] = origins.as_slice() {
        let definition = unique_definition(name, *symbol)?;
        let _ = validate_origin(
            source,
            EqualityPhase::Completed,
            name,
            origin,
            definition,
            None,
        )?;
        if malformed_origin {
            return Err(mismatch(name));
        }
        return Ok(());
    }
    let mut uses = origins.iter().collect::<Vec<_>>();
    if uses.len() > 1 && !uses.is_sorted_by_key(|(name, symbol, _)| use_key(name, *symbol)) {
        uses.sort_by_key(|(name, symbol, _)| use_key(name, *symbol));
    }
    for (name, symbol, origin) in &origins {
        let target_key = use_key(name, *symbol);
        let first = uses.partition_point(|(other_name, other_symbol, _)| {
            use_key(other_name, *other_symbol) < target_key
        });
        if !std::ptr::eq(uses[first].2, *origin) {
            continue;
        }
        let definition = unique_definition(name, *symbol)?;
        let mut previous = None;
        for (_, _, member) in uses[first..]
            .iter()
            .take_while(|(other_name, other_symbol, _)| {
                use_key(other_name, *other_symbol) == target_key
            })
        {
            previous = Some(validate_origin(
                source,
                EqualityPhase::Completed,
                name,
                member,
                definition,
                previous,
            )?);
        }
        if malformed_origin {
            return Err(mismatch(name));
        }
    }
    Ok(())
}

fn symbol_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

fn use_key(name: &DiagnosticName, symbol: SymbolHandle) -> ((u32, u32), usize, usize, usize) {
    let span = name.source_span();
    (
        symbol_key(symbol),
        span.source_id.0,
        span.span.start,
        span.span.end,
    )
}

#[derive(Clone, Default)]
pub(crate) struct GenericOriginIndex {
    entries: Vec<(
        SymbolHandle,
        Handle<resolved::types::GenericApplicationOrigin>,
    )>,
    malformed: bool,
}

impl GenericOriginIndex {
    pub(crate) fn build(source: &resolved::SymbolResolvedTrees) -> Self {
        let mut index = Self::default();
        let origins = &source.tables.types.generic_application_origins;
        let references = &source.tables.declarations.child_type_references;
        index.entries.reserve(origins.len());
        for (handle, origin) in origins.iter() {
            let instance_symbol = if references.is_valid(origin.instance)
                && references.is_valid(origin.application)
            {
                match references.get(origin.instance) {
                    TypeReference::Named { symbol, .. } => *symbol,
                    TypeReference::Generic(value) => value.base_symbol,
                    _ => {
                        index.malformed = true;
                        break;
                    }
                }
            } else {
                index.malformed = true;
                break;
            };
            index.entries.push((instance_symbol, handle));
        }
        if !index.malformed
            && index.entries.len() > 1
            && !index.entries.is_sorted_by_key(|(sym, _)| symbol_key(*sym))
        {
            // Stable sort preserves arena iteration order within each symbol's run.
            index.entries.sort_by_key(|(sym, _)| symbol_key(*sym));
        }
        index
    }

    fn handles_for(
        &self,
        symbol: SymbolHandle,
    ) -> &[(
        SymbolHandle,
        Handle<resolved::types::GenericApplicationOrigin>,
    )] {
        if self.entries.is_empty() {
            return &[];
        }
        let target = symbol_key(symbol);
        let start = self
            .entries
            .partition_point(|(sym, _)| symbol_key(*sym) < target);
        let rest = &self.entries[start..];
        let len = rest.iter().take_while(|(sym, _)| *sym == symbol).count();
        &rest[..len]
    }
}

pub(crate) fn application<'source>(
    source: &'source resolved::SymbolResolvedTrees,
    origins: Option<&GenericOriginIndex>,
    name: &DiagnosticName,
    symbol: SymbolHandle,
) -> Result<Option<&'source TypeReference>, Diagnostic> {
    let Some(index) = origins else {
        return application_scanned(source, name, symbol);
    };
    if index.malformed {
        return application_scanned(source, name, symbol);
    }
    let mut selected = None;
    let mut selected_definition = None;
    for &(_, handle) in index.handles_for(symbol) {
        let origin = source.tables.types.generic_application_origins.get(handle);
        let references = &source.tables.declarations.child_type_references;
        let instance = references.get(origin.instance);
        if !instance_identity_matches(instance, symbol, name)? {
            continue;
        }
        let definition = match selected_definition {
            Some(definition) => definition,
            None => {
                let Some((position, duplicate)) = source.data_definitions.symbol_position(symbol)
                else {
                    return Err(mismatch(name));
                };
                if duplicate {
                    return Err(mismatch(name));
                }
                &source.data_definitions[position as usize]
            }
        };
        selected = Some(validate_origin(
            source,
            EqualityPhase::Declaration,
            name,
            origin,
            definition,
            selected,
        )?);
        selected_definition = Some(definition);
    }
    if selected.is_none()
        && let Some((position, duplicate)) = source.data_definitions.symbol_position(symbol)
    {
        let has_generic_instance = if duplicate {
            source.data_definitions.iter().any(|definition| {
                definition.symbol == symbol && definition.generic_instance.is_some()
            })
        } else {
            source.data_definitions[position as usize]
                .generic_instance
                .is_some()
        };
        if has_generic_instance {
            return Err(mismatch(name));
        }
    }
    Ok(selected)
}

pub(crate) fn region_application<'source>(
    source: &'source resolved::SymbolResolvedTrees,
    origins: Option<&GenericOriginIndex>,
    name: &DiagnosticName,
    symbol: SymbolHandle,
    lifetimes: &[DiagnosticName],
) -> Result<Option<&'source TypeReference>, Diagnostic> {
    let Some(application) = application(source, origins, name, symbol)? else {
        return Ok(None);
    };
    let TypeReference::Generic(original) = application else {
        return Err(mismatch(name));
    };
    if original.base_symbol == symbol
        || original.lifetime_arguments.len() != lifetimes.len()
        || !original
            .lifetime_arguments
            .iter()
            .zip(lifetimes)
            .all(|(original, current)| original.as_str() == current.as_str())
    {
        return Err(mismatch(name));
    }
    Ok(Some(application))
}

fn application_scanned<'source>(
    source: &'source resolved::SymbolResolvedTrees,
    name: &DiagnosticName,
    symbol: SymbolHandle,
) -> Result<Option<&'source TypeReference>, Diagnostic> {
    let mut selected = None;
    let mut selected_definition = None;
    for (_, origin) in source.tables.types.generic_application_origins.iter() {
        let references = &source.tables.declarations.child_type_references;
        if !references.is_valid(origin.instance) || !references.is_valid(origin.application) {
            return Err(mismatch(name));
        }
        let instance = references.get(origin.instance);
        if !instance_identity_matches(instance, symbol, name)? {
            continue;
        }
        let definition = match selected_definition {
            Some(definition) => definition,
            None => {
                let Some((position, duplicate)) = source.data_definitions.symbol_position(symbol)
                else {
                    return Err(mismatch(name));
                };
                if duplicate {
                    return Err(mismatch(name));
                }
                &source.data_definitions[position as usize]
            }
        };
        selected = Some(validate_origin(
            source,
            EqualityPhase::Declaration,
            name,
            origin,
            definition,
            selected,
        )?);
        selected_definition = Some(definition);
    }
    if selected.is_none()
        && let Some((position, duplicate)) = source.data_definitions.symbol_position(symbol)
    {
        let has_generic_instance = if duplicate {
            source.data_definitions.iter().any(|definition| {
                definition.symbol == symbol && definition.generic_instance.is_some()
            })
        } else {
            source.data_definitions[position as usize]
                .generic_instance
                .is_some()
        };
        if has_generic_instance {
            return Err(mismatch(name));
        }
    }
    Ok(selected)
}

#[derive(Clone, Copy)]
enum EqualityPhase {
    Declaration,
    Completed,
}

fn validate_origin<'source>(
    source: &'source resolved::SymbolResolvedTrees,
    phase: EqualityPhase,
    name: &DiagnosticName,
    origin: &resolved::types::GenericApplicationOrigin,
    definition: &'source resolved::data::DataDefinition,
    selected: Option<&TypeReference>,
) -> Result<&'source TypeReference, Diagnostic> {
    let references = &source.tables.declarations.child_type_references;
    let lifetimes = match references.get(origin.instance) {
        TypeReference::Named { .. } => &[][..],
        TypeReference::Generic(value) => value.lifetime_arguments.as_slice(),
        _ => return Err(mismatch(name)),
    };
    let application = references.get(origin.application);
    let TypeReference::Generic(arguments) = application else {
        return Err(mismatch(name));
    };
    if lifetimes.len() != arguments.lifetime_arguments.len()
        || !lifetimes
            .iter()
            .zip(&arguments.lifetime_arguments)
            .all(|(left, right)| left.as_str() == right.as_str())
    {
        return Err(mismatch(name));
    }
    let Some(TypeReference::Generic(shared)) = &definition.generic_instance else {
        return Err(mismatch(name));
    };
    let mut equality = Equality {
        source,
        phase,
        active: Vec::new(),
        failure: None,
        canonical_lifetimes: &definition.lifetime_parameters,
        actual_lifetimes: &arguments.lifetime_arguments,
    };
    if source.symbols.get(arguments.base_symbol).kind != SymbolKind::Data
        || arguments.base_symbol != shared.base_symbol
        || !equality.arguments(arguments.arguments, shared.arguments)
    {
        return Err(equality.failure.take().unwrap_or_else(|| mismatch(name)));
    }
    if let Some(previous) = selected {
        let mut exact = Equality {
            source,
            phase,
            active: Vec::new(),
            failure: None,
            canonical_lifetimes: &[],
            actual_lifetimes: &[],
        };
        if !exact.reference(previous, application) {
            return Err(exact.failure.take().unwrap_or_else(|| mismatch(name)));
        }
    }
    Ok(application)
}

fn instance_identity_matches(
    instance: &TypeReference,
    symbol: SymbolHandle,
    name: &DiagnosticName,
) -> Result<bool, Diagnostic> {
    let (instance_symbol, instance_name) = match instance {
        TypeReference::Named { symbol, name, .. } => (*symbol, name),
        TypeReference::Generic(value) => (value.base_symbol, &value.base_name),
        _ => return Err(mismatch(name)),
    };
    Ok(instance_symbol == symbol && instance_name.source_span() == name.source_span())
}

fn mismatch(name: &DiagnosticName) -> Diagnostic {
    Diagnostic::error(
        "internal compiler error: generated generic application does not match its recorded origin",
    )
    .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
    .with_source_span(name.source_span())
}

struct Equality<'source> {
    source: &'source resolved::SymbolResolvedTrees,
    phase: EqualityPhase,
    active: Vec<(Handle<TypeReference>, Handle<TypeReference>)>,
    failure: Option<Diagnostic>,
    canonical_lifetimes: &'source [DiagnosticName],
    actual_lifetimes: &'source [DiagnosticName],
}

impl Equality<'_> {
    fn arguments(
        &mut self,
        left: HandleSpan<TypeReference>,
        right: HandleSpan<TypeReference>,
    ) -> bool {
        let arena = &self.source.tables.declarations.child_type_references;
        if left.count() != right.count()
            || arena.span(left).is_none()
            || arena.span(right).is_none()
        {
            return false;
        }
        (0..left.count()).all(|offset| self.child(left.handle_at(offset), right.handle_at(offset)))
    }

    fn child(&mut self, left: Handle<TypeReference>, right: Handle<TypeReference>) -> bool {
        let arena = &self.source.tables.declarations.child_type_references;
        if !arena.is_valid(left) || !arena.is_valid(right) || self.active.contains(&(left, right)) {
            return false;
        }
        self.active.push((left, right));
        let equal = self.reference(arena.get(left), arena.get(right));
        self.active.pop();
        equal
    }

    fn reference(&mut self, left: &TypeReference, right: &TypeReference) -> bool {
        match (left, right) {
            (TypeReference::AliasUse { expansion, .. }, right) => self.reference(expansion, right),
            (left, TypeReference::AliasUse { expansion, .. }) => self.reference(left, expansion),
            (
                TypeReference::Named {
                    symbol: left,
                    name: left_name,
                    ..
                },
                TypeReference::Named {
                    symbol: right,
                    name: right_name,
                    ..
                },
            ) => {
                if left.is_valid() || right.is_valid() {
                    return self.live(*left) && left == right;
                }
                use application_identity::const_value::CanonicalConstValue;
                if let (Some(left), Some(right)) = (
                    CanonicalConstValue::from_atom(left_name.as_str()),
                    CanonicalConstValue::from_atom(right_name.as_str()),
                ) {
                    return left == right;
                }
                match (
                    left_name.as_str().parse::<i128>(),
                    right_name.as_str().parse::<i128>(),
                ) {
                    (Ok(left), Ok(right)) => left == right,
                    _ => false,
                }
            }
            (TypeReference::Reference(left), TypeReference::Reference(right)) => {
                left.access == right.access
                    && match (&left.lifetime, &right.lifetime) {
                        (Some(left), Some(right)) => self.lifetime(left, right),
                        (None, None) => true,
                        _ => false,
                    }
                    && self.child(left.referee, right.referee)
            }
            (TypeReference::Slice(left), TypeReference::Slice(right)) => {
                self.child(left.element_type, right.element_type)
            }
            (TypeReference::FixedArray(left), TypeReference::FixedArray(right)) => {
                let length = match (&left.length, &right.length) {
                    (FixedArrayLength::Literal(left), FixedArrayLength::Literal(right)) => {
                        left == right
                    }
                    (
                        FixedArrayLength::ConstParameter { symbol: left, .. },
                        FixedArrayLength::ConstParameter { symbol: right, .. },
                    ) => self.live(*left) && left == right,
                    (FixedArrayLength::Expression(left), FixedArrayLength::Expression(right)) => {
                        self.child(*left, *right)
                    }
                    _ => false,
                };
                length && self.child(left.element_type, right.element_type)
            }
            (TypeReference::Generic(left), TypeReference::Generic(right)) => {
                self.live(left.base_symbol)
                    && left.base_symbol == right.base_symbol
                    && left.lifetime_arguments.len() == right.lifetime_arguments.len()
                    && left
                        .lifetime_arguments
                        .iter()
                        .zip(&right.lifetime_arguments)
                        .all(|(left, right)| self.lifetime(left, right))
                    && self.arguments(left.arguments, right.arguments)
            }
            (TypeReference::Constrained(left), TypeReference::Constrained(right)) => {
                let constraints = &self.source.tables.types.constraints;
                let (Some(first), Some(second)) = (
                    constraints.span(left.constraints),
                    constraints.span(right.constraints),
                ) else {
                    return false;
                };
                self.child(left.base_type, right.base_type)
                    && first.len() == second.len()
                    && first.iter().zip(second).all(|(first, second)| {
                        self.constraint(first, second, left.base_type, right.base_type)
                    })
            }
            (TypeReference::ConstExpression(left), TypeReference::ConstExpression(right)) => {
                if !left.expression.is_valid() || !right.expression.is_valid() {
                    return false;
                }
                if left == right {
                    return true;
                }
                let expressions = &self.source.tables.bodies.expressions;
                if !expressions
                    .materialization_source(left.expression)
                    .is_valid()
                    || !expressions
                        .materialization_source(right.expression)
                        .is_valid()
                {
                    return false;
                }
                matches!(self.phase, EqualityPhase::Declaration)
                    || self
                        .closed_materialized_value(left)
                        .is_some_and(|left| Some(left) == self.closed_materialized_value(right))
            }
            (TypeReference::Unit, TypeReference::Unit) => true,
            _ => false,
        }
    }

    fn constraint(
        &mut self,
        left: &TypeConstraint,
        right: &TypeConstraint,
        left_carrier: Handle<TypeReference>,
        right_carrier: Handle<TypeReference>,
    ) -> bool {
        match (left, right) {
            (TypeConstraint::ArithmeticDomain(left), TypeConstraint::ArithmeticDomain(right)) => {
                left == right
            }
            (TypeConstraint::Named(left), TypeConstraint::Named(right)) => self
                .domain(left, left_carrier)
                .is_some_and(|symbol| Some(symbol) == self.domain(right, right_carrier)),
            (TypeConstraint::Domain(left), TypeConstraint::Domain(right)) => {
                self.domain(&left.name, left_carrier)
                    .is_some_and(|symbol| Some(symbol) == self.domain(&right.name, right_carrier))
                    && self.arguments(left.arguments, right.arguments)
            }

            _ => false,
        }
    }

    fn closed_materialized_value(
        &mut self,
        source: &resolved::types::ConstExpressionTypeReference,
    ) -> Option<(String, String)> {
        let span = self
            .source
            .tables
            .bodies
            .expressions
            .source_span(source.expression);
        self.failure.get_or_insert_with(|| {
            crate::unavailable_judgment("closed const argument replay").with_source_span(span)
        });
        None
    }

    fn lifetime(&self, actual: &DiagnosticName, canonical: &DiagnosticName) -> bool {
        self.canonical_lifetimes
            .iter()
            .position(|parameter| parameter.as_str() == canonical.as_str())
            .and_then(|ordinal| self.actual_lifetimes.get(ordinal))
            .map_or_else(
                || actual.as_str() == canonical.as_str(),
                |expected| actual.as_str() == expected.as_str(),
            )
    }

    fn live(&self, symbol: SymbolHandle) -> bool {
        symbol.is_valid() && self.source.symbols.get(symbol).kind != SymbolKind::Unknown
    }

    fn domain(
        &self,
        name: &DiagnosticName,
        carrier: Handle<TypeReference>,
    ) -> Option<SymbolHandle> {
        let TypeReference::Named {
            symbol: carrier, ..
        } = self.source.child_type_reference(carrier)
        else {
            return None;
        };
        if !self.live(*carrier) {
            return None;
        }
        let qualified = self
            .source
            .symbols
            .find_top_level_by_name_and_kinds_from_source(
                name.as_str(),
                &[SymbolKind::Domain],
                name.source_span(),
            );
        let mut candidates = self.source.domain_definitions.iter().filter(|domain| {
        (matches!(&domain.target_type, TypeReference::Named { symbol, .. } if symbol == carrier)
            || self.source.data_type_parameters(domain.type_parameters).first().is_some_and(|parameter| {
                matches!(parameter.kind, resolved::data::TypeParameterKind::Type)
                    && matches!(&domain.target_type, TypeReference::Named { symbol, .. } if *symbol == parameter.symbol)
            }))
            && (qualified == Some(domain.symbol)
                || (!name.as_str().contains("::")
                    && domain.name.as_str().rsplit("::").next() == Some(name.as_str())))
            && self
                .source
                .symbols
                .source_reference_can_see_symbol(name.source_span(), domain.symbol)
    });
        let selected = candidates.next()?.symbol;
        candidates.next().is_none().then_some(selected)
    }
}
