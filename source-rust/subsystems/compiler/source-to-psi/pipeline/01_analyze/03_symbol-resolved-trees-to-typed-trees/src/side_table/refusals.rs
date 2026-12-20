// We format type and domain refusal diagnostics while the declaring names, destination context, and enclosing machine/local scope are still live.
use super::{
    FixedArrayExtent, Item, REFERENCE_ACCESS_SHARED, SideTableTyper, TypeId, TypeKind,
    TypeReferenceHandle, TypeReferenceNode, TypeRefusalKind,
};

// We borrow names from the syntax arena only while checking the current state and initializer;
// the formatted diagnostic string owns its text before the syntax page can be released.
#[derive(Default)]
pub(super) struct ReceivingContext<'a> {
    pub machine: &'a str, // Empty outside machine bodies; guards whether "while reading the body of ..." is appended.
    pub state: &'a str,   // Empty means the implicit "entry" state.
    pub local: Option<&'a str>, // Active `let`/`mutable` binding name while typing its initializer.
}

impl ReceivingContext<'_> {
    #[cold]
    #[inline(never)]
    pub(super) fn describe(&self, mut reason: String) -> String {
        use std::fmt::Write;
        if let Some(name) = self.local {
            let state = if self.state.is_empty() {
                "entry"
            } else {
                self.state
            };
            let _ = write!(
                reason,
                " while reading the local binding of `{}::{state}::{name}`",
                self.machine
            );
        }
        let _ = write!(reason, " while reading the body of `{}`", self.machine);
        reason
    }
}

#[derive(Clone, Copy)]
pub(super) enum Destination {
    Value,
    Local(TypeReferenceHandle),
    ArrayElement,
    Field {
        owner: Option<u32>,
        declared: Option<TypeId>,
    },
    Assignment,
    Result,
    Argument,
    Pattern,
    RecordPattern,
    Arm(Option<TypeId>),
    DomainMembership,
    RemovedDomain(super::SymbolId),
}

impl Destination {
    fn receiver(self) -> &'static str {
        match self {
            Self::Local(_) => "the local it initializes",
            Self::Argument => "the parameter it is passed for",
            Self::ArrayElement => "the array element it initializes",
            Self::Value
            | Self::Field { .. }
            | Self::Assignment
            | Self::Result
            | Self::Pattern
            | Self::RecordPattern
            | Self::Arm(_)
            | Self::DomainMembership
            | Self::RemovedDomain(_) => self.description(),
        }
    }

    fn description(self) -> &'static str {
        match self {
            Self::Value | Self::Local(_) | Self::ArrayElement => "the destination",
            Self::Field { .. } => "the field it initializes",
            Self::Assignment => "the place it is assigned to",
            Self::Result => "the machine's result",
            Self::Argument => "the parameter",
            Self::Pattern => "the subject",
            Self::RecordPattern => "the destination",
            Self::Arm(_) => "the match's common result type",
            Self::DomainMembership | Self::RemovedDomain(_) => "the domain",
        }
    }
}

impl SideTableTyper<'_> {
    pub(super) fn type_description(
        &self,
        carrier: TypeId,
        depth: u8,
        annotation: Option<TypeReferenceHandle>,
    ) -> Option<String> {
        if depth > 8 {
            return None;
        }
        let pool = &self.typed.type_pool;
        let row = pool.row(carrier)?;
        let inner = || self.type_description(TypeId::new(row.data_first)?, depth + 1, None);
        Some(match row.kind {
            TypeKind::Int if row.data_second == 0 => if row.data_first == 0 {
                "address"
            } else {
                "isize"
            }
            .into(),
            TypeKind::Int => format!(
                "{}{}",
                if row.data_first == 0 { "u" } else { "i" },
                row.data_second
            ),
            TypeKind::Float => format!("f{}", row.data_first),
            TypeKind::Bool => pool.scalar_name(carrier)?,
            TypeKind::Unit => "()".into(),
            TypeKind::Str => "str".into(),
            TypeKind::UntypedInt => "anonymous integer".into(),
            TypeKind::UntypedFloat => "anonymous float".into(),
            TypeKind::Reference => format!(
                "@{}{}",
                if row.data_second == REFERENCE_ACCESS_SHARED {
                    ""
                } else {
                    "mutable "
                },
                inner()?
            ),
            TypeKind::Slice => format!("[{}]", inner()?),
            TypeKind::Array => match pool.array_extent(carrier) {
                FixedArrayExtent::Literal(length) => format!("[{}; {length}]", inner()?),
                FixedArrayExtent::Missing
                | FixedArrayExtent::ConstParameter { .. }
                | FixedArrayExtent::Expression { .. } => return None,
            },
            TypeKind::Data | TypeKind::GenericInstance => {
                let name = self
                    .data_names
                    .get(row.data_first)
                    .copied()
                    .or_else(|| {
                        self.ast.roots.items.iter().find_map(|&handle| {
                            let Item::Conformance(declaration) = self.ast.items.item(handle) else {
                                return None;
                            };
                            let symbol = self.resolved.item_symbol(self.dense_index, handle)?;
                            (symbol.raw() == row.data_first)
                                .then_some(declaration.alias.as_ref()?.as_str(self.ast))
                        })
                    })
                    .or_else(|| {
                        self.trait_schemas
                            .iter()
                            .find(|schema| schema.symbol_id == row.data_first)
                            .map(|schema| schema.name.as_str())
                    })?;
                // Keep the written qualifier only for a matching declaration.
                // An alias may expand to a different owner and argument list.
                let written = annotation
                    .filter(|&reference| {
                        self.resolved
                            .type_symbol(self.dense_index, reference)
                            .is_some_and(|symbol| symbol.raw() == row.data_first)
                    })
                    .map(|reference| self.ast.type_references.type_reference(reference));
                if row.kind == TypeKind::Data {
                    match written {
                        Some(TypeReferenceNode::Named(identifier)) => {
                            identifier.as_str(self.ast).to_owned()
                        }
                        _ => name.to_owned(),
                    }
                } else {
                    let references = match written {
                        Some(TypeReferenceNode::Generic { arguments, .. }) => {
                            self.ast.type_references.type_reference_handles(*arguments)
                        }
                        _ => &[],
                    };
                    let arguments = pool
                        .arguments_slice(row.data_second, row.data_third)
                        .iter()
                        .enumerate()
                        .map(|(index, &argument)| {
                            self.type_description(
                                TypeId::new(argument)?,
                                depth + 1,
                                references.get(index).copied(),
                            )
                        })
                        .collect::<Option<Vec<_>>>()?;
                    format!("{name}<{}>", arguments.join(", "))
                }
            }
            TypeKind::ConstInteger => pool
                .const_u64_value(carrier)
                .map(|value| value.to_string())
                .or_else(|| pool.const_bool_value(carrier).map(|flag| flag.to_string()))?,
            TypeKind::GenericParam => self
                .generic_params
                .iter()
                .find(|parameter| {
                    parameter
                        .param_symbol
                        .is_some_and(|symbol| symbol.raw() == row.data_first)
                })?
                .param_name
                .clone(),
            TypeKind::Never
            | TypeKind::Tuple
            | TypeKind::Machine
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger => return None,
        })
    }

    #[cold]
    #[inline(never)]
    pub(super) fn binding_domain_message(
        &self,
        expected: Option<super::SymbolId>,
        supplied: Option<super::SymbolId>,
        destination: Destination,
    ) -> Option<String> {
        if self.receiving.machine.is_empty() {
            return None;
        }
        // Resolution indexes the leaf name. Diagnostics need the declaration,
        // including its carrier, even if the use site imported it by alias.
        let describe = |domain| match domain {
            None => Some("no domain".to_owned()),
            Some(symbol) => {
                let name = self.domain_definition(symbol)?.name.as_str(self.ast);
                (!name.is_empty()).then(|| format!("`{name}`"))
            }
        };
        let actual = describe(supplied)?;
        let required = describe(expected)?;
        let place = destination.receiver();
        Some(self.receiving.describe(format!(
            "this value's type carries {actual} and {place} declares {required}: a type gains or loses a domain only through a cast that names the domain (`as +D`, `as -D`), never by where the value is supplied"
        )))
    }

    // A nested machine may return a type parameter of the enclosing
    // declaration. Keep the generic error and show a concrete failing use.
    #[cold]
    #[inline(never)]
    pub(super) fn explain_generic_mismatch(
        &mut self,
        destination: Destination,
        expected: TypeId,
        actual: TypeId,
        message: &mut String,
    ) {
        use std::fmt::Write;
        let pool = &self.typed.type_pool;
        let formal = pool.peel_references(expected);
        let supplied = pool.peel_references(actual);
        if matches!(destination, Destination::Argument)
            && pool.kind(supplied) == Some(TypeKind::GenericParam)
            && let Some(required) = pool.scalar_name(formal)
            && let Some((_, bound)) = self
                .active_type_equations
                .iter()
                .find(|(parameter, _)| *parameter == supplied)
            && let Some(bound) = pool.scalar_name(*bound)
            && bound != required
            && !self.receiving.machine.is_empty()
        {
            let _ = write!(
                message,
                ": the type arguments of this application do not meet its requirement `type == type` in the signature of `{}` (`{required}` conflicts with `{bound}`)",
                self.receiving.machine
            );
        }
        if let (Some(formal_row), Some(supplied_row)) = (pool.row(formal), pool.row(supplied))
            && formal_row.kind == TypeKind::GenericInstance
            && supplied_row.kind == TypeKind::GenericInstance
            && formal_row.data_first == supplied_row.data_first
            && formal_row.data_third == supplied_row.data_third
            && let Some(owner_name) = self.data_names.get(formal_row.data_first).copied()
        {
            let owner_sym = formal_row.data_first;
            let formal_args: Vec<u32> = pool
                .arguments_slice(formal_row.data_second, formal_row.data_third)
                .to_vec();
            let supplied_args: Vec<u32> = pool
                .arguments_slice(supplied_row.data_second, supplied_row.data_third)
                .to_vec();
            for (index, (&e_raw, &a_raw)) in
                formal_args.iter().zip(supplied_args.iter()).enumerate()
            {
                if e_raw == a_raw {
                    continue;
                }
                let (Some(e_ty), Some(a_ty)) = (TypeId::new(e_raw), TypeId::new(a_raw)) else {
                    continue;
                };
                if let Some((param_name, is_const)) = self
                    .generic_params
                    .iter()
                    .find(|p| p.owner_symbol == owner_sym && p.param_index as usize == index)
                    .map(|p| (p.param_name.clone(), p.is_const))
                {
                    let mut e_desc = self.type_description(e_ty, 0, None).unwrap_or_default();
                    let mut a_desc = self.type_description(a_ty, 0, None).unwrap_or_default();
                    if !e_desc.is_empty() && e_desc == a_desc {
                        let owner_source =
                            self.ast
                                .root_item_handles()
                                .iter()
                                .copied()
                                .find_map(|handle| {
                                    (self
                                        .resolved
                                        .item_symbol(self.dense_index, handle)
                                        .map(|sym| sym.raw())
                                        == Some(owner_sym))
                                    .then(|| match self.ast.root_item(handle) {
                                        Item::Data(data) => Some(data.name.source_span().source_id),
                                        Item::TypeAlias(alias) => {
                                            Some(alias.name.source_span().source_id)
                                        }
                                        Item::Capability(_)
                                        | Item::Conformance(_)
                                        | Item::Const(_)
                                        | Item::Domain(_)
                                        | Item::Machine(_)
                                        | Item::Measure(_)
                                        | Item::Package(_)
                                        | Item::Proposition(_)
                                        | Item::Trait(_)
                                        | Item::Use(_) => None,
                                    })
                                    .flatten()
                                });
                        let qualify_nominal = |ty: TypeId, base: &str| -> Option<String> {
                            let row = pool.row(pool.peel_references(ty))?;
                            if !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) {
                                return None;
                            }
                            let target_source =
                                self.ast.root_item_handles().iter().copied().find_map(
                                    |handle| {
                                        (self
                                            .resolved
                                            .item_symbol(self.dense_index, handle)
                                            .map(|sym| sym.raw())
                                            == Some(row.data_first))
                                        .then(|| {
                                            let Item::Data(data) = self.ast.root_item(handle)
                                            else {
                                                return None;
                                            };
                                            Some(data.name.source_span().source_id)
                                        })
                                        .flatten()
                                    },
                                )?;
                            let aliases = || {
                                self.resolved
                                    .file_alias_spellings
                                    .iter()
                                    .chain(self.resolved.product_aliases.iter())
                            };
                            let alias = owner_source
                                .and_then(|src| {
                                    aliases()
                                        .find(|(importer, _, target)| {
                                            *importer == src && *target == target_source
                                        })
                                        .map(|(_, alias, _)| alias.as_str())
                                })
                                .or_else(|| {
                                    aliases()
                                        .find(|(_, _, target)| *target == target_source)
                                        .map(|(_, alias, _)| alias.as_str())
                                })?;
                            Some(format!("|{alias}|::{base}"))
                        };
                        if let (Some(eq), Some(aq)) = (
                            qualify_nominal(e_ty, &e_desc),
                            qualify_nominal(a_ty, &a_desc),
                        ) && eq != aq
                        {
                            e_desc = eq;
                            a_desc = aq;
                        }
                    }
                    if !e_desc.is_empty() && !a_desc.is_empty() {
                        // `Destination::Pattern` passes `(subject, pattern)` so
                        // `expected` names the subject value while `actual` names
                        // the case pattern. Swap the formatted roles so the
                        // diagnostic still reports what the case pattern requires
                        // versus what the subject carries.
                        let (required_argument, carried_argument) =
                            if matches!(destination, Destination::Pattern) {
                                (&a_desc, &e_desc)
                            } else {
                                (&e_desc, &a_desc)
                            };
                        if is_const {
                            let prefix = match destination {
                                Destination::Argument => {
                                    "type mismatch: the parameter it is passed for requires"
                                }
                                Destination::Pattern => "the case pattern requires",
                                Destination::RecordPattern => "the record pattern requires",
                                Destination::Value
                                | Destination::Local(_)
                                | Destination::ArrayElement
                                | Destination::Field { .. }
                                | Destination::Assignment
                                | Destination::Result
                                | Destination::Arm(_)
                                | Destination::DomainMembership
                                | Destination::RemovedDomain(_) => "requires",
                            };
                            let _ = write!(
                                message,
                                ": {prefix} `{owner_name}` with `{param_name} = {required_argument}` but this value supplies {carried_argument}"
                            );
                        } else {
                            let prefix = match destination {
                                Destination::Pattern => "the case pattern requires",
                                Destination::RecordPattern => "the record pattern requires",
                                Destination::Value
                                | Destination::Local(_)
                                | Destination::ArrayElement
                                | Destination::Field { .. }
                                | Destination::Assignment
                                | Destination::Result
                                | Destination::Argument
                                | Destination::Arm(_)
                                | Destination::DomainMembership
                                | Destination::RemovedDomain(_) => "requires",
                            };
                            let _ = write!(
                                message,
                                ": {prefix} `{owner_name}` with `{param_name} = {required_argument}`, but this value carries `{carried_argument}`"
                            );
                        }
                        break;
                    }
                }
            }
        }
        if !matches!(destination, Destination::Result) {
            return;
        }
        let Some(found) = pool.scalar_name(actual) else {
            return;
        };
        let Some(row) = pool
            .row(expected)
            .filter(|row| row.kind == TypeKind::GenericParam)
        else {
            return;
        };
        let Some(parameter) = self.generic_params.iter().find(|parameter| {
            parameter
                .param_symbol
                .is_some_and(|symbol| symbol.raw() == row.data_first)
        }) else {
            return;
        };
        for (handle, node) in self.ast.expressions.iter_expressions() {
            let super::ExpressionNode::Call(call) = node else {
                continue;
            };
            if !call.callee.is_valid()
                || self
                    .resolved
                    .expression_symbol(self.dense_index, handle)
                    .or_else(|| {
                        self.resolved
                            .expression_symbol(self.dense_index, call.callee)
                    })
                    .is_none_or(|symbol| symbol.raw() != parameter.owner_symbol)
            {
                continue;
            }
            let arguments = if call.machine_arguments.is_empty()
                && let super::ExpressionNode::Name {
                    application: Some(application),
                    ..
                } = self.ast.expressions.expression(call.callee)
            {
                &application.arguments[..]
            } else {
                &call.machine_arguments[..]
            };
            if let Some(argument) = arguments.get(parameter.param_index as usize)
                && let [name] = argument.path.as_ref()
                && let Some(carrier) =
                    super::builtin_type_from_name(&mut self.typed.type_pool, name.as_str(self.ast))
                && carrier != actual
                && let Some(required) = self.typed.type_pool.scalar_name(carrier)
            {
                let _ = write!(
                    message,
                    ": with `{} = {required}`, this value has scalar carrier `{found}` but the machine's result requires `{required}`",
                    parameter.param_name
                );
                break;
            }
        }
    }

    #[cold]
    #[inline(never)]
    pub(super) fn refusal_message(
        &self,
        kind: TypeRefusalKind,
        expected: Option<TypeId>,
        found: Option<TypeId>,
        destination: Destination,
        expression: Option<super::ExpressionHandle>,
    ) -> String {
        if kind == TypeRefusalKind::NotCallable
            && let Some(name) = found.and_then(|carrier| self.type_description(carrier, 0, None))
        {
            return format!("a value of type `{name}` is not callable (NotCallable)");
        }
        if kind == TypeRefusalKind::TypeMismatch
            && let (Some(expected), Some(found)) = (expected, found)
        {
            let pool = &self.typed.type_pool;
            let expected_carrier = pool.peel_references(expected);
            let found_carrier = pool.peel_references(found);
            let place = destination.description();
            if pool.kind(expected_carrier) == Some(TypeKind::Machine)
                && pool.kind(found_carrier) == Some(TypeKind::Machine)
                && expected_carrier != found_carrier
            {
                return format!(
                    "this function value does not match the required function type for {place} (TypeMismatch)"
                );
            }
            if let Some(row) = pool.row(found)
                && row.kind == TypeKind::GenericInstance
                && let Some(outcome) =
                    self.resolved.intrinsics.iter().find_map(|&(symbol, kind)| {
                        if let super::IntrinsicDeclaration::AtomicOutcome(outcome) = kind
                            && symbol.raw() == row.data_first
                        {
                            Some(outcome)
                        } else {
                            None
                        }
                    })
                && let Some(required) = self.type_description(expected, 0, None)
            {
                return format!(
                    "atomic exchange requires its exact core outcome `{}` for the resident but {place} requires `{required}` (TypeMismatch)",
                    outcome.name()
                );
            }
            if matches!(destination, Destination::Argument)
                && pool.kind(expected_carrier) == Some(TypeKind::GenericParam)
                && pool.kind(found_carrier) != Some(TypeKind::GenericParam)
                && let Some(parameter) = self.type_description(expected_carrier, 0, None)
                && let Some(value) = self.type_description(found_carrier, 0, None)
            {
                return format!(
                    "this value has type `{value}` but the parameter it is passed for requires the type parameter `{parameter}`: a generic body must be valid for every `{parameter}` (TypeMismatch)"
                );
            }
            if matches!(destination, Destination::Pattern)
                && let Some(head) = expression
                && let Some(variant) = self.resolved_variant(head)
                && let Some(subject) = self.type_description(expected, 0, None)
            {
                let pattern = self.ast.expressions.expression(head).display_name(self.ast);
                return format!(
                    "match pattern does not select a record or case of its subject's exact carrier: `{pattern}` (case `{}`) does not belong to `{subject}` (TypeMismatch)",
                    variant.variant_name
                );
            }
            if let Some(parameter) = pool.row(expected)
                && parameter.kind == TypeKind::Reference
                && pool.kind(expected_carrier) == Some(TypeKind::Slice)
                && pool.kind(found_carrier) == Some(TypeKind::Array)
            {
                let range = if parameter.data_second == REFERENCE_ACCESS_SHARED {
                    "@array[..]"
                } else {
                    "@mutable array[..]"
                };
                return format!(
                    "a fixed array needs an explicit range such as `{range}` to form a slice (TypeMismatch)"
                );
            }
            if let (Some(parameter), Some(argument)) = (pool.row(expected), pool.row(found))
                && parameter.kind == TypeKind::Reference
                && argument.kind == TypeKind::Reference
            {
                if TypeId::new(argument.data_first).is_some_and(|inner| {
                    inner == expected
                        || pool.row(inner).is_some_and(|row| {
                            row.kind == TypeKind::Reference
                                && row.data_first == parameter.data_first
                        })
                }) {
                    return "this explicit borrow adds a reference layer beyond the destination type (TypeMismatch)".into();
                }
                if parameter.data_first == argument.data_first
                    && parameter.data_second != REFERENCE_ACCESS_SHARED
                    && argument.data_second == REFERENCE_ACCESS_SHARED
                {
                    return if matches!(destination, Destination::Argument) {
                        "the caller lends only immutable access to this argument and its parameter writes through it (TypeMismatch)".into()
                    } else if pool.kind(expected_carrier) == Some(TypeKind::Slice) {
                        "this range lends only immutable access where a mutable view is required (TypeMismatch)".into()
                    } else {
                        "this value grants only shared access where a mutable reference is required (TypeMismatch)".into()
                    };
                }
            }
            if let (FixedArrayExtent::Literal(required), FixedArrayExtent::Literal(actual)) = (
                pool.array_extent(expected_carrier),
                pool.array_extent(found_carrier),
            ) && required != actual
            {
                if !self.receiving.machine.is_empty()
                    && expression.is_some_and(|handle| {
                        matches!(
                            self.ast.expressions.expression(handle),
                            super::ExpressionNode::ArrayLiteral(_)
                        )
                    })
                {
                    return self.receiving.describe(format!(
                        "the destination of this array literal expects an array with {required} elements but the supplied array has {actual}"
                    ));
                }
                let receiving = match destination {
                    Destination::Argument => "the parameter it is passed for",
                    Destination::Value
                    | Destination::Local(_)
                    | Destination::ArrayElement
                    | Destination::Field { .. }
                    | Destination::Assignment
                    | Destination::Result
                    | Destination::Pattern
                    | Destination::RecordPattern
                    | Destination::Arm(_)
                    | Destination::DomainMembership
                    | Destination::RemovedDomain(_) => place,
                };
                return format!(
                    "{receiving} expects an array with {required} elements but the supplied array has {actual} (TypeMismatch)"
                );
            }
            if let (Some(required), Some(actual)) = (
                self.type_description(
                    expected,
                    0,
                    match destination {
                        Destination::Local(reference) if reference.is_valid() => Some(reference),
                        Destination::Value
                        | Destination::Local(_)
                        | Destination::ArrayElement
                        | Destination::Field { .. }
                        | Destination::Assignment
                        | Destination::Result
                        | Destination::Argument
                        | Destination::Pattern
                        | Destination::RecordPattern
                        | Destination::Arm(_)
                        | Destination::DomainMembership
                        | Destination::RemovedDomain(_) => None,
                    },
                ),
                self.type_description(found, 0, None),
            ) {
                if matches!(destination, Destination::DomainMembership) {
                    let reason = if self.in_contract {
                        format!(
                            "domain declared on another carrier: this value has carrier `{actual}` but the domain classifies `{required}` values (requires carrier `{required}`)"
                        )
                    } else {
                        format!(
                            "this value has carrier `{actual}` but the domain classifies `{required}` values (requires carrier `{required}`)"
                        )
                    };
                    return if self.receiving.machine.is_empty() {
                        format!("{reason} (TypeMismatch)")
                    } else {
                        self.receiving.describe(reason)
                    };
                }
                if let (Some(left), Some(right)) =
                    (pool.row(expected_carrier), pool.row(found_carrier))
                    && left.kind == TypeKind::GenericInstance
                    && right.kind == TypeKind::GenericInstance
                    && left.data_first == right.data_first
                    && pool
                        .arguments_slice(left.data_second, left.data_third)
                        .iter()
                        .zip(pool.arguments_slice(right.data_second, right.data_third))
                        .any(|(&first, &second)| {
                            first != second
                                && TypeId::new(first)
                                    .is_some_and(|id| self.implementation_argument(id))
                                && TypeId::new(second)
                                    .is_some_and(|id| self.implementation_argument(id))
                        })
                {
                    return format!(
                        "{place} expects `{required}` but got `{actual}` because these types select different implementations (TypeMismatch)"
                    );
                }
                if let Destination::Field {
                    owner: Some(owner),
                    declared: Some(declared),
                } = destination
                    && let Some(row) = pool.row(declared)
                    && row.kind == TypeKind::GenericParam
                    && let Some(parameter) = self.generic_params.iter().find(|parameter| {
                        parameter.owner_symbol == owner
                            && parameter
                                .param_symbol
                                .is_some_and(|symbol| symbol.raw() == row.data_first)
                    })
                    && let Some((_, name)) =
                        self.data_names.iter().find(|(symbol, _)| *symbol == owner)
                {
                    let message = format!(
                        "{place} requires `{name}` with `{} = {required}`, but this value carries `{actual}`",
                        parameter.param_name
                    );
                    return if self.receiving.machine.is_empty() {
                        message
                    } else {
                        self.receiving.describe(message)
                    };
                }
                let scalar = |carrier| {
                    matches!(
                        pool.kind(carrier),
                        Some(TypeKind::Int | TypeKind::Float | TypeKind::Bool)
                    )
                };
                if let Destination::Arm(Some(witness)) = destination
                    && scalar(witness)
                    && scalar(found)
                    && witness != found
                    && let Some(common) = self.type_description(witness, 0, None)
                {
                    return format!(
                        "this value has scalar carrier `{actual}` but {place} requires `{common}` under the preceding case equation for `{required}` (TypeMismatch)"
                    );
                }
                if scalar(expected) && scalar(found) {
                    if matches!(destination, Destination::Pattern) {
                        return format!(
                            "built-in equality cannot compare {required} with {actual} (TypeMismatch)"
                        );
                    }
                    if let Some(handle) = expression
                        && !matches!(destination, Destination::Arm(_))
                    {
                        let explicit = matches!(self.ast.expressions.expression(handle),
                            super::ExpressionNode::Integer(literal) if literal.landing().is_some());
                        if !self.receiving.machine.is_empty() {
                            let (subject, receiver) = if explicit {
                                ("literal", "its context")
                            } else {
                                ("value", destination.receiver())
                            };
                            return self.receiving.describe(format!(
                                "this {subject} has scalar carrier `{actual}` but {receiver} requires `{required}`: there is no implicit scalar conversion at a receiving type (TypeMismatch)"
                            ));
                        }
                        if explicit {
                            return format!(
                                "this literal has scalar carrier `{actual}` but its context requires `{required}` (TypeMismatch)"
                            );
                        }
                    }
                    return format!(
                        "this value has scalar carrier `{actual}` but {place} requires `{required}` (TypeMismatch)"
                    );
                }
                if pool.kind(expected_carrier) == Some(TypeKind::Array)
                    && pool.kind(found_carrier) == Some(TypeKind::Array)
                {
                    let receiving = match destination {
                        Destination::Local(_) => "the local it initializes",
                        Destination::Argument => "the parameter it is passed for",
                        Destination::ArrayElement => "the array element it initializes",
                        Destination::Value
                        | Destination::Field { .. }
                        | Destination::Assignment
                        | Destination::Result
                        | Destination::Pattern
                        | Destination::RecordPattern
                        | Destination::Arm(_)
                        | Destination::DomainMembership
                        | Destination::RemovedDomain(_) => place,
                    };
                    return format!(
                        "{receiving} requires the array carrier `{required}` but the supplied array has carrier `{actual}` (TypeMismatch)"
                    );
                }
                let effective_expected = pool
                    .row(expected)
                    .filter(|row| {
                        row.kind == TypeKind::GenericInstance
                            && self
                                .resolved
                                .layout_storage_symbols
                                .iter()
                                .any(|sym| sym.raw() == row.data_first)
                    })
                    .and_then(|row| {
                        let args = pool.arguments_slice(row.data_second, row.data_third);
                        args.first().copied().and_then(TypeId::new)
                    })
                    .filter(|_| {
                        !pool.row(found).is_some_and(|row| {
                            row.kind == TypeKind::GenericInstance
                                && self
                                    .resolved
                                    .layout_storage_symbols
                                    .iter()
                                    .any(|sym| sym.raw() == row.data_first)
                        })
                    })
                    .unwrap_or(expected);
                let (check_expected, check_found) =
                    match (pool.row(effective_expected), pool.row(found)) {
                        (Some(er), Some(fr))
                            if er.kind == TypeKind::Reference
                                && fr.kind == TypeKind::Reference
                                && (er.data_second == fr.data_second
                                    || er.data_second == REFERENCE_ACCESS_SHARED) =>
                        {
                            (
                                TypeId::new(er.data_first).unwrap_or(effective_expected),
                                TypeId::new(fr.data_first).unwrap_or(found),
                            )
                        }
                        _ => (effective_expected, found),
                    };
                if let (Some(expected_row), Some(found_row)) =
                    (pool.row(check_expected), pool.row(check_found))
                    && matches!(
                        expected_row.kind,
                        TypeKind::Data | TypeKind::GenericInstance
                    )
                    && matches!(found_row.kind, TypeKind::Data | TypeKind::GenericInstance)
                {
                    let receiving = match destination {
                        Destination::Local(_) => "the local it initializes",
                        Destination::Argument => "the parameter it is passed for",
                        Destination::ArrayElement => "the array element it initializes",
                        Destination::Value
                        | Destination::Field { .. }
                        | Destination::Assignment
                        | Destination::Result
                        | Destination::Pattern
                        | Destination::RecordPattern
                        | Destination::Arm(_)
                        | Destination::DomainMembership
                        | Destination::RemovedDomain(_) => place,
                    };
                    if expected_row.data_first != found_row.data_first {
                        return format!(
                            "{receiving} expects the `{required}` data type but got `{actual}`, and these are incompatible data types because their declarations differ (TypeMismatch)"
                        );
                    }
                    if expected_row.kind == TypeKind::GenericInstance
                        && found_row.kind == TypeKind::GenericInstance
                    {
                        let left_args =
                            pool.arguments_slice(expected_row.data_second, expected_row.data_third);
                        let right_args =
                            pool.arguments_slice(found_row.data_second, found_row.data_third);
                        let owner = expected_row.data_first;
                        for (arg_index, (&left_raw, &right_raw)) in
                            left_args.iter().zip(right_args).enumerate()
                        {
                            if left_raw != right_raw
                                && let (Some(left_id), Some(right_id)) =
                                    (TypeId::new(left_raw), TypeId::new(right_raw))
                            {
                                if let (Some(left_val), Some(right_val)) = (
                                    pool.const_u64_value(left_id),
                                    pool.const_u64_value(right_id),
                                ) && let Some(param) = self
                                    .generic_params
                                    .iter()
                                    .filter(|parameter| parameter.owner_symbol == owner)
                                    .nth(arg_index)
                                    && let Some((_, name)) =
                                        self.data_names.iter().find(|(symbol, _)| *symbol == owner)
                                {
                                    return format!(
                                        "{receiving} requires `{name}` with `{} = {left_val}`, but this value carries `{right_val}` (TypeMismatch)",
                                        param.param_name
                                    );
                                }
                                let is_const_param = self.generic_params.iter().any(|parameter| {
                                    parameter.owner_symbol == owner
                                        && parameter.param_index == arg_index as u32
                                        && parameter.is_const
                                });
                                if is_const_param
                                    && self.const_type_to_affine(left_id).is_some()
                                    && self.const_type_to_affine(right_id).is_some()
                                {
                                    return format!(
                                        "{receiving} expects `{required}` but got `{actual}`: cannot prove same-family record indices are equal (TypeMismatch)"
                                    );
                                }
                            }
                        }
                    }
                    return format!(
                        "{receiving} expects the `{required}` data type but got `{actual}` (TypeMismatch)"
                    );
                }
                return format!("{place} expects `{required}` but got `{actual}` (TypeMismatch)");
            }
        }
        if kind == TypeRefusalKind::TypeMismatch && matches!(destination, Destination::Argument) {
            return if self.receiving.machine.is_empty() {
                "typing argument types (TypeMismatch)".to_owned()
            } else {
                self.receiving.describe("typing argument types".to_owned())
            };
        }
        format!("side-table typing refused ({kind:?})")
    }

    pub(super) fn domain_display_name(&self, domain_sym: super::SymbolId) -> Option<String> {
        for &item_handle in &self.ast.roots.items {
            if let super::Item::Domain(domain) = self.ast.items.item(item_handle)
                && self.resolved.item_symbol(self.dense_index, item_handle) == Some(domain_sym)
            {
                let domain_name = domain.name.as_str(self.ast);
                if domain_name.contains("::") {
                    return Some(domain_name.to_owned());
                }
                let carrier_name = if domain.target_type.is_valid() {
                    match self.ast.type_references.type_reference(domain.target_type) {
                        super::TypeReferenceNode::Named(ident) => Some(ident.as_str(self.ast)),
                        super::TypeReferenceNode::Generic { base_name, .. } => {
                            Some(base_name.as_str(self.ast))
                        }
                        super::TypeReferenceNode::StaticSelection(path)
                        | super::TypeReferenceNode::ConstructorCarrier(path) => {
                            path.path.last().map(|part| part.as_str(self.ast))
                        }
                        super::TypeReferenceNode::Reference { .. }
                        | super::TypeReferenceNode::Constrained { .. }
                        | super::TypeReferenceNode::FixedArray { .. }
                        | super::TypeReferenceNode::Slice { .. }
                        | super::TypeReferenceNode::Callable { .. }
                        | super::TypeReferenceNode::ConstExpression(_)
                        | super::TypeReferenceNode::SomeOpening(_)
                        | super::TypeReferenceNode::Unit => None,
                    }
                } else {
                    None
                };
                return Some(match carrier_name {
                    Some(carrier) if !carrier.is_empty() => format!("{carrier}::{domain_name}"),
                    _ => domain_name.to_owned(),
                });
            }
        }
        self.resolved
            .domain_names
            .iter()
            .find(|(sym, _)| *sym == domain_sym)
            .map(|(_, name)| name.clone())
    }

    #[cold]
    #[inline(never)]
    pub(super) fn domain_constraint_message(
        &self,
        expected: Option<super::SymbolId>,
        supplied: Option<super::SymbolId>,
        destination: Destination,
    ) -> String {
        let receiving = match destination {
            Destination::Local(_) => "the local it initializes",
            Destination::Argument => "the parameter it is passed for",
            Destination::ArrayElement => "the array element it initializes",
            Destination::Value
            | Destination::Field { .. }
            | Destination::Assignment
            | Destination::Result
            | Destination::Pattern
            | Destination::RecordPattern
            | Destination::Arm(_)
            | Destination::DomainMembership
            | Destination::RemovedDomain(_) => destination.description(),
        };
        let reason = match (
            supplied.and_then(|sym| self.domain_display_name(sym)),
            expected.and_then(|sym| self.domain_display_name(sym)),
        ) {
            (None, Some(expected_name)) => {
                format!(
                    "this value's type carries no domain and {receiving} declares `{expected_name}`"
                )
            }
            (Some(actual_name), Some(expected_name)) => format!(
                "this value's type carries domain `{actual_name}` and {receiving} declares `{expected_name}`"
            ),
            (Some(actual_name), None) => format!(
                "this value's type carries domain `{actual_name}` and {receiving} declares no domain"
            ),
            (None, None) => return "side-table typing refused (DomainConstraint)".to_owned(),
        };
        if !self.receiving.machine.is_empty() {
            self.receiving.describe(reason)
        } else {
            reason
        }
    }
}
