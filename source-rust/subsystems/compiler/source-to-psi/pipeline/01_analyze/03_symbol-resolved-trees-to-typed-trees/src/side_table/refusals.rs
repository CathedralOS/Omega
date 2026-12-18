//! Describe type errors while the declaring names and destination are still available.
use super::{
    FixedArrayExtent, REFERENCE_ACCESS_SHARED, SideTableTyper, TypeId, TypeKind, TypeRefusalKind,
};

// Keep borrowed names only while checking the state and initializer.
// The rendered diagnostic owns the text after the syntax page is released.
#[derive(Default)]
pub(super) struct ReceivingContext<'a> {
    pub machine: &'a str,
    pub state: &'a str,
    pub local: Option<&'a str>,
}

impl ReceivingContext<'_> {
    fn describe(&self, mut reason: String) -> String {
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
    Local,
    ArrayElement,
    Field,
    Assignment,
    Result,
    Argument,
    Pattern,
    Arm,
}

impl Destination {
    fn receiver(self) -> &'static str {
        match self {
            Self::Local => "the local it initializes",
            Self::Argument => "the parameter it is passed for",
            Self::ArrayElement => "the array element it initializes",
            _ => self.description(),
        }
    }

    fn description(self) -> &'static str {
        match self {
            Self::Value | Self::Local | Self::ArrayElement => "the destination",
            Self::Field => "the field it initializes",
            Self::Assignment => "the place it is assigned to",
            Self::Result => "the machine's result",
            Self::Argument => "the parameter",
            Self::Pattern => "the subject",
            Self::Arm => "the match's common result type",
        }
    }
}

impl SideTableTyper<'_> {
    fn type_description(&self, carrier: TypeId, depth: u8) -> Option<String> {
        if depth > 8 {
            return None;
        }
        let pool = &self.typed.type_pool;
        let row = pool.row(carrier)?;
        let inner = || self.type_description(TypeId::new(row.data_first)?, depth + 1);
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
            TypeKind::Bool => "bool".into(),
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
                _ => return None,
            },
            TypeKind::Data | TypeKind::GenericInstance => {
                let (_, name) = self
                    .data_names
                    .iter()
                    .find(|(symbol, _)| *symbol == row.data_first)?;
                if row.kind == TypeKind::Data {
                    name.clone()
                } else {
                    let arguments = pool
                        .arguments_slice(row.data_second, row.data_third)
                        .iter()
                        .map(|&argument| self.type_description(TypeId::new(argument)?, depth + 1))
                        .collect::<Option<Vec<_>>>()?;
                    format!("{name}<{}>", arguments.join(", "))
                }
            }
            TypeKind::ConstInteger => pool.const_u64_value(carrier)?.to_string(),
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
            _ => return None,
        })
    }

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

    pub(super) fn refusal_message(
        &self,
        kind: TypeRefusalKind,
        expected: Option<TypeId>,
        found: Option<TypeId>,
        destination: Destination,
        expression: Option<super::ExpressionHandle>,
    ) -> String {
        if kind == TypeRefusalKind::NotCallable
            && let Some(name) = found.and_then(|carrier| self.type_description(carrier, 0))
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
            if let (Some(parameter), Some(argument)) = (pool.row(expected), pool.row(found))
                && parameter.kind == TypeKind::Reference
                && argument.kind == TypeKind::Reference
            {
                if TypeId::new(argument.data_first) == Some(expected) {
                    return "this borrow adds a reference layer beyond the destination type (TypeMismatch)".into();
                }
                if pool.kind(expected_carrier) == Some(TypeKind::Slice)
                    && pool.kind(found_carrier) == Some(TypeKind::Array)
                {
                    let range = if parameter.data_second == REFERENCE_ACCESS_SHARED {
                        "@array[..]"
                    } else {
                        "@mutable array[..]"
                    };
                    return format!(
                        "a fixed array reference needs an explicit range such as `{range}` to form a slice (TypeMismatch)"
                    );
                }
                if parameter.data_first == argument.data_first
                    && parameter.data_second != REFERENCE_ACCESS_SHARED
                    && argument.data_second == REFERENCE_ACCESS_SHARED
                {
                    return if matches!(destination, Destination::Argument) {
                        "the caller lends only immutable access to this argument and its parameter writes through it (TypeMismatch)".into()
                    } else {
                        "this expression lends only immutable access where a mutable reference is required (TypeMismatch)".into()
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
                return format!(
                    "{place} expects an array with {required} elements but the supplied array has {actual} (TypeMismatch)"
                );
            }
            if let (Some(required), Some(actual)) = (
                self.type_description(expected, 0),
                self.type_description(found, 0),
            ) {
                let scalar = |carrier| {
                    matches!(
                        pool.kind(carrier),
                        Some(TypeKind::Int | TypeKind::Float | TypeKind::Bool)
                    )
                };
                if scalar(expected) && scalar(found) {
                    if matches!(destination, Destination::Pattern) {
                        return format!(
                            "built-in equality cannot compare {required} with {actual} (TypeMismatch)"
                        );
                    }
                    if let Some(handle) = expression
                        && !self.receiving.machine.is_empty()
                        && !matches!(destination, Destination::Arm)
                    {
                        let explicit = matches!(self.ast.expressions.expression(handle),
                            super::ExpressionNode::Integer(literal) if literal.landing().is_some());
                        let (subject, receiver) = if explicit {
                            ("literal", "its context")
                        } else {
                            ("value", destination.receiver())
                        };
                        return self.receiving.describe(format!(
                            "this {subject} has scalar carrier `{actual}` but {receiver} requires `{required}`: there is no implicit scalar conversion at a receiving type"
                        ));
                    }
                    return format!(
                        "this value has scalar carrier `{actual}` but {place} requires `{required}` (TypeMismatch)"
                    );
                }
                if pool.kind(expected) == Some(TypeKind::Data)
                    && pool.kind(found) == Some(TypeKind::Data)
                {
                    return format!(
                        "{place} expects the `{required}` data type but got `{actual}` (TypeMismatch)"
                    );
                }
                return format!("{place} expects `{required}` but got `{actual}` (TypeMismatch)");
            }
        }
        format!("side-table typing refused ({kind:?})")
    }
}
