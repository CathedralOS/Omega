//! A Build may choose a provider whose slot and implementation are applied
//! to static arguments: `Build::select_provider::<Reading<Tag>,
//! FirstReading<[Holder<u64>; 2], Tag>>(builder, target)`. The request
//! carries each operand as the author wrote it, a graph of names anchored at
//! their declarations, and a selection made inside a generic helper carries
//! the helper's static arguments beside it (its environment). This module
//! forms the application those two describe among the declarations of the
//! program being compiled: the declaration, and one closed argument for each
//! of its parameters.
//!
//! provider_selection.md, "Generic selected requirements": "Keep concrete
//! generic arguments in the closure keys rather than collapsing `Stage<1>`
//! and `Stage<2>` to one trait or provider declaration." generics.md,
//! "Applications and specialization": "Every application validates the
//! complete argument tuple, including kinds, ranges, and constraints of
//! unused parameters. Conflicting, excessive, or incomplete selections
//! reject."
//!
//! A retained name rejoins a builtin atom or a declaration anchor. An authored
//! Product data path unresolved in Build is looked up from that exact source
//! occurrence. Helper binders are replaced by their supplied arguments. Served: type arguments that are a
//! builtin type, plain or applied data, a fixed array with a literal extent, or a type with declared domain qualifications; value arguments that are an integer literal or a Boolean.
//! Every other form is refused by name and forms nothing.

mod aliases;
pub(super) mod members;
mod qualifications;

use crate::declaration_selection::product_operands::{
    ProductArrayLength, ProductOperandName, ProductOperandType, ProductStaticEnvironment,
    ProductStaticOperand, ProductStaticOperandGraph,
};
use crate::declaration_selection::{ProductDeclarationOperand, ProductOperandRole};
use crate::source_state::TypedTrees;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::expression::{StaticMachineArgument, StaticSymbolApplication};
use crate::source_state::name::Identifier;
use crate::source_state::product_operand::{ProductApplicationDemand, ProductOperandApplication};
use crate::source_state::trait_definition::{AppliedTraitScope, TraitApplicationArguments};
use crate::source_state::types::{
    FixedArrayLength, PrimitiveType, TypeReferenceHandle, TypeReferenceNode,
};
use arena::Handle;
use std::borrow::Cow;
use symbols::{SymbolHandle, SymbolKind};

/// Why an operand formed no application.
pub(super) enum Stop {
    /// The operand names a parameter of the generic helper that wrote it and
    /// no environment gives that parameter a value: the request as authored,
    /// before any call of the helper.
    Open,
    /// A form this producer does not serve yet.
    Unserved(Cow<'static, str>),
    /// The application is wrong as written.
    Rejected(String),
}

type Formed<T> = Result<T, Stop>;

fn unserved(reason: impl Into<Cow<'static, str>>) -> Stop {
    Stop::Unserved(reason.into())
}

pub(super) enum OperandSource<'program> {
    Authored(&'program crate::source_state::product_operand::ProductSourceLookups),
    Retained(SymbolHandle),
}

/// What kind of static argument a parameter slot expects.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ExpectedArgument {
    Type,
    Value,
    Machine,
}

impl ExpectedArgument {
    fn from_parameter(kind: &TypeParameterKind) -> Self {
        match kind {
            TypeParameterKind::Type => Self::Type,
            TypeParameterKind::Machine { .. } => Self::Machine,
            _ => Self::Value,
        }
    }
}

/// A static argument with nothing left to substitute.
enum Closed {
    Type(TypeReferenceHandle),
    Integer(numeric_literals::IntegerLiteral),
    Boolean(bool),
    Machine {
        symbol: SymbolHandle,
        path: Box<[Identifier]>,
    },
}

/// How many names, types and nested arguments one argument may hold before
/// it is refused as malformed. A graph is a tree of what the author wrote in
/// one static argument, so only a damaged one is larger.
const NODES: usize = 4096;

struct Lower<'a> {
    program: &'a mut TypedTrees,
    source: Option<&'a crate::source_state::product_operand::ProductSourceLookups>,
    graph: &'a ProductStaticOperandGraph,
    /// The helper's static arguments, when the graph is the authored request
    /// of a selection made inside a generic helper. `None` while an
    /// environment's own argument is lowered: stage 04 already closed it.
    environment: Option<&'a ProductStaticEnvironment>,
    /// The generic helper that wrote the request, whose binders a bare name
    /// in it may be; invalid where no such name can occur.
    helper: SymbolHandle,
    /// The authored selection that owns the normalized nominal types.
    selecting_operand: source_text::SourceSpan,
    /// Nodes read so far for this argument.
    nodes: usize,
}

impl Lower<'_> {
    fn builtin_type(&mut self, name: &ProductOperandName) -> Formed<Option<SymbolHandle>> {
        if let Some(atom) = name.builtin_type {
            if let Some(carrier) = atom.fixed_integer() {
                self.program.symbols.install_integer_types([carrier]);
            }
            return self
                .program
                .symbols
                .builtin_atom_symbol(atom)
                .map(Some)
                .ok_or(unserved(
                    "a retained builtin type this program does not hold",
                ));
        }
        if !crate::source_symbols::is_builtin_type_spelling(&name.text) {
            return Ok(None);
        }
        // The request came from Build's source map, so its source position
        // cannot scope a lookup in the product. Builtins have the same
        // compiler identity in both maps and need no authored import.
        let atom = numerics::integer_carrier::FixedInteger::from_decimal_spelling(&name.text)
            .map(symbols::BuiltinTypeAtom::Integer)
            .or_else(|| {
                symbols::BuiltinTypeAtom::ALL
                    .into_iter()
                    .find(|atom| atom.symbol_name() == name.text)
            })
            .ok_or_else(|| {
                Stop::Rejected(format!(
                    "invalid builtin type `{}` in provider application",
                    name.text
                ))
            })?;
        if let Some(carrier) = atom.fixed_integer() {
            self.program.symbols.install_integer_types([carrier]);
        }
        self.program
            .symbols
            .builtin_atom_symbol(atom)
            .map(Some)
            .ok_or(unserved("a builtin type this program does not hold"))
    }

    fn deeper(&mut self) -> Formed<()> {
        self.nodes += 1;
        if self.nodes > NODES {
            return Err(unserved("a static argument too large to be authored"));
        }
        Ok(())
    }

    /// The declaration a graph name stands for among this program's symbols.
    fn symbol(
        &self,
        name: &ProductOperandName,
        path: &str,
        kind: SymbolKind,
    ) -> Formed<SymbolHandle> {
        let symbols = &self.program.symbols;
        let Some(declaration) = name.declaration else {
            // A Build names Product declarations it cannot see while it is
            // typed, so typing leaves the name of one unresolved. It is
            // resolved the way the operand's own path is: as the one type or domain
            // declaration visible from where the name is written. A retained
            // operand has no such position; every name of it is anchored.
            if !self.helper.is_valid() && self.environment.is_none() {
                return Err(unserved(
                    "a static argument name with no declaration anchor",
                ));
            }
            let source = self
                .source
                .ok_or(unserved("a retained operand has no authored lookup scope"))?;
            let (declaration, description) = match kind {
                SymbolKind::Domain => (
                    source.resolve_declaration(
                        symbols,
                        path,
                        name.source_span,
                        ProductOperandRole::Domain,
                    ),
                    "domain",
                ),
                SymbolKind::Machine => (
                    source.resolve_declaration(
                        symbols,
                        path,
                        name.source_span,
                        ProductOperandRole::CheckedMachine,
                    ),
                    "machine",
                ),
                _ => (source.resolve_type(symbols, path, name.source_span), "type"),
            };
            return declaration
                .ok_or_else(|| Stop::Rejected(format!(
                    "static argument `{path}` of this provider choice names no {description} visible here"
                )));
        };
        let declaration = symbols.rejoin_product_occurrence(declaration);
        let at_declaration = |symbol: &SymbolHandle| {
            symbols.symbol_provenance_source_span(*symbol) == Some(declaration)
        };
        let matches = match kind {
            SymbolKind::Domain => {
                let mut domains = self
                    .program
                    .domain_definitions()
                    .iter()
                    .map(|domain| domain.symbol)
                    .filter(at_declaration);
                (domains.next(), domains.next())
            }
            SymbolKind::Machine => {
                let mut machines = self
                    .program
                    .machines()
                    .iter()
                    .filter(|machine| {
                        machine.body_is_present
                            && machine.supply_mode
                                == source_declarations::MachineSupplyMode::CheckedBody
                    })
                    .map(|machine| machine.symbol)
                    .filter(at_declaration);
                (machines.next(), machines.next())
            }
            _ => {
                let mut types = self
                    .program
                    .data_definitions()
                    .iter()
                    .map(|data| data.symbol)
                    .chain(self.program.type_aliases().iter().map(|alias| alias.symbol))
                    .filter(at_declaration);
                (types.next(), types.next())
            }
        };
        match matches {
            (Some(symbol), None) => Ok(symbol),
            (None, _) => Err(unserved(
                "a retained static argument whose declaration has the wrong kind",
            )),
            (Some(_), Some(_)) => Err(unserved(
                "a static argument whose declaration anchor is ambiguous",
            )),
        }
    }

    /// The source position of the helper parameter `name` stands for, when
    /// it stands for one. A name typing resolved carries its declaration; a
    /// bare name typing left unresolved is looked up where the language
    /// resolves it, among the binders of the helper that wrote the request,
    /// and nowhere else.
    fn parameter(&self, name: &ProductOperandName) -> Formed<Option<source_text::SourceSpan>> {
        let symbols = &self.program.symbols;
        if let Some(declaration) = name.declaration {
            let declaration = symbols.rejoin_product_occurrence(declaration);
            let is_parameter = self
                .program
                .data_type_parameters
                .iter()
                .any(|(_, parameter)| {
                    symbols.symbols().nodes().is_valid(parameter.symbol)
                        && symbols.get(parameter.symbol).kind == SymbolKind::TypeParameter
                        && symbols.symbol_provenance_source_span(parameter.symbol)
                            == Some(declaration)
                });
            return Ok(is_parameter.then_some(declaration));
        }
        if name.builtin_type.is_some() || name.builtin_function.is_some() {
            return Ok(None);
        }
        let helper = match self.environment {
            Some(environment) => environment
                .template
                .and_then(|template| self.source?.resolve_author(symbols, template).ok()),
            None => Some(self.helper),
        };
        let Some(machine) = helper.and_then(|helper| self.program.machine_by_symbol(helper)) else {
            return Ok(None);
        };
        let mut binders = self
            .program
            .machine_callable_parameters(machine)
            .into_iter()
            .filter(|parameter| parameter.name.as_str() == name.text);
        match (binders.next(), binders.next()) {
            (Some(binder), None) => Ok(symbols
                .symbol_provenance_source_span(binder.symbol)
                .map(|declaration| symbols.rejoin_product_occurrence(declaration))),
            (None, _) => Ok(None),
            (Some(_), Some(_)) => Err(unserved(
                "a static argument naming two binders of its helper",
            )),
        }
    }

    /// The argument the environment gives the helper parameter `name`
    /// stands for, lowered; `None` when `name` is no parameter of the
    /// helper. A parameter with no environment is open.
    fn supplied(
        &mut self,
        name: &ProductOperandName,
        expected: ExpectedArgument,
    ) -> Formed<Option<Closed>> {
        let Some(parameter) = self.parameter(name)? else {
            return Ok(None);
        };
        let Some(environment) = self.environment else {
            return Err(Stop::Open);
        };
        let symbols = &self.program.symbols;
        let mut bound = environment
            .bindings
            .iter()
            .map(|(_, binding)| binding)
            .filter(|binding| symbols.rejoin_product_occurrence(binding.parameter) == parameter);
        let (Some(binding), None) = (bound.next(), bound.next()) else {
            return Err(unserved(
                "a helper parameter its selection gives no single value",
            ));
        };
        let mut actual = Lower {
            program: self.program,
            source: self.source,
            graph: &environment.graph,
            environment: None,
            helper: SymbolHandle::invalid(),
            selecting_operand: self.selecting_operand,
            nodes: self.nodes,
        };
        actual.argument(binding.argument, expected).map(Some)
    }

    /// One static argument, closed.
    fn argument(
        &mut self,
        handle: Handle<ProductStaticOperand>,
        expected: ExpectedArgument,
    ) -> Formed<Closed> {
        self.deeper()?;
        let graph = self.graph;
        if !graph.operands.is_valid(handle) {
            return Err(unserved("a static argument its request does not hold"));
        }
        let operand = graph.operands.get(handle);
        if operand.projection.is_some() {
            return Err(unserved("a projected static argument"));
        }
        if let Some(literal) = operand.integer.clone() {
            return Ok(Closed::Integer(literal));
        }
        if operand.structural_type.is_valid() {
            return self.ty(operand.structural_type, expected);
        }
        let names = graph.names.span_or_empty(operand.path);
        let name = names
            .last()
            .ok_or(unserved("an empty static argument path"))?;
        if !operand.application.is_valid() && names.len() == 1 {
            return self.bare_name(name, expected);
        }
        let path = join_operand_names(names);
        if expected == ExpectedArgument::Machine {
            if operand.application.is_valid() {
                return Err(unserved(
                    "a static machine argument applied to static arguments",
                ));
            }
            let symbol = self.symbol(name, &path, SymbolKind::Machine)?;
            let path = names
                .iter()
                .map(|part| Identifier::generated(&part.text))
                .collect();
            return Ok(Closed::Machine { symbol, path });
        }
        if !operand.application.is_valid() {
            let symbol = self.symbol(name, &path, SymbolKind::Data)?;
            return self.type_application(symbol, name, Vec::new());
        }
        // Applied data written as a path, `Holder<u64>`.
        let application = graph.applications.get(operand.application);
        if application.member.is_valid() || !application.lifetimes.is_empty() {
            return Err(unserved(
                "a static argument applied at lifetimes or naming a member",
            ));
        }
        let symbol = self.symbol(name, &path, SymbolKind::Data)?;
        let inputs = graph.static_arguments.span_or_empty(application.arguments);
        self.applied_arguments(symbol, name, inputs, Self::argument)
    }

    fn bare_name(
        &mut self,
        name: &ProductOperandName,
        expected: ExpectedArgument,
    ) -> Formed<Closed> {
        if expected == ExpectedArgument::Type
            && let Some(symbol) = self.builtin_type(name)?
        {
            return Ok(Closed::Type(self.named(symbol, name)));
        }
        if name.declaration.is_none() && name.builtin_type.is_none() {
            match name.text.as_str() {
                "true" => return Ok(Closed::Boolean(true)),
                "false" => return Ok(Closed::Boolean(false)),
                _ => {}
            }
        }
        if let Some(supplied) = self.supplied(name, expected)? {
            return Ok(supplied);
        }
        if expected == ExpectedArgument::Machine {
            let symbol = self.symbol(name, &name.text, SymbolKind::Machine)?;
            return Ok(Closed::Machine {
                symbol,
                path: Box::new([Identifier::generated(&name.text)]),
            });
        }
        let symbol = self.symbol(name, &name.text, SymbolKind::Data)?;
        self.type_application(symbol, name, Vec::new())
    }

    /// The data declaration's own telescope gives each nested operand its role.
    /// Both path applications and structural type arguments use this judgment.
    fn applied_arguments<T: Copy>(
        &mut self,
        symbol: SymbolHandle,
        name: &ProductOperandName,
        inputs: &[T],
        read: fn(&mut Self, T, ExpectedArgument) -> Formed<Closed>,
    ) -> Formed<Closed> {
        let parameters = self.program.declaration_type_parameters(symbol);
        if parameters.len() != inputs.len() {
            return Err(Stop::Rejected(format!(
                "static type `{}` needs {} arguments, received {}",
                name.text,
                parameters.len(),
                inputs.len()
            )));
        }
        if inputs.is_empty() {
            return self.type_application(symbol, name, Vec::new());
        }
        let parameters = parameters.to_vec();
        let arguments = self.closed_arguments(&parameters, name, inputs, read)?;
        self.type_application(symbol, name, arguments)
    }

    fn closed_arguments<T: Copy>(
        &mut self,
        parameters: &[crate::source_state::data::TypeParameter],
        name: &ProductOperandName,
        inputs: &[T],
        read: fn(&mut Self, T, ExpectedArgument) -> Formed<Closed>,
    ) -> Formed<Vec<TypeReferenceHandle>> {
        if parameters.len() != inputs.len() {
            return Err(Stop::Rejected(format!(
                "static type `{}` needs {} arguments, received {}",
                name.text,
                parameters.len(),
                inputs.len()
            )));
        }
        let mut arguments = Vec::with_capacity(inputs.len());
        for (&input, parameter) in inputs.iter().zip(parameters) {
            let closed = read(
                self,
                input,
                ExpectedArgument::from_parameter(&parameter.kind),
            )?;
            let argument = bound(self.program, parameter, closed)?;
            arguments.push(
                self.program
                    .static_operand_type_reference(&argument)
                    .map_err(unserved)?,
            );
        }
        Ok(arguments)
    }

    fn nominal(
        &mut self,
        node: TypeReferenceNode,
        symbol: SymbolHandle,
        name: &ProductOperandName,
    ) -> TypeReferenceHandle {
        use crate::source_state::types::{ProductTypeInput, TypeOperandOrigin};
        let reference = self.program.type_reference_table.insert(node);
        if matches!(
            self.program.symbols.get(symbol).kind,
            SymbolKind::Data | SymbolKind::TypeAlias
        ) {
            self.program.type_reference_table.set_operand_origin(
                reference,
                TypeOperandOrigin::ProductInput(std::sync::Arc::new(ProductTypeInput {
                    operand: self.selecting_operand,
                    occurrence: name.source_span,
                    declaration: symbol,
                })),
            );
        }
        reference
    }

    fn named(&mut self, symbol: SymbolHandle, name: &ProductOperandName) -> TypeReferenceHandle {
        self.nominal(
            TypeReferenceNode::Named {
                symbol,
                name: Identifier::generated(&name.text),
            },
            symbol,
            name,
        )
    }

    fn applied(
        &mut self,
        symbol: SymbolHandle,
        name: &ProductOperandName,
        arguments: Vec<TypeReferenceHandle>,
    ) -> TypeReferenceHandle {
        let arguments = self
            .program
            .type_reference_table
            .insert_type_reference_handles(arguments);
        self.nominal(
            TypeReferenceNode::Generic {
                base_symbol: symbol,
                base_name: Identifier::generated(&name.text),
                lifetime_arguments: Vec::new(),
                arguments,
            },
            symbol,
            name,
        )
    }

    fn ty(
        &mut self,
        handle: Handle<ProductOperandType>,
        expected: ExpectedArgument,
    ) -> Formed<Closed> {
        self.deeper()?;
        let graph = self.graph;
        if !graph.types.is_valid(handle) {
            return Err(unserved("a static type its request does not hold"));
        }
        match graph.types.get(handle) {
            ProductOperandType::Unit => Ok(Closed::Type(
                self.program
                    .type_reference_table
                    .insert(TypeReferenceNode::Unit),
            )),
            ProductOperandType::Named(name) => {
                let name = graph.names.get(*name);
                self.bare_name(name, expected)
            }
            ProductOperandType::Generic {
                name,
                lifetimes,
                arguments,
            } => {
                if !lifetimes.is_empty() {
                    return Err(unserved("a static type applied at lifetimes"));
                }
                let name = graph.names.get(*name);
                let symbol = self.symbol(name, &name.text, SymbolKind::Data)?;
                let inputs = graph.type_arguments.span_or_empty(*arguments);
                self.applied_arguments(symbol, name, inputs, Self::ty)
            }
            ProductOperandType::Array { element, length } => {
                let element = *element;
                let length = match length {
                    ProductArrayLength::Literal(length) => *length,
                    ProductArrayLength::Parameter(name) => {
                        let name = graph.names.get(*name);
                        let Some(Closed::Integer(literal)) =
                            self.supplied(name, ExpectedArgument::Value)?
                        else {
                            return Err(unserved(
                                "an array extent that is not a literal or a helper's value",
                            ));
                        };
                        literal
                            .value_u64()
                            .and_then(|length| usize::try_from(length).ok())
                            .ok_or(unserved("an array extent outside the host's range"))?
                    }
                    ProductArrayLength::Expression(_) | ProductArrayLength::Call(_) => {
                        return Err(unserved("a computed array extent"));
                    }
                };
                let Closed::Type(element_type) = self.ty(element, ExpectedArgument::Type)? else {
                    return Err(Stop::Rejected(
                        "an array element in a Product operand must be a type".into(),
                    ));
                };
                Ok(Closed::Type(self.program.type_reference_table.insert(
                    TypeReferenceNode::FixedArray {
                        element_type,
                        length: FixedArrayLength::Literal(length),
                    },
                )))
            }
            ProductOperandType::Constrained { base, constraints } => {
                self.qualified_type(*base, *constraints)
            }
            ProductOperandType::CanonicalConst(_)
            | ProductOperandType::ConstExpression(_)
            | ProductOperandType::Reference { .. }
            | ProductOperandType::Slice(_)
            | ProductOperandType::Dynamic { .. }
            | ProductOperandType::Invalid => Err(unserved(
                "a static type that is not a builtin type, data or a fixed array of those",
            )),
        }
    }
}

fn join_operand_names(names: &[ProductOperandName]) -> String {
    let mut capacity = names.iter().map(|part| part.text.len()).sum::<usize>();
    if names.len() > 1 {
        capacity += (names.len() - 1) * 2;
    }
    let mut joined = String::with_capacity(capacity);
    for (index, part) in names.iter().enumerate() {
        if index > 0 {
            joined.push_str("::");
        }
        joined.push_str(&part.text);
    }
    joined
}

/// The argument a parameter of kind `kind` is given by `closed`, checked
/// against the kind: a type for a type parameter, and for a value parameter
/// a literal of its declared type. A suffixed literal keeps its type
/// (numeric_values.md, "Literal landing and destinations": "An incompatible
/// destination rejects rather than erasing the suffix").
fn bound(
    program: &TypedTrees,
    parameter: &crate::source_state::data::TypeParameter,
    closed: Closed,
) -> Formed<StaticMachineArgument> {
    let name = parameter.name.as_str();
    match (&parameter.kind, closed) {
        (TypeParameterKind::Type, Closed::Type(reference)) => Ok(StaticMachineArgument {
            type_reference: reference,
            ..StaticMachineArgument::default()
        }),
        (TypeParameterKind::Const { type_reference }, Closed::Integer(literal)) => {
            let landed_type = program
                .primitive_type_reference(*type_reference)
                .and_then(PrimitiveType::computational_integer)
                .ok_or(unserved(
                    "a value parameter that is not a fixed-width integer or a Boolean",
                ))?;
            let landing = numeric_literals::IntegerLanding {
                landed_type,
                domain: numerics::arithmetic::ArithmeticDomain::Exact,
            };
            let fits = literal
                .value_i64()
                .map(i128::from)
                .or_else(|| literal.value_u64().map(i128::from))
                .is_some_and(|value| landed_type.admits_i128(value));
            let literal = match literal.landing() {
                None if fits => literal.with_landing(landing),
                Some(stated) if stated == landing && fits => literal,
                _ => {
                    return Err(Stop::Rejected(format!(
                        "this application gives the value parameter `{name}` of type `{landed_type}` the literal `{literal}`, which is not a value of that type"
                    )));
                }
            };
            Ok(StaticMachineArgument {
                const_literal: Some(literal),
                ..StaticMachineArgument::default()
            })
        }
        (TypeParameterKind::Const { type_reference }, Closed::Boolean(value))
            if program.primitive_type_reference(*type_reference) == Some(PrimitiveType::Bool) =>
        {
            Ok(StaticMachineArgument {
                path: Box::new([Identifier::generated(if value { "true" } else { "false" })]),
                ..StaticMachineArgument::default()
            })
        }
        (TypeParameterKind::Machine { .. }, Closed::Machine { symbol, path }) => {
            Ok(StaticMachineArgument {
                symbol,
                path,
                ..StaticMachineArgument::default()
            })
        }
        (TypeParameterKind::Type, _) => Err(Stop::Rejected(format!(
            "this application gives the type parameter `{name}` a value"
        ))),
        (TypeParameterKind::Const { .. }, _) => Err(Stop::Rejected(format!(
            "this application gives the value parameter `{name}` something that is not a value of its type"
        ))),
        (TypeParameterKind::Machine { .. }, _) => Err(Stop::Rejected(format!(
            "this application gives the machine parameter `{name}` something that is not a machine"
        ))),
        (
            TypeParameterKind::Value { .. }
            | TypeParameterKind::Proof { .. }
            | TypeParameterKind::Implementation
            | TypeParameterKind::Proposition { .. },
            _,
        ) => Err(unserved(
            "a slot or provider with a runtime-value, proof, implementation or proposition parameter",
        )),
    }
}

/// Forms the application `operand` describes and keeps it with the program.
/// `Ok(None)`: the request as authored names a helper parameter and has no
/// environment yet, so there is no application to keep; its shape was
/// checked.
///
/// `retained` is the declaration itself when the operand was handed over by
/// the package that made the choice: its path was resolved there, and here
/// the declaration is the one its anchor found again.
pub(super) fn form(
    program: &mut TypedTrees,
    source: OperandSource<'_>,
    operand: &ProductDeclarationOperand,
    role: ProductOperandRole,
    author: SymbolHandle,
    environment: Option<&ProductStaticEnvironment>,
    demand: ProductApplicationDemand,
) -> Formed<Option<Handle<ProductOperandApplication>>> {
    let (source, retained) = match source {
        OperandSource::Authored(source) => (Some(source), None),
        OperandSource::Retained(declaration) => (None, Some(declaration)),
    };
    let Some(graph) = operand.application.as_deref() else {
        return Ok(None);
    };
    if !matches!(
        role,
        ProductOperandRole::BoundarySubject
            | ProductOperandRole::RootGrantSubject
            | ProductOperandRole::Provider
            | ProductOperandRole::Requirement
            | ProductOperandRole::TestRequirement
    ) {
        return Err(unserved(
            "an applied operand that is not a slot, provider or requirement",
        ));
    }
    if let Some(existing) = program.prepared_product_operand(operand, environment, author, role) {
        return Ok(Some(existing));
    }
    if !graph.operands.is_valid(graph.root) {
        return Err(unserved("an applied operand with no root"));
    }
    let root = graph.operands.get(graph.root);
    if !graph.applications.is_valid(root.application) {
        return Err(unserved("an applied operand with no argument list"));
    }
    let application = graph.applications.get(root.application);
    if !application.lifetimes.is_empty()
        || application.member.is_valid() != (role == ProductOperandRole::TestRequirement)
    {
        return Err(unserved(if role == ProductOperandRole::TestRequirement {
            "a test group without its exact member of a concrete trait application"
        } else {
            "a slot or provider applied at lifetimes or naming a member"
        }));
    }
    let declaration = match retained {
        Some(declaration) => Some(declaration),
        None => source
            .ok_or(unserved("an authored operand has no declaration lookup scope"))?
            .resolve_declaration(&program.symbols, &operand.path, operand.source_span, role),
    }
    .ok_or_else(|| {
        Stop::Rejected(format!(
            "cannot select provider operand `{}` here; it must name one visible declaration of the required kind",
            operand.path
        ))
    })?;
    let designated_role = role;
    let role = program
        .product_operand_declaration_role(Some(role), declaration)
        .map_err(unserved)?
        .ok_or(unserved("a Product application with no declaration role"))?;
    let mut test_owner_symbol = None;
    let (declaration_parameters, lifetimes) = match role {
        ProductOperandRole::TestRequirement => {
            let (owner, requirement) = program
                .trait_machine_signature(declaration)
                .filter(|(owner, requirement)| !owner.is_boundary && requirement.symbol == declaration)
                .ok_or(unserved("a test group without an exact ordinary trait requirement"))?;
            if !requirement.type_parameters.is_empty() || !requirement.lifetime_parameters.is_empty() {
                return Err(unserved("a test group requirement with open machine parameters"));
            }
            test_owner_symbol = Some(owner.symbol);
            (owner.type_parameters, owner.lifetime_parameters.len())
        }
        ProductOperandRole::Requirement => program
            .trait_machine_signature(declaration)
            .filter(|(owner, requirement)| owner.is_boundary && requirement.symbol == declaration)
            .ok_or(unserved("an applied requirement with no exact boundary declaration"))
            .and_then(|(owner, requirement)| {
                if !owner.type_parameters.is_empty() || !owner.lifetime_parameters.is_empty() {
                    return Err(unserved("a requirement without its complete declaring trait application"));
                }
                Ok((requirement.type_parameters, requirement.lifetime_parameters.len()))
            })?,
        ProductOperandRole::BoundarySubject => program
            .trait_definition_by_symbol(declaration)
            .map(|definition| {
                (
                    definition.type_parameters,
                    definition.lifetime_parameters.len(),
                )
            })
            .ok_or(unserved("an applied slot that is not a boundary trait"))?,
        _ => program
            .conformance_by_symbol(declaration)
            .map(|definition| {
                (
                    definition.type_parameters,
                    definition.lifetime_parameters.len(),
                )
            })
            .ok_or_else(|| {
                Stop::Rejected(format!(
                    "provider selection `{}` is not a static operation record from a named implementation; a data type is not a provider value",
                    operand.path
                ))
            })?,
    };
    if lifetimes != 0 {
        return Err(unserved(
            "an applied slot or provider with lifetime parameters",
        ));
    }
    let arguments = graph.static_arguments.span_or_empty(application.arguments);
    let parameter_slice = program
        .data_type_parameters
        .span_or_empty(declaration_parameters);
    if parameter_slice.len() != arguments.len() {
        return Err(Stop::Rejected(format!(
            "`{}` takes {} static argument(s) and this provider choice gives it {}: an application supplies its complete argument tuple",
            operand.path,
            parameter_slice.len(),
            arguments.len()
        )));
    }
    let mut closed = Vec::with_capacity(arguments.len());
    if !arguments.is_empty() {
        let parameters = parameter_slice.to_vec();
        let helper = if retained.is_some() {
            SymbolHandle::invalid()
        } else {
            author
        };
        for (parameter, &argument) in parameters.iter().zip(arguments) {
            let mut lower = Lower {
                program,
                source,
                graph,
                environment,
                helper,
                selecting_operand: operand.source_span,
                nodes: 0,
            };
            let argument =
                lower.argument(argument, ExpectedArgument::from_parameter(&parameter.kind))?;
            closed.push(bound(program, parameter, argument)?);
        }
    }
    let whole = StaticMachineArgument {
        symbol: declaration,
        path: Box::new([Identifier::generated(&operand.path)]),
        application: Some(Box::new(StaticSymbolApplication {
            member: Handle::invalid(),
            lifetime_arguments: Box::default(),
            arguments: closed.into_boxed_slice(),
        })),
        ..StaticMachineArgument::default()
    };
    let closed_arguments = whole
        .application
        .as_deref()
        .map_or(&[][..], |application| &application.arguments);
    let mut scope = if role == ProductOperandRole::Requirement {
        let (owner, _) = program
            .trait_machine_signature(declaration)
            .ok_or(unserved("an applied requirement lost its declaring trait"))?;
        AppliedTraitScope::abstract_scope(owner).environment()
    } else {
        let unformed = |_| unserved("an application whose arguments have no type form");
        let references = closed_arguments
            .iter()
            .map(|argument| program.static_operand_type_reference_in_scope(argument, author))
            .collect::<Result<Vec<_>, _>>()
            .map_err(unformed)?;
        let incomplete = unserved("an application with no complete trait scope");
        match role {
            ProductOperandRole::BoundarySubject | ProductOperandRole::TestRequirement => {
                let definition = program
                    .trait_definition_by_symbol(test_owner_symbol.unwrap_or(declaration))
                    .ok_or(unserved("a Product application with no declaring trait"))?;
                AppliedTraitScope::new(
                    program,
                    definition,
                    TraitApplicationArguments {
                        lexical_owner: author,
                        enclosing_data_applications: &[],
                        arguments: &references,
                        lifetimes: &[],
                    },
                )
                .map(|scope| scope.environment())
            }
            _ => {
                let definition = program
                    .conformance_by_symbol(declaration)
                    .ok_or(unserved("an applied provider with no declaration"))?;
                AppliedTraitScope::from_conformance_application(
                    program,
                    definition,
                    TraitApplicationArguments {
                        lexical_owner: author,
                        enclosing_data_applications: &[],
                        arguments: &references,
                        lifetimes: &[],
                    },
                )
                .map(|scope| scope.environment())
            }
        }
        .ok_or(incomplete)?
    };
    let requirement = matches!(
        role,
        ProductOperandRole::Requirement | ProductOperandRole::TestRequirement
    );
    let local_arguments = if role == ProductOperandRole::Requirement {
        closed_arguments
    } else {
        &[]
    };
    let supplying = program.expression_table.retain_static_machine_application(
        declaration,
        Identifier::generated(&operand.path),
        if requirement {
            local_arguments
        } else {
            std::slice::from_ref(&whole)
        },
    );
    let retained = program
        .expression_table
        .static_machine_application_mut(supplying);
    retained.binding_declaration = declaration;
    retained.lexical_owner = author;
    let scope_head = test_owner_symbol.unwrap_or(declaration);
    scope.retain_product_head(supplying, author, scope_head);
    if role == ProductOperandRole::BoundarySubject {
        prepare_boundary_requirements(program, &scope, author)?;
    }
    let selected = if requirement {
        use crate::static_operand_binding::{
            Stop as RequirementStop, prepare_requirement_in_scope,
        };
        prepare_requirement_in_scope(program, &scope, declaration, supplying, local_arguments)
            .map_err(|stop| match stop {
                RequirementStop::Unserved(reason) => Stop::Unserved(reason),
                RequirementStop::Rejected(reason) => Stop::Rejected(reason),
                RequirementStop::Defect(reason) => {
                    Stop::Rejected(format!("Product requirement preparation defect: {reason}"))
                }
            })?
            .ok_or(unserved(
                "a requirement application with no canonical closed header",
            ))?
    } else {
        declaration
    };
    let scope = scope.retain(program).map_err(unserved)?;
    Ok(Some(program.retain_product_operand_application(
        ProductOperandApplication {
            operand: operand.clone(),
            environment: environment.cloned().map(std::sync::Arc::new),
            owner: author,
            role: Some(designated_role),
            declaration: selected,
            declaration_parameters,
            declaration_lifetime_count: 0,
            demand,
            argument: whole,
            input_selections: Default::default(),
            scope,
            supplying_application: supplying,
            implementation: None,
        },
    )))
}

/// A selected service owes every requirement in its complete parent graph.
/// Prepare concrete receiving headers here; the ordinary schema and body
/// judgments still check all rows, including locally generic requirements.
fn prepare_boundary_requirements(
    program: &mut TypedTrees,
    root: &crate::source_state::trait_definition::TraitApplicationEnvironment,
    author: SymbolHandle,
) -> Formed<()> {
    let mut pending = vec![root.clone()];
    let mut visited = VisitedIdentitySet::new();
    let mut requirements = Vec::new();
    while let Some(environment) = pending.pop() {
        let scope = environment.scope(program).ok_or(unserved(
            "selected service lost its complete trait application",
        ))?;
        let identity = scope.application_identity(program).ok_or(unserved(
            "selected service has no canonical trait application",
        ))?;
        if !visited.insert(identity) {
            continue;
        }
        requirements.extend(
            program
                .trait_machine_signatures(scope.declaration)
                .iter()
                .filter(|signature| {
                    program
                        .state_signature_type_parameters(signature)
                        .is_empty()
                })
                .map(|signature| (signature.symbol, signature.name.clone())),
        );
        pending.extend(
            scope
                .parent_scopes(program)
                .map_err(unserved)?
                .into_iter()
                .map(|parent| parent.environment()),
        );
        for (requirement, name) in requirements.drain(..) {
            let application =
                program
                    .expression_table
                    .retain_static_machine_application(requirement, name, &[]);
            let row = program
                .expression_table
                .static_machine_application_mut(application);
            row.lexical_owner = author;
            row.binding_declaration = requirement;
            crate::static_operand_binding::prepare_requirement_in_scope(
                program,
                &environment,
                requirement,
                application,
                &[],
            )
            .map_err(|stop| match stop {
                crate::static_operand_binding::Stop::Unserved(reason) => Stop::Unserved(reason),
                crate::static_operand_binding::Stop::Rejected(reason) => Stop::Rejected(reason),
                crate::static_operand_binding::Stop::Defect(reason) => {
                    Stop::Rejected(reason.into())
                }
            })?;
        }
    }
    Ok(())
}

const INLINE_VISITED_IDENTITY_LIMIT: usize = 16;

enum VisitedIdentitySet {
    Inline {
        entries: [crate::type_identity::TypeIdentityId; INLINE_VISITED_IDENTITY_LIMIT],
        count: usize,
    },
    Spilled {
        slots: Vec<Option<crate::type_identity::TypeIdentityId>>,
        occupied_count: usize,
    },
}

fn visited_identity_hash(identity: crate::type_identity::TypeIdentityId) -> usize {
    let mut mixed = identity
        .storage_index()
        .map_or(0u64, |storage_index| (storage_index as u64) + 1);
    mixed ^= mixed >> 16;
    let low = mixed & 4_294_967_295u64;
    mixed ^= low << 11;
    mixed ^= mixed >> 19;
    mixed as usize
}

impl VisitedIdentitySet {
    fn new() -> Self {
        Self::Inline {
            entries: [crate::type_identity::TypeIdentityId::default();
                INLINE_VISITED_IDENTITY_LIMIT],
            count: 0,
        }
    }

    fn insert(&mut self, identity: crate::type_identity::TypeIdentityId) -> bool {
        match self {
            Self::Inline { entries, count } => {
                for existing in &entries[..*count] {
                    if *existing == identity {
                        return false;
                    }
                }
                if *count < INLINE_VISITED_IDENTITY_LIMIT {
                    entries[*count] = identity;
                    *count += 1;
                    return true;
                }
                let mut slots = vec![None; 64];
                for existing in &entries[..*count] {
                    insert_visited_identity_slot(&mut slots, *existing);
                }
                let inserted = insert_visited_identity_slot(&mut slots, identity);
                let occupied_count = *count + usize::from(inserted);
                *self = Self::Spilled {
                    slots,
                    occupied_count,
                };
                inserted
            }
            Self::Spilled {
                slots,
                occupied_count,
            } => {
                if (*occupied_count + 1) * 10 >= slots.len() * 7 {
                    let mut grown = vec![None; slots.len() * 2];
                    for existing in slots.iter().copied().flatten() {
                        insert_visited_identity_slot(&mut grown, existing);
                    }
                    *slots = grown;
                }
                let inserted = insert_visited_identity_slot(slots, identity);
                if inserted {
                    *occupied_count += 1;
                }
                inserted
            }
        }
    }
}

fn insert_visited_identity_slot(
    slots: &mut [Option<crate::type_identity::TypeIdentityId>],
    identity: crate::type_identity::TypeIdentityId,
) -> bool {
    let mask = slots.len() - 1;
    let mut slot_index = visited_identity_hash(identity) & mask;
    loop {
        match slots[slot_index] {
            None => {
                slots[slot_index] = Some(identity);
                return true;
            }
            Some(existing) if existing == identity => return false,
            Some(_) => slot_index = (slot_index + 1) & mask,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn visited_identity_set_handles_inline_spill_and_growth() {
        let table = crate::type_identity::TypeIdentityTable::default();
        let identities: Vec<crate::type_identity::TypeIdentityId> = (0..80)
            .map(|item_index| table.intern(&format!("trait-app::{item_index}")))
            .collect();
        let mut visited = VisitedIdentitySet::new();
        for &identity in identities.iter().rev() {
            assert!(visited.insert(identity));
            assert!(!visited.insert(identity));
        }
        for &identity in &identities {
            assert!(!visited.insert(identity));
        }
    }

    #[test]
    fn deferred_builtin_type_names_keep_the_selected_binders_type_role() {
        let mut builder = crate::source_symbols::SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, symbols::SymbolNameRef::Static("root"));
        builder.insert_children(root, crate::source_symbols::builtin_type_symbols());
        let mut program = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        for name in ["u32", "u13", "u0"] {
            let mut graph = ProductStaticOperandGraph::default();
            let path = graph.names.insert_many([ProductOperandName {
                text: name.into(),
                ..Default::default()
            }]);
            let operand = graph.operands.insert(ProductStaticOperand {
                path,
                ..Default::default()
            });
            let mut lower = Lower {
                program: &mut program,
                source: None,
                graph: &graph,
                environment: None,
                helper: SymbolHandle::invalid(),
                selecting_operand: Default::default(),
                nodes: 0,
            };
            match lower.argument(operand, ExpectedArgument::Type) {
                Ok(Closed::Type(reference)) if name != "u0" => {
                    let TypeReferenceNode::Named { symbol, .. } =
                        lower.program.type_reference_table.type_reference(reference)
                    else {
                        panic!("a builtin retains its resolved type symbol");
                    };
                    assert_eq!(lower.program.symbols.name(*symbol), name);
                    assert!(lower.program.symbols.builtin_type_atom(*symbol).is_some());
                }
                Err(Stop::Rejected(reason)) if name == "u0" => {
                    assert!(reason.contains("invalid builtin type"), "{reason}");
                }
                _ => panic!("unexpected static type outcome for {name}"),
            }
        }
    }
}
