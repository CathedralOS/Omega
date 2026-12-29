// Lowers value-indexed `data` declarations to native inductive families and builds their constructors and induction principles.

//! A value-indexed `data` declaration as a unified native inductive family.
//!
//! This module lowers a description of a value-indexed declaration such as
//!
//! ```text
//! data Vector<Length: u64, Total: u64> requires ... {
//!     case Nil;
//!     case Cons(previous: u64, previous_total: u64, head: u64,
//!               tail [erased]: Vector<previous, previous_total>);
//! }
//! ```
//!
//! directly to a native inductive family via [`declare_inductive_family`],
//! builds constructor applications, and builds induction principles over an
//! invariant of the index using the native recursor `I.rec`. This module adds
//! no kernel rule and no assumption; the kernel checks every declaration it
//! emits and every term it returns.
//!
//! The encoding, in kernel types:
//!
//! - The index type (`index_type_decl`) is a definition over the uniform
//!   parameters returning the right-nested `Sigma` of the index field domains,
//!   or the boxed unit `Box(Empty -> Empty)` when there are no indices.
//! - The inductive type former `I` has type
//!   `Π(uniform_params...). Π(idx : index_type_decl uniform_params...). Type family_level`,
//!   where `family_level` is the maximum of `0`, the index level, and the sort
//!   levels of all shared fields, payload fields, and constraints.
//! - Each case `c` becomes constructor `C_c` of type
//!   `Π(uniform_params...). Π(shared_fields...). Π(payload...). Π(constraints). Π(children...). I uniform_params... out_index`.
//! - Induction over `invariant : index_type -> Type result_level` applies
//!   `I.rec[levels..., result_level]` directly with motive
//!   `λidx. λ_. invariant idx` and one minor premise per case forwarding to its
//!   lemma, adding zero auxiliary declarations.
//!
//! Every field domain, constraint and child index is a closed term chosen by
//! the caller. Fields and binders are named by dense numbers (`u32`); this
//! crate does not depend on the compiler's symbol table. With parameters, each
//! non-parameter field and payload domain is a function of all parameters
//! (`\(parameters). domain`); a constraint is a function of the parameters,
//! the shared fields that are not parameters, and the case's payload fields,
//! in that order; a child index function also takes those arguments and
//! returns the index. A shared field whose name is a parameter's name stores
//! that parameter in every constructor, making a non-uniform type argument an
//! index. The other, uniform, parameters stay as native inductive parameters.

use crate::conversion::{Budget, DEFAULT_CONVERSION_STEPS, weak_head_normalize};
use crate::inductive::declare_inductive_family;
use crate::signature::{Declaration, Signature};
use crate::substitution::{shift, substitute, universe_parameter_arity};
use crate::term::{Level, Sort, Term, TermArena, TermHandle, level_leq};
use crate::typing::{Context, CoreError, infer_type};

/// A named field, payload field or parameter and its closed domain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IndexedField {
    pub name: u32,
    pub domain: TermHandle,
}

/// One constructor case.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndexedCase {
    /// The fields only this case stores, in order.
    pub payload: Vec<IndexedField>,
    /// A closed function from the parameters, the shared non-parameter
    /// fields and the payload to the type of the case's constraint proof.
    pub constraints: TermHandle,
    /// One closed function per recursive field, from the same arguments to
    /// the index that child must have.
    pub child_indices: Vec<TermHandle>,
}

/// A value-indexed data declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndexedData {
    /// Every type parameter, with its sort. Domains of the other fields are
    /// functions of all of them.
    pub parameters: Vec<IndexedField>,
    /// The fields every constructor stores, in order. A field named like a
    /// parameter stores that parameter.
    pub fields: Vec<IndexedField>,
    /// The names of the fields forming the index, in index order.
    pub indices: Vec<u32>,
    pub cases: Vec<IndexedCase>,
    /// The universe parameters the domains and constraints may use.
    pub level_arity: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IndexedDataError {
    Kernel(CoreError),
    Malformed(&'static str),
}

impl From<CoreError> for IndexedDataError {
    fn from(error: CoreError) -> Self {
        Self::Kernel(error)
    }
}

impl std::fmt::Display for IndexedDataError {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(output, "{self:?}")
    }
}

impl std::error::Error for IndexedDataError {}

/// A value-indexed family declared as a native inductive in the caller's signature.
#[derive(Clone, Debug)]
pub struct DeclaredIndexedData {
    pub data: IndexedData,
    /// Declaration index of `index_type : Π(uniform_params...). Type index_level`.
    pub index_type_decl: u32,
    /// Declaration index of the native inductive `I`.
    /// Constructors `C_0..C_{k-1}` sit at `inductive + 1 .. inductive + k`,
    /// and recursor `I.rec` sits at `inductive + 1 + k`.
    pub inductive: u32,
    /// Universe level of the inductive family.
    pub family_level: Level,
    /// Number of uniform parameters of the inductive family.
    pub uniform_param_count: u32,
}

/// The family instantiated at actual uniform parameters and universe levels.
#[derive(Clone, Debug)]
pub struct IndexedInstance<'a> {
    pub declared: &'a DeclaredIndexedData,
    /// One actual per uniform parameter, in parameter order.
    pub uniform: Vec<TermHandle>,
    /// `index_type_decl[levels] uniform...`.
    pub index_type: TermHandle,
    /// Universe levels `[u_0, ..., u_{level_arity - 1}]` for the family.
    pub levels: Vec<Level>,
}

/// The values of one constructor application.
#[derive(Clone, Copy, Debug)]
pub struct ConstructorArguments<'a> {
    pub case: usize,
    /// One value per shared field.
    pub fields: &'a [TermHandle],
    /// One value per payload field of the case.
    pub payload: &'a [TermHandle],
    /// A proof of the case's constraints at these values.
    pub constraints: TermHandle,
    /// One indexed tree per child index, in order.
    pub children: &'a [TermHandle],
}

/// A constructor's value of type `I[levels] uniform... index`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IndexedValue {
    /// The index tuple the value has.
    pub index: TermHandle,
    pub value: TermHandle,
}

/// An induction over an invariant of the index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IndexedInduction {
    /// `\i. \t. I.rec(...)`, of type `theorem_type`.
    pub theorem: TermHandle,
    /// `(i : index_type) -> I[levels] uniform... i -> invariant(i)`.
    pub theorem_type: TermHandle,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Key {
    Named(u32),
    Internal(usize),
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct SchemeHandle(arena::Handle<SchemeNode>);

#[derive(Default)]
enum SchemeNode {
    Closed(TermHandle),
    /// A domain function of all parameters, applied to their actuals.
    ParameterDomain(TermHandle, u32, u32),
    Var(Key),
    Universe(Level),
    #[default]
    Empty,
    Pi(Key, SchemeHandle, SchemeHandle),
    Lam(Key, SchemeHandle, SchemeHandle),
    Sigma(Key, SchemeHandle, SchemeHandle),
    App(SchemeHandle, SchemeHandle),
    Pair(SchemeHandle, SchemeHandle),
    Boxed(SchemeHandle),
    BoxIntro(SchemeHandle, SchemeHandle),
}

#[derive(Default)]
struct SchemeArena {
    nodes: arena::Arena<SchemeNode>,
    parameters: Vec<SchemeHandle>,
}

impl SchemeArena {
    fn push(&mut self, node: SchemeNode) -> SchemeHandle {
        SchemeHandle(self.nodes.insert(node))
    }

    fn closed(&mut self, term: TermHandle) -> SchemeHandle {
        self.push(SchemeNode::Closed(term))
    }

    fn var(&mut self, key: Key) -> SchemeHandle {
        self.push(SchemeNode::Var(key))
    }

    fn universe(&mut self, level: Level) -> SchemeHandle {
        self.push(SchemeNode::Universe(level))
    }

    fn empty(&mut self) -> SchemeHandle {
        self.push(SchemeNode::Empty)
    }

    fn parameter_domain(
        &mut self,
        function: TermHandle,
        arguments: impl IntoIterator<Item = SchemeHandle>,
    ) -> SchemeHandle {
        let start = u32::try_from(self.parameters.len()).expect("scheme parameter range fits");
        self.parameters.extend(arguments);
        let parameter_count = u32::try_from(self.parameters.len() - start as usize)
            .expect("scheme parameter count fits");
        self.push(SchemeNode::ParameterDomain(
            function,
            start,
            parameter_count,
        ))
    }

    fn app(&mut self, function: SchemeHandle, argument: SchemeHandle) -> SchemeHandle {
        self.push(SchemeNode::App(function, argument))
    }

    fn pair(&mut self, first: SchemeHandle, second: SchemeHandle) -> SchemeHandle {
        self.push(SchemeNode::Pair(first, second))
    }

    fn lam(&mut self, key: Key, domain: SchemeHandle, body: SchemeHandle) -> SchemeHandle {
        self.push(SchemeNode::Lam(key, domain, body))
    }

    fn pi(&mut self, key: Key, domain: SchemeHandle, codomain: SchemeHandle) -> SchemeHandle {
        self.push(SchemeNode::Pi(key, domain, codomain))
    }

    fn sigma(&mut self, key: Key, domain: SchemeHandle, codomain: SchemeHandle) -> SchemeHandle {
        self.push(SchemeNode::Sigma(key, domain, codomain))
    }

    fn boxed(&mut self, inner: SchemeHandle) -> SchemeHandle {
        self.push(SchemeNode::Boxed(inner))
    }

    fn box_intro(&mut self, ty_term: SchemeHandle, value_term: SchemeHandle) -> SchemeHandle {
        self.push(SchemeNode::BoxIntro(ty_term, value_term))
    }

    fn lower(
        &self,
        root: SchemeHandle,
        arena: &mut TermArena,
        scope: &mut Vec<Key>,
    ) -> Result<TermHandle, IndexedDataError> {
        let node = match self.nodes.get(root.0) {
            SchemeNode::Closed(term) => return Ok(*term),
            SchemeNode::ParameterDomain(function, start, len) => {
                let mut result = *function;
                let end = (*start as usize) + (*len as usize);
                for parameter in &self.parameters[*start as usize..end] {
                    let actual = self.lower(*parameter, arena, scope)?;
                    let crate::KernelTerm::Lambda { body, .. } = arena.node(result) else {
                        return Err(IndexedDataError::Malformed(
                            "a field domain is not a function of every parameter",
                        ));
                    };
                    result = substitute(arena, body.handle(), actual);
                }
                return Ok(result);
            }
            SchemeNode::Var(key) => Term::Variable(
                scope
                    .iter()
                    .rposition(|bound_key| bound_key == key)
                    .map(|position| (scope.len() - 1 - position) as u32)
                    .ok_or(IndexedDataError::Malformed(
                        "a field is used outside the binders that bind it",
                    ))?,
            ),
            SchemeNode::Universe(level) => Term::Sort(Sort::Type(level.clone())),
            SchemeNode::Empty => Term::Empty,
            SchemeNode::Pi(key, domain_term, body_term)
            | SchemeNode::Lam(key, domain_term, body_term)
            | SchemeNode::Sigma(key, domain_term, body_term) => {
                let domain = self.lower(*domain_term, arena, scope)?;
                scope.push(*key);
                let body = self.lower(*body_term, arena, scope);
                scope.pop();
                let body = body?;
                if let SchemeNode::Pi(..) = self.nodes.get(root.0) {
                    Term::Pi {
                        domain,
                        codomain: body,
                    }
                } else if let SchemeNode::Lam(..) = self.nodes.get(root.0) {
                    Term::Lambda { domain, body }
                } else {
                    Term::Sigma {
                        domain,
                        codomain: body,
                    }
                }
            }
            SchemeNode::App(function, argument) => Term::Apply {
                function: self.lower(*function, arena, scope)?,
                argument: self.lower(*argument, arena, scope)?,
            },
            SchemeNode::Pair(first, second) => Term::Pair {
                first: self.lower(*first, arena, scope)?,
                second: self.lower(*second, arena, scope)?,
            },
            SchemeNode::Boxed(inner) => Term::Box {
                ty: self.lower(*inner, arena, scope)?,
            },
            SchemeNode::BoxIntro(ty_term, value_term) => Term::BoxIntro {
                ty: self.lower(*ty_term, arena, scope)?,
                value: self.lower(*value_term, arena, scope)?,
            },
        };
        Ok(arena.insert(node))
    }

    fn lower_closed(
        &self,
        root: SchemeHandle,
        arena: &mut TermArena,
    ) -> Result<TermHandle, IndexedDataError> {
        self.lower(root, arena, &mut Vec::new())
    }
}

fn max_level(left: Level, right: Level) -> Level {
    if level_leq(&right, &left) {
        left
    } else if level_leq(&left, &right) {
        right
    } else {
        left.maximum(right)
    }
}

fn identity_levels(arity: u32) -> Vec<Level> {
    (0..arity).map(Level::Parameter).collect()
}

fn context(declarations: &[Declaration], level_arity: u32) -> Context {
    Context::with_level_arity(level_arity)
        .with_signature(Signature::from_declarations(declarations.to_vec()))
}

/// The level of the universe a type-valued function returns.
fn result_sort_level(
    arena: &mut TermArena,
    context: &Context,
    function: TermHandle,
) -> Result<Level, IndexedDataError> {
    let mut budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    let mut type_term = infer_type(arena, context, function, &mut budget)?;
    loop {
        let head = weak_head_normalize(arena, context.signature(), type_term, &mut budget)?;
        if let crate::KernelTerm::Pi { codomain, .. } = arena.node(head) {
            type_term = codomain.handle();
        } else if let crate::KernelTerm::Sort(sort) = arena.node(head) {
            return Ok(arena.sort_of(sort).level());
        } else {
            return Err(IndexedDataError::Malformed(
                "a field domain or constraint does not return a universe",
            ));
        }
    }
}

/// A definition at the given level arity, named by a constant over all its
/// universe parameters.
fn retain(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    level_arity: u32,
    type_term: TermHandle,
    body: TermHandle,
) -> TermHandle {
    let declaration = declarations.len() as u32;
    declarations.push(Declaration::definition(level_arity, type_term, body));
    arena.insert(Term::Constant {
        declaration,
        levels: identity_levels(level_arity),
    })
}

/// A definition at the universe arity its own terms need.
fn retain_closed(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    type_term: TermHandle,
    body: TermHandle,
) -> TermHandle {
    let arity = universe_parameter_arity(arena, &[type_term, body]);
    retain(arena, declarations, arity, type_term, body)
}

fn apply(arena: &mut TermArena, function: TermHandle, argument: TermHandle) -> TermHandle {
    arena.insert(Term::Apply { function, argument })
}

/// Fresh binder names, the flat scheme arena, and the unit type used when a
/// family has no indices.
#[derive(Default)]
struct Terms {
    next: usize,
    schemes: SchemeArena,
}

impl Terms {
    fn fresh(&mut self) -> Key {
        let key = Key::Internal(self.next);
        self.next += 1;
        key
    }
    fn unit_strict(&mut self) -> SchemeHandle {
        let key = self.fresh();
        let empty = self.schemes.empty();
        self.schemes.pi(key, empty, empty)
    }
    fn unit(&mut self) -> SchemeHandle {
        let unit_term = self.unit_strict();
        self.schemes.boxed(unit_term)
    }
    fn unit_value(&mut self) -> SchemeHandle {
        let domain = self.unit_strict();
        let value = self.fresh();
        let empty = self.schemes.empty();
        let variable = self.schemes.var(value);
        let identity = self.schemes.lam(value, empty, variable);
        self.schemes.box_intro(domain, identity)
    }
}

/// Builds the family's terms from its description. `actuals` replaces
/// uniform parameters by closed terms; without an actual a parameter stays a
/// named variable.
struct Builder<'a> {
    terms: Terms,
    data: &'a IndexedData,
    actuals: &'a [(u32, TermHandle)],
}

impl<'a> Builder<'a> {
    fn new(data: &'a IndexedData, actuals: &'a [(u32, TermHandle)]) -> Self {
        Self {
            terms: Terms::default(),
            data,
            actuals,
        }
    }
    fn is_parameter(&self, name: u32) -> bool {
        self.data
            .parameters
            .iter()
            .any(|parameter| parameter.name == name)
    }
    /// The shared fields that are not stored parameters.
    fn value_fields(&self) -> impl Iterator<Item = &'a IndexedField> + '_ {
        self.data
            .fields
            .iter()
            .filter(|field| !self.is_parameter(field.name))
    }
    fn type_actual(&mut self, name: u32) -> SchemeHandle {
        let actual = self
            .actuals
            .iter()
            .find(|(parameter, _)| *parameter == name)
            .map(|(_, actual)| *actual);
        match actual {
            Some(term) => self.terms.schemes.closed(term),
            None => self.terms.schemes.var(Key::Named(name)),
        }
    }
    fn domain(&mut self, field: &IndexedField) -> SchemeHandle {
        if self.data.parameters.is_empty() || self.is_parameter(field.name) {
            self.terms.schemes.closed(field.domain)
        } else {
            let mut arguments = Vec::with_capacity(self.data.parameters.len());
            for parameter in &self.data.parameters {
                arguments.push(self.type_actual(parameter.name));
            }
            self.terms.schemes.parameter_domain(field.domain, arguments)
        }
    }
    fn field(&self, name: u32) -> Result<&'a IndexedField, IndexedDataError> {
        self.data
            .fields
            .iter()
            .find(|field| field.name == name)
            .ok_or(IndexedDataError::Malformed(
                "an index names no shared field",
            ))
    }
    fn index_type(&mut self) -> Result<SchemeHandle, IndexedDataError> {
        let mut fields = Vec::with_capacity(self.data.indices.len());
        for &name in &self.data.indices {
            fields.push(*self.field(name)?);
        }
        let Some(last) = fields.pop() else {
            return Ok(self.terms.unit());
        };
        let mut body = self.domain(&last);
        for field in fields.iter().rev() {
            let field_domain = self.domain(field);
            body = self
                .terms
                .schemes
                .sigma(Key::Named(field.name), field_domain, body);
        }
        Ok(body)
    }
    /// `function` applied to the parameters and the shared value fields.
    fn common_application(&mut self, mut function: SchemeHandle) -> SchemeHandle {
        for parameter in &self.data.parameters {
            let actual = self.type_actual(parameter.name);
            function = self.terms.schemes.app(function, actual);
        }
        let value_names: Vec<u32> = self.value_fields().map(|field| field.name).collect();
        for name in value_names {
            let variable = self.terms.schemes.var(Key::Named(name));
            function = self.terms.schemes.app(function, variable);
        }
        function
    }
    fn constraint_application(&mut self, case: usize) -> SchemeHandle {
        let head = self.terms.schemes.closed(self.data.cases[case].constraints);
        let mut term = self.common_application(head);
        for field in &self.data.cases[case].payload {
            let variable = self.terms.schemes.var(Key::Named(field.name));
            term = self.terms.schemes.app(term, variable);
        }
        term
    }
    /// Child `child`'s index at the given payload values.
    fn child_index(&mut self, case: usize, child: usize, payload: &[SchemeHandle]) -> SchemeHandle {
        let head = self
            .terms
            .schemes
            .closed(self.data.cases[case].child_indices[child]);
        let mut term = self.common_application(head);
        for &value in payload {
            term = self.terms.schemes.app(term, value);
        }
        term
    }
    /// The index tuple built from one value per index field.
    fn index_value(&mut self, mut values: Vec<SchemeHandle>) -> SchemeHandle {
        let Some(mut body) = values.pop() else {
            return self.terms.unit_value();
        };
        for value in values.into_iter().rev() {
            body = self.terms.schemes.pair(value, body);
        }
        body
    }
    fn apply_uniform(
        &mut self,
        head: TermHandle,
        uniform_parameters: &[IndexedField],
    ) -> SchemeHandle {
        let mut term = self.terms.schemes.closed(head);
        for parameter in uniform_parameters {
            let variable = self.terms.schemes.var(Key::Named(parameter.name));
            term = self.terms.schemes.app(term, variable);
        }
        term
    }
    fn index_positions(&self) -> Result<Vec<usize>, IndexedDataError> {
        self.data
            .indices
            .iter()
            .map(|&name| {
                self.data
                    .fields
                    .iter()
                    .position(|field| field.name == name)
                    .ok_or(IndexedDataError::Malformed(
                        "an index names no shared field",
                    ))
            })
            .collect()
    }
}

impl IndexedData {
    /// Declare `index_type_decl` and the native inductive block
    /// `[I, C_0, ..., C_{k-1}, I.rec]` in `declarations`.
    pub fn declare(
        self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Result<DeclaredIndexedData, IndexedDataError> {
        let uniform_parameters: Vec<IndexedField> = self.uniform_parameters().copied().collect();
        let uniform_param_count = uniform_parameters.len() as u32;
        let checking = context(declarations, self.level_arity);

        let mut index_level = Level::Constant(0);
        let mut family_level = Level::Constant(0);
        for field in &self.fields {
            let level = result_sort_level(arena, &checking, field.domain)?;
            family_level = max_level(family_level, level.clone());
            if self.indices.contains(&field.name) {
                index_level = max_level(index_level, level);
            }
        }
        for case in &self.cases {
            for field in &case.payload {
                let level = result_sort_level(arena, &checking, field.domain)?;
                family_level = max_level(family_level, level);
            }
            let level = result_sort_level(arena, &checking, case.constraints)?;
            family_level = max_level(family_level, level);
        }
        family_level = max_level(family_level, index_level.clone());

        let mut builder = Builder::new(&self, &[]);
        let mut index_body = builder.index_type()?;
        let mut index_type = builder.terms.schemes.universe(index_level);
        for parameter in uniform_parameters.iter().rev() {
            let domain = builder.terms.schemes.closed(parameter.domain);
            index_body = builder
                .terms
                .schemes
                .lam(Key::Named(parameter.name), domain, index_body);
            index_type = builder
                .terms
                .schemes
                .pi(Key::Named(parameter.name), domain, index_type);
        }
        let index_declaration_type = builder.terms.schemes.lower_closed(index_type, arena)?;
        let index_decl_body = builder.terms.schemes.lower_closed(index_body, arena)?;
        let index_type_decl = declarations.len() as u32;
        declarations.push(Declaration::definition(
            self.level_arity,
            index_declaration_type,
            index_decl_body,
        ));

        let id_levels = identity_levels(self.level_arity);
        let idx_type_const = arena.insert(Term::Constant {
            declaration: index_type_decl,
            levels: id_levels.clone(),
        });
        let base = declarations.len() as u32;
        let ind_const = arena.insert(Term::Constant {
            declaration: base,
            levels: id_levels,
        });

        let idx_binder = builder.terms.fresh();
        let idx_type_app = builder.apply_uniform(idx_type_const, &uniform_parameters);
        let family_sort = builder.terms.schemes.universe(family_level.clone());
        let mut inductive_ty_scheme =
            builder
                .terms
                .schemes
                .pi(idx_binder, idx_type_app, family_sort);
        for parameter in uniform_parameters.iter().rev() {
            let domain = builder.terms.schemes.closed(parameter.domain);
            inductive_ty_scheme =
                builder
                    .terms
                    .schemes
                    .pi(Key::Named(parameter.name), domain, inductive_ty_scheme);
        }
        let inductive_type = builder
            .terms
            .schemes
            .lower_closed(inductive_ty_scheme, arena)?;

        let index_positions = builder.index_positions()?;
        let mut ctor_types = Vec::with_capacity(self.cases.len());
        for (case_index, case) in self.cases.iter().enumerate() {
            let payload_vars: Vec<SchemeHandle> = case
                .payload
                .iter()
                .map(|field| builder.terms.schemes.var(Key::Named(field.name)))
                .collect();
            let out_values: Vec<SchemeHandle> = index_positions
                .iter()
                .map(|&field_index| {
                    builder
                        .terms
                        .schemes
                        .var(Key::Named(self.fields[field_index].name))
                })
                .collect();
            let out_index = builder.index_value(out_values);
            let ind_head = builder.apply_uniform(ind_const, &uniform_parameters);
            let mut ctor_scheme = builder.terms.schemes.app(ind_head, out_index);

            for child in (0..case.child_indices.len()).rev() {
                let child_idx = builder.child_index(case_index, child, &payload_vars);
                let child_head = builder.apply_uniform(ind_const, &uniform_parameters);
                let child_type = builder.terms.schemes.app(child_head, child_idx);
                let binder = builder.terms.fresh();
                ctor_scheme = builder.terms.schemes.pi(binder, child_type, ctor_scheme);
            }
            let constraint_binder = builder.terms.fresh();
            let constraint_app = builder.constraint_application(case_index);
            ctor_scheme = builder
                .terms
                .schemes
                .pi(constraint_binder, constraint_app, ctor_scheme);
            for field in case.payload.iter().rev() {
                let domain = builder.domain(field);
                ctor_scheme = builder
                    .terms
                    .schemes
                    .pi(Key::Named(field.name), domain, ctor_scheme);
            }
            for field in self.fields.iter().rev() {
                let domain = builder.domain(field);
                ctor_scheme = builder
                    .terms
                    .schemes
                    .pi(Key::Named(field.name), domain, ctor_scheme);
            }
            for parameter in uniform_parameters.iter().rev() {
                let domain = builder.terms.schemes.closed(parameter.domain);
                ctor_scheme =
                    builder
                        .terms
                        .schemes
                        .pi(Key::Named(parameter.name), domain, ctor_scheme);
            }
            ctor_types.push(builder.terms.schemes.lower_closed(ctor_scheme, arena)?);
        }

        let block = declare_inductive_family(
            arena,
            base,
            self.level_arity,
            uniform_param_count,
            inductive_type,
            &ctor_types,
        );
        declarations.extend(block);

        Ok(DeclaredIndexedData {
            data: self,
            index_type_decl,
            inductive: base,
            family_level,
            uniform_param_count,
        })
    }

    /// The parameters no shared field stores, in parameter order.
    fn uniform_parameters(&self) -> impl Iterator<Item = &IndexedField> {
        self.parameters
            .iter()
            .filter(|parameter| !self.fields.iter().any(|field| field.name == parameter.name))
    }
}

impl DeclaredIndexedData {
    /// The family at actual uniform parameters, one per parameter no shared
    /// field stores, in parameter order.
    pub fn at(
        &self,
        arena: &mut TermArena,
        uniform: &[TermHandle],
    ) -> Result<IndexedInstance<'_>, IndexedDataError> {
        let levels = identity_levels(self.data.level_arity);
        self.at_levels(arena, uniform, &levels)
    }

    /// The family at actual uniform parameters and explicit universe levels.
    pub fn at_levels(
        &self,
        arena: &mut TermArena,
        uniform: &[TermHandle],
        levels: &[Level],
    ) -> Result<IndexedInstance<'_>, IndexedDataError> {
        if uniform.len() != self.uniform_param_count as usize {
            return Err(IndexedDataError::Malformed(
                "the family needs one actual per uniform parameter",
            ));
        }
        if levels.len() != self.data.level_arity as usize {
            return Err(IndexedDataError::Malformed(
                "the family needs one universe level per level parameter",
            ));
        }
        let idx_type_const = arena.insert(Term::Constant {
            declaration: self.index_type_decl,
            levels: levels.to_vec(),
        });
        let index_type = arena.apply_arguments(idx_type_const, uniform);
        Ok(IndexedInstance {
            declared: self,
            uniform: uniform.to_vec(),
            index_type,
            levels: levels.to_vec(),
        })
    }
}

impl IndexedInstance<'_> {
    fn actuals(&self) -> Vec<(u32, TermHandle)> {
        self.declared
            .data
            .uniform_parameters()
            .map(|parameter| parameter.name)
            .zip(self.uniform.iter().copied())
            .collect()
    }

    fn builder<'b>(&'b self, actuals: &'b [(u32, TermHandle)]) -> Builder<'b> {
        Builder::new(&self.declared.data, actuals)
    }

    /// The type `I[levels] uniform... index`.
    pub fn family_type(&self, arena: &mut TermArena, index: TermHandle) -> TermHandle {
        let ind = arena.insert(Term::Constant {
            declaration: self.declared.inductive,
            levels: self.levels.clone(),
        });
        let applied = arena.apply_arguments(ind, &self.uniform);
        apply(arena, applied, index)
    }

    /// A constructor's value `C_c[levels] uniform... fields... payload... constraints children...`.
    /// The kernel's type check of `value` against `family_type(index)` is the
    /// caller's: it rejects wrong constraint proofs and children at the wrong index.
    pub fn constructor(
        &self,
        arena: &mut TermArena,
        arguments: ConstructorArguments<'_>,
    ) -> Result<IndexedValue, IndexedDataError> {
        let data = &self.declared.data;
        let case = data
            .cases
            .get(arguments.case)
            .ok_or(IndexedDataError::Malformed("the constructor names no case"))?;
        if arguments.fields.len() != data.fields.len()
            || arguments.payload.len() != case.payload.len()
            || arguments.children.len() != case.child_indices.len()
        {
            return Err(IndexedDataError::Malformed(
                "the constructor's values do not match its case",
            ));
        }
        let ctor_declaration = self.declared.inductive + 1 + arguments.case as u32;
        let ctor_const = arena.insert(Term::Constant {
            declaration: ctor_declaration,
            levels: self.levels.clone(),
        });
        let mut value = arena.apply_arguments(ctor_const, &self.uniform);
        value = arena.apply_arguments(value, arguments.fields);
        value = arena.apply_arguments(value, arguments.payload);
        value = apply(arena, value, arguments.constraints);
        value = arena.apply_arguments(value, arguments.children);

        let actuals = self.actuals();
        let mut builder = self.builder(&actuals);
        let index_values: Vec<SchemeHandle> = builder
            .index_positions()?
            .into_iter()
            .map(|field_index| builder.terms.schemes.closed(arguments.fields[field_index]))
            .collect();
        let index_scheme = builder.index_value(index_values);
        let index = builder.terms.schemes.lower_closed(index_scheme, arena)?;

        Ok(IndexedValue { index, value })
    }

    /// Declare `invariant : index_type -> Type(result_level)` as a definition
    /// and return its constant. Lemmas and the induction name it.
    pub fn declare_invariant(
        &self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
        invariant: TermHandle,
        result_level: Level,
    ) -> TermHandle {
        let sort = arena.insert(Term::Sort(Sort::Type(result_level)));
        let type_term = arena.insert(Term::Pi {
            domain: self.index_type,
            codomain: sort,
        });
        retain_closed(arena, declarations, type_term, invariant)
    }

    /// The type the induction needs of case `case`'s lemma:
    /// `(fields) -> (payload) -> constraints -> invariant(child index)... ->
    /// invariant(index)`, one premise per child.
    pub fn lemma_type(
        &self,
        arena: &mut TermArena,
        invariant: TermHandle,
        case: usize,
    ) -> Result<TermHandle, IndexedDataError> {
        let actuals = self.actuals();
        let mut builder = self.builder(&actuals);
        let data = &self.declared.data;
        let shape = data
            .cases
            .get(case)
            .ok_or(IndexedDataError::Malformed("the lemma names no case"))?;
        let payload: Vec<SchemeHandle> = shape
            .payload
            .iter()
            .map(|field| builder.terms.schemes.var(Key::Named(field.name)))
            .collect();
        let indices: Vec<SchemeHandle> = builder
            .index_positions()?
            .into_iter()
            .map(|ordinal| {
                builder
                    .terms
                    .schemes
                    .var(Key::Named(data.fields[ordinal].name))
            })
            .collect();
        let goal = builder.index_value(indices);
        let invariant_head = builder.terms.schemes.closed(invariant);
        let mut result = builder.terms.schemes.app(invariant_head, goal);
        for child in (0..shape.child_indices.len()).rev() {
            let child_idx = builder.child_index(case, child, &payload);
            let premise = builder.terms.schemes.app(invariant_head, child_idx);
            let binder = builder.terms.fresh();
            result = builder.terms.schemes.pi(binder, premise, result);
        }
        let binder = builder.terms.fresh();
        let constraint_app = builder.constraint_application(case);
        result = builder.terms.schemes.pi(binder, constraint_app, result);
        for field in shape.payload.iter().rev() {
            let domain = builder.domain(field);
            result = builder
                .terms
                .schemes
                .pi(Key::Named(field.name), domain, result);
        }
        for field in data.fields.iter().rev() {
            let domain = builder.domain(field);
            result = builder
                .terms
                .schemes
                .pi(Key::Named(field.name), domain, result);
        }
        builder.terms.schemes.lower_closed(result, arena)
    }

    /// Induction over `invariant` (a constant from `declare_invariant`),
    /// given one lemma per case of the type `lemma_type` states.
    pub fn induction(
        &self,
        arena: &mut TermArena,
        declarations: &[Declaration],
        invariant: TermHandle,
        lemmas: &[TermHandle],
    ) -> Result<IndexedInduction, IndexedDataError> {
        let data = &self.declared.data;
        if data.cases.len() != lemmas.len() {
            return Err(IndexedDataError::Malformed(
                "the induction needs one lemma per case",
            ));
        }
        let level_arity = data.level_arity.max(universe_parameter_arity(
            arena,
            &[self.index_type, invariant],
        ));
        let result_level =
            result_sort_level(arena, &context(declarations, level_arity), invariant)?;

        let index_var = arena.insert(Term::Variable(0));
        let major_domain = self.family_type(arena, index_var);
        let idx_under_major = arena.insert(Term::Variable(1));
        let invariant_under = shift(arena, invariant, 0, 2);
        let motive_result = apply(arena, invariant_under, idx_under_major);
        let motive_inner = arena.insert(Term::Lambda {
            domain: major_domain,
            body: motive_result,
        });
        let motive = arena.insert(Term::Lambda {
            domain: self.index_type,
            body: motive_inner,
        });

        let ind_const = arena.insert(Term::Constant {
            declaration: self.declared.inductive,
            levels: self.levels.clone(),
        });
        let ind_at_uniform = arena.apply_arguments(ind_const, &self.uniform);

        let actuals = self.actuals();
        let mut builder = self.builder(&actuals);
        let mut minors = Vec::with_capacity(data.cases.len());
        for (case, &lemma) in lemmas.iter().enumerate() {
            let shape = &data.cases[case];
            let payload_vars: Vec<SchemeHandle> = shape
                .payload
                .iter()
                .map(|field| builder.terms.schemes.var(Key::Named(field.name)))
                .collect();
            let child_indices: Vec<SchemeHandle> = (0..shape.child_indices.len())
                .map(|child| builder.child_index(case, child, &payload_vars))
                .collect();
            let constraint_key = builder.terms.fresh();
            let child_keys: Vec<Key> = (0..child_indices.len())
                .map(|_| builder.terms.fresh())
                .collect();
            let ih_keys: Vec<Key> = (0..child_indices.len())
                .map(|_| builder.terms.fresh())
                .collect();

            let mut body = builder.terms.schemes.closed(lemma);
            for field in &data.fields {
                let variable = builder.terms.schemes.var(Key::Named(field.name));
                body = builder.terms.schemes.app(body, variable);
            }
            for field in &shape.payload {
                let variable = builder.terms.schemes.var(Key::Named(field.name));
                body = builder.terms.schemes.app(body, variable);
            }
            let constraint_var = builder.terms.schemes.var(constraint_key);
            body = builder.terms.schemes.app(body, constraint_var);
            for &ih_key in &ih_keys {
                let variable = builder.terms.schemes.var(ih_key);
                body = builder.terms.schemes.app(body, variable);
            }

            let invariant_head = builder.terms.schemes.closed(invariant);
            for (child, &ih_key) in ih_keys.iter().enumerate().rev() {
                let induction_hypothesis_type = builder
                    .terms
                    .schemes
                    .app(invariant_head, child_indices[child]);
                body = builder
                    .terms
                    .schemes
                    .lam(ih_key, induction_hypothesis_type, body);
            }
            let ind_uniform_head = builder.terms.schemes.closed(ind_at_uniform);
            for (child, &child_key) in child_keys.iter().enumerate().rev() {
                let child_type = builder
                    .terms
                    .schemes
                    .app(ind_uniform_head, child_indices[child]);
                body = builder.terms.schemes.lam(child_key, child_type, body);
            }
            let constraint_app = builder.constraint_application(case);
            body = builder
                .terms
                .schemes
                .lam(constraint_key, constraint_app, body);
            for field in shape.payload.iter().rev() {
                let domain = builder.domain(field);
                body = builder
                    .terms
                    .schemes
                    .lam(Key::Named(field.name), domain, body);
            }
            for field in data.fields.iter().rev() {
                let domain = builder.domain(field);
                body = builder
                    .terms
                    .schemes
                    .lam(Key::Named(field.name), domain, body);
            }
            minors.push(builder.terms.schemes.lower_closed(body, arena)?);
        }

        let rec_declaration = self.declared.inductive + 1 + data.cases.len() as u32;
        let mut rec_levels = self.levels.clone();
        rec_levels.push(result_level);
        let rec_const = arena.insert(Term::Constant {
            declaration: rec_declaration,
            levels: rec_levels,
        });
        let mut rec_app = arena.apply_arguments(rec_const, &self.uniform);
        rec_app = apply(arena, rec_app, motive);
        rec_app = arena.apply_arguments(rec_app, &minors);

        let rec_app_under = shift(arena, rec_app, 0, 2);
        let idx_var = arena.insert(Term::Variable(1));
        let major_var = arena.insert(Term::Variable(0));
        let at_idx = apply(arena, rec_app_under, idx_var);
        let body = apply(arena, at_idx, major_var);
        let theorem_inner = arena.insert(Term::Lambda {
            domain: major_domain,
            body,
        });
        let theorem = arena.insert(Term::Lambda {
            domain: self.index_type,
            body: theorem_inner,
        });
        let theorem_type_inner = arena.insert(Term::Pi {
            domain: major_domain,
            codomain: motive_result,
        });
        let theorem_type = arena.insert(Term::Pi {
            domain: self.index_type,
            codomain: theorem_type_inner,
        });
        Ok(IndexedInduction {
            theorem,
            theorem_type,
        })
    }

    /// The theorem `\i. \t. proof` for an invariant that does not depend on
    /// the index, where `proof` is a closed proof of it. A closed
    /// specialization needs no induction step.
    #[cfg(test)]
    pub fn constant_invariant_theorem(
        &self,
        arena: &mut TermArena,
        invariant: TermHandle,
        proof: TermHandle,
    ) -> (TermHandle, TermHandle) {
        let index_var = arena.insert(Term::Variable(0));
        let evidence_type = self.family_type(arena, index_var);
        let closed = shift(arena, proof, 0, 2);
        let body = arena.insert(Term::Lambda {
            domain: evidence_type,
            body: closed,
        });
        let theorem = arena.insert(Term::Lambda {
            domain: self.index_type,
            body,
        });
        let index_var = arena.insert(Term::Variable(1));
        let proposition = apply(arena, invariant, index_var);
        let result = arena.insert(Term::Pi {
            domain: evidence_type,
            codomain: proposition,
        });
        let type_term = arena.insert(Term::Pi {
            domain: self.index_type,
            codomain: result,
        });
        (theorem, type_term)
    }
}

#[cfg(test)]
#[path = "tests/indexed_data.rs"]
mod tests;
