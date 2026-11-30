use crate::read::refuse_at;
/*
The type family of the reader: which typed-tree type is a scalar, by the
`builtin_type_atom` route, which is a record, by its data declaration
(`places`), and the type and value an integer literal lands on.
*/

use crate::body::Qualification;
use crate::source_state::closed_numeric;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use numerics::integer_carrier::FixedInteger;
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, MachineId, ScalarType};
use symbols::BuiltinTypeAtom;
use terminal_check_tables::{Checked, Construct};

use crate::body::{Policy, ValueType};
use crate::read::Program;
use crate::read::carriers::{Bound, Scope, Written};

/// What a static type proposition says (`Program::type_truth`): decided,
/// or left open by the premises of a rigid type parameter.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum TypeTruth {
    Known(bool),
    Open,
}

/// One operator the static evaluator decided in this source scope. Callee
/// contract expressions never acquire the caller's occurrence ownership.
pub(in crate::read) struct StaticOperatorRead {
    expression: ExpressionHandle,
    type_equation: bool,
}

impl StaticOperatorRead {
    pub(in crate::read) fn expression(&self) -> ExpressionHandle {
        self.expression
    }

    pub(in crate::read) fn is_type_equation(&self) -> bool {
        self.type_equation
    }
}

/// The refusal of a value its rigid type parameter's premises leave open:
/// the body would need to be read once per carrier family, which no reading
/// does yet.
pub(in crate::read) const OPEN_CARRIER_FAMILY: &str =
    "integer carrier family that the generic body's requirements leave open";

/// Where a static type proposition is read (`Program::type_truth`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum Reading {
    /// A condition the body evaluates. A call there runs, so its contract
    /// never stands in for it.
    Value,
    /// A contract clause, which runs nothing: a call there is the value its
    /// callee's contract states (`contract_value`).
    Clause,
    /// That stated value itself, where a Boolean literal is its answer.
    Stated,
}
use crate::Unserved;

/// The checker's integer for a source carrier. Widths exceeding the bounded
/// realization limit reject as a resource refusal rather than truncating or
/// claiming the feature is unfinished.
fn integer(carrier: FixedInteger, machine: MachineId) -> Checked<ScalarType> {
    if let Some(integer) = IntegerType::from_fixed(carrier) {
        return Ok(ScalarType::Integer(integer));
    }
    Err(crate::reject(
        machine,
        crate::SourceOrigin::of(source_text::SourceSpan::default()),
        format!(
            "fixed-width integer `{carrier}` exceeds the compiler resource limit of {} bits",
            semantic_vocabulary::MAXIMUM_FIXED_INTEGER_WIDTH
        ),
    ))
}

/// The scalar type of a builtin atom, by its compiler-installed slot.
pub(in crate::read) fn atom_type(atom: BuiltinTypeAtom, machine: MachineId) -> Checked<ScalarType> {
    let Some(primitive) = symbols::PrimitiveType::from_builtin_atom(atom) else {
        let kind = match atom {
            BuiltinTypeAtom::Slice => "slice",
            BuiltinTypeAtom::SyscallResult => "syscall result",
            BuiltinTypeAtom::Terminal => "terminal",
            BuiltinTypeAtom::UInt | BuiltinTypeAtom::Int => "anonymous integer",
            BuiltinTypeAtom::AtomicBool
            | BuiltinTypeAtom::AtomicU32
            | BuiltinTypeAtom::AtomicU64 => "atomic",
            _ => "non-scalar builtin",
        };
        return Err(refuse_at(machine, Unserved::Type(kind)));
    };
    match primitive {
        symbols::PrimitiveType::Bool => Ok(ScalarType::Boolean),
        symbols::PrimitiveType::Integer(carrier) => integer(carrier, machine),
        symbols::PrimitiveType::UnboundedInteger(sign) => {
            Ok(ScalarType::Integer(IntegerType::unbounded(sign)))
        }
        // Address data has a scalar representation, but grants no storage or
        // access authority. Its operations retain their separate admission.
        symbols::PrimitiveType::Addr => Ok(ScalarType::Integer(
            IntegerType::supported_address_representation(),
        )),
        symbols::PrimitiveType::F32 => Ok(ScalarType::IeeeFloat(
            semantic_vocabulary::IeeeFloatFormat::Binary32,
        )),
        symbols::PrimitiveType::F64 => Ok(ScalarType::IeeeFloat(
            semantic_vocabulary::IeeeFloatFormat::Binary64,
        )),
        symbols::PrimitiveType::Selector => Err(refuse_at(machine, Unserved::Type("selector"))),
    }
}

/// A scalar's storage keeps its own builtin identity when a loan presents
/// different bits. Use the inverse of `atom_type`, including floats and
/// addresses, rather than borrowing the destination's identity.
pub(in crate::read) fn scalar_atom(
    scalar: ScalarType,
    machine: MachineId,
) -> Checked<BuiltinTypeAtom> {
    Ok(match scalar {
        ScalarType::Callable(_) => {
            return Err(refuse_at(
                machine,
                Unserved::Type("callable lender has no builtin scalar storage identity"),
            ));
        }
        ScalarType::Boolean => BuiltinTypeAtom::Bool,
        ScalarType::Integer(integer) if integer.is_address() => BuiltinTypeAtom::Address,
        ScalarType::Integer(integer) if integer.width().is_none() => {
            BuiltinTypeAtom::UnboundedInteger(integer.sign())
        }
        ScalarType::Integer(integer) => {
            let bits = integer.bits().ok_or_else(|| {
                refuse_at(
                    machine,
                    Unserved::Type("scalar lender has an unresolved integer width"),
                )
            })?;
            BuiltinTypeAtom::Integer(
                FixedInteger::new(integer.sign(), u64::from(bits)).ok_or_else(|| {
                    refuse_at(
                        machine,
                        Unserved::Type("scalar lender has no fixed integer carrier"),
                    )
                })?,
            )
        }
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32) => {
            BuiltinTypeAtom::F32
        }
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64) => {
            BuiltinTypeAtom::F64
        }
    })
}

/// The integer type a literal landed on, through the same width table.
pub(in crate::read) fn landed_type(
    landed: numeric_literals::LandedIntegerType,
    machine: MachineId,
) -> Checked<ScalarType> {
    use numeric_literals::LandedIntegerType as Landed;
    match landed {
        Landed::Fixed(carrier) => integer(carrier, machine),
        Landed::Unbounded(sign) => Ok(ScalarType::Integer(IntegerType::unbounded(sign))),
        Landed::Addr => atom_type(BuiltinTypeAtom::Address, machine),
    }
}

/// A qualification or retained membership fact needs the nominal theory.
/// A predicate-only test evaluates its clauses on the operand.
pub(in crate::read) enum DomainUse {
    Retained,
    Predicate,
}

impl DomainUse {
    pub(in crate::read) fn test(retain_membership: bool) -> Self {
        if retain_membership {
            Self::Retained
        } else {
            Self::Predicate
        }
    }
}

#[derive(Clone, Copy)]
enum DomainSpelling {
    CompleteType,
    CastCoordinate,
}

impl<'t> Program<'t> {
    /// An application carries its prepared theory, not permission to replace
    /// an unavailable one with the family's unapplied predicate.
    pub(crate) fn domain_theory(
        &self,
        id: MachineId,
        domain: crate::body::DomainInstance,
    ) -> Checked<&'t crate::source_state::domain::DomainDefinition> {
        let scope = self.source_scope.as_ref();
        if self.reading_schema || self.is_generic_check_form() {
            return self.domain_theory_in_scope(id, domain, Some(scope));
        }
        // An erased package can retain Resident<P, S> on its stored carrier.
        // Only hidden types bound in this exact declaration or opening can
        // justify a symbolic application when reading an ordinary machine.
        let scoped_package = self
            .typed
            .domain_application(domain.declaration, domain.identity)
            .filter(|application| !application.is_closed)
            .is_some_and(|application| {
                let mut hidden = crate::source_state::SourceTypeScope::default();
                for frame in std::iter::successors(Some(scope), |frame| frame.parent.as_deref()) {
                    hidden.rigid_parameters.extend(
                        frame
                            .rigid_parameters
                            .iter()
                            .copied()
                            .filter(|parameter| self.is_package_witness_symbol(*parameter)),
                    );
                }
                !hidden.rigid_parameters.is_empty()
                    && application
                        .arguments
                        .iter()
                        .all(|argument| hidden.admits_argument(self.typed, *argument))
            });
        self.domain_theory_in_scope(id, domain, scoped_package.then_some(scope))
    }

    /// A generic schema quantifies its own indices. Their prepared application
    /// can be read symbolically when all arguments are in scope and substitution
    /// preserves their identity. Concrete code still needs its own closed row.
    pub(crate) fn domain_theory_in_scope(
        &self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        scope: Option<&crate::source_state::SourceTypeScope>,
    ) -> Checked<&'t crate::source_state::domain::DomainDefinition> {
        if let Some(application) = self
            .typed
            .domain_application(domain.declaration, domain.identity)
            && !application.is_closed
            && !scope.is_some_and(|scope| {
                application.arguments.iter().all(|argument| {
                    let retained = self.typed.normalized_type_identity(*argument);
                    retained.is_valid()
                        && scope.admits_argument(self.typed, *argument)
                        && scope.type_identity(self.typed, *argument) == retained
                })
            })
        {
            return Err(refuse_at(
                id,
                Unserved::Type("domain family application with an open carrier or index"),
            ));
        }
        if let Some(definition) = self
            .typed
            .domain_definition_for_instance(domain.declaration, domain.identity)
        {
            return Ok(definition);
        }
        let mut refusal = refuse_at(
            id,
            Unserved::Type("domain application without its prepared theory"),
        );
        if let Some(application) = self
            .typed
            .domain_application(domain.declaration, domain.identity)
            && let Some(Err(reason)) = &application.theory
        {
            refusal.detail = format!("domain application preparation: {reason}");
        }
        Err(refusal)
    }
}

pub(in crate::read) struct AnonymousValue {
    pub value: IntegerValue,
    pub integer: IntegerType,
    pub operators: Vec<ExpressionHandle>,
}

/// How a wholly anonymous calculation reaches its integer destination.
///
/// `Implicit` is a destination that only types the value, such as
/// `let x: u8 = (5 / 2) * 2;`: a fractional intermediate is refused there.
/// `ExplicitAs` is the operand of `as` to a computational integer type,
/// `((5 / 2) * 2) as u8`, which "explicitly lands its complete operand" and so
/// acknowledges a fractional intermediate
/// (`wiki/spec/language/numeric_values.md#fractional-intermediate-diagnostics`).
/// Both still require an integral final value that fits the destination.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum AnonymousLanding {
    Implicit,
    ExplicitAs,
}

impl Program<'_> {
    /// A caller-owned rigid binder already has its exact bound storage.
    /// Resolving its source identity does not put that lexical binder into
    /// the callee's value scope. Constructors and locally bound heads can be
    /// read normally; foreign rigid heads retain that existing storage.
    fn source_head_is_readable(
        &self,
        reference: TypeReferenceHandle,
        scope: &[(symbols::SymbolHandle, ValueType)],
    ) -> bool {
        match self.typed.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Named { symbol, .. } => {
                self.typed.symbols.symbols().nodes().is_valid(*symbol)
                    && (scope.iter().any(|(binder, _)| binder == symbol)
                        || self.typed.symbols.builtin_type_atom(*symbol).is_some()
                        || self.typed.symbols.integer_family(*symbol).is_some()
                        || self.data_declaration(*symbol).is_some())
            }
            _ => true,
        }
    }

    /// Whether the existing value-type reader will declare a value identity.
    /// This preflight does not allocate records, regions or qualifications.
    /// The caller supplies its declaration's type scope in source-symbol order.
    pub(in crate::read) fn declared_value_shape(
        &self,
        id: MachineId,
        mut handle: TypeReferenceHandle,
        scope: &[(symbols::SymbolHandle, ValueType)],
    ) -> Checked<bool> {
        let unserved = || refuse_at(id, Unserved::Type("unresolved formal shape"));
        let mut source_scope = self.source_scope.clone();
        for _ in 0..=self.typed.type_reference_table.type_reference_count() {
            if !handle.is_valid() {
                return Err(unserved());
            }
            let supplied = source_scope
                .supplied_type_reference(self.typed, handle)
                .map_err(|detail| refuse_at(id, Unserved::Type(detail)))?;
            if self.source_head_is_readable(supplied.reference, scope) {
                handle = supplied.reference;
                source_scope = supplied.scope;
            }
            match self.typed.type_reference_table.type_reference(handle) {
                TypeReferenceNode::Named { symbol, .. } => {
                    if !symbol.is_valid() {
                        return Err(unserved());
                    }
                    let key = (symbol.arena_index(), symbol.generation());
                    if let Ok(position) = scope.binary_search_by_key(&key, |(symbol, _)| {
                        (symbol.arena_index(), symbol.generation())
                    }) {
                        let value = scope[position].1;
                        return Ok(value.declared().is_some()
                            && (self.reading_schema || !matches!(value, ValueType::Rigid(_))));
                    }
                    if self.typed.symbols.builtin_type_atom(*symbol).is_some() {
                        return Ok(true);
                    }
                    return self
                        .data_declaration(*symbol)
                        .map(|_| false)
                        .ok_or_else(unserved);
                }
                TypeReferenceNode::Constrained { base_type, .. } => handle = *base_type,
                TypeReferenceNode::Generic { base_symbol, .. } => {
                    if self.typed.symbols.integer_family(*base_symbol).is_some() {
                        return Ok(true);
                    }
                    if self.typed.closed_data_definition(handle).is_some()
                        || self.data_declaration(*base_symbol).is_some()
                    {
                        return Ok(false);
                    }
                    return Err(unserved());
                }
                TypeReferenceNode::Callable { contract } => {
                    if !self.typed.runtime_callable_contracts.is_valid(*contract) {
                        return Err(unserved());
                    }
                    return Ok(true);
                }
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. } => return Ok(false),
                TypeReferenceNode::ConstExpression(_) | TypeReferenceNode::Unit => {
                    return Err(unserved());
                }
            }
        }
        Err(unserved())
    }

    pub(in crate::read) fn scalar_type(
        &self,
        id: MachineId,
        handle: TypeReferenceHandle,
    ) -> Checked<ScalarType> {
        let typed = self.typed;
        if !handle.is_valid() {
            return Err(refuse_at(id, Unserved::Type("missing type")));
        }
        let unserved = |what| Err(refuse_at(id, Unserved::Type(what)));
        match typed.type_reference_table.type_reference(handle) {
            TypeReferenceNode::Named { symbol, .. } => {
                if !symbol.is_valid() {
                    return Err(refuse_at(id, Unserved::Spelling("type without a symbol")));
                }
                match typed.symbols.builtin_type_atom(*symbol) {
                    Some(BuiltinTypeAtom::Address)
                        if self.type_purpose
                            == crate::read::storage_metadata::TypePurpose::StorageDescription =>
                    {
                        Ok(ScalarType::Integer(
                            IntegerType::supported_address_representation(),
                        ))
                    }
                    Some(BuiltinTypeAtom::F32)
                        if self.type_purpose
                            == crate::read::storage_metadata::TypePurpose::StorageDescription =>
                    {
                        Ok(ScalarType::IeeeFloat(
                            semantic_vocabulary::IeeeFloatFormat::Binary32,
                        ))
                    }
                    Some(BuiltinTypeAtom::F64)
                        if self.type_purpose
                            == crate::read::storage_metadata::TypePurpose::StorageDescription =>
                    {
                        Ok(ScalarType::IeeeFloat(
                            semantic_vocabulary::IeeeFloatFormat::Binary64,
                        ))
                    }
                    Some(atom) => atom_type(atom, id),
                    None => unserved("nominal type"),
                }
            }
            TypeReferenceNode::Reference { .. } => unserved("reference"),
            TypeReferenceNode::Constrained { .. } => unserved("constrained"),
            TypeReferenceNode::FixedArray { .. } => unserved("fixed array"),
            TypeReferenceNode::Slice { .. } => unserved("slice"),
            TypeReferenceNode::Generic {
                base_symbol,
                lifetime_arguments,
                arguments,
                ..
            } => {
                let Some(sign) = typed.symbols.integer_family(*base_symbol) else {
                    return unserved("generic application");
                };
                if !lifetime_arguments.is_empty() {
                    return unserved("integer width with lifetime arguments");
                }
                let [argument] = typed
                    .type_reference_table
                    .type_reference_handles(*arguments)
                else {
                    return unserved("integer width argument count");
                };
                let TypeReferenceNode::Named { symbol, .. } =
                    typed.type_reference_table.type_reference(*argument)
                else {
                    return unserved("integer width without an owned const binder");
                };
                let key = (symbol.arena_index(), symbol.generation());
                let Ok(position) = self.const_scope.binary_search_by_key(&key, |binding| {
                    (binding.symbol.arena_index(), binding.symbol.generation())
                }) else {
                    return unserved("integer width without an owned const u64 binder");
                };
                if self.const_scope[position].scalar_type
                    != ScalarType::Integer(IntegerType::width_binder())
                {
                    return unserved("integer width without an owned const u64 binder");
                }
                Ok(ScalarType::Integer(IntegerType::parameterized(
                    match sign {
                        numerics::integer_carrier::IntegerSign::Signed => IntegerSign::Signed,
                        numerics::integer_carrier::IntegerSign::Unsigned => IntegerSign::Unsigned,
                    },
                    semantic_vocabulary::WidthParameter {
                        owner: self.const_scope[position].owner,
                        value: self.const_scope[position].value,
                    },
                )))
            }
            TypeReferenceNode::ConstExpression(_) => unserved("const expression"),
            TypeReferenceNode::Callable { contract } => self
                .callables
                .source_contract(*contract)
                .map_err(|reason| terminal_check_tables::Refusal {
                    source_span: None,
                    reason: terminal_check_tables::RefusalReason::ForeignIdentity,
                    site: terminal_check_tables::RefusalSite::Machine(id, Construct::Machine),
                    detail: reason.to_owned(),
                    obligation: None,
                })?
                .map(ScalarType::Callable)
                .ok_or_else(|| refuse_at(id, Unserved::Type("unprepared runtime callable"))),
            TypeReferenceNode::Unit => unserved("unit as a value"),
        }
    }

    /// Compare closed scalar and record types by their retained identities.
    /// A record application must retain its complete tuple and exact source
    /// members, including indices unused by its layout. The scope fixes a
    /// type parameter when reading a finite alternative or an applied call.
    /// The body may use its formed structural definitions; other unresolved
    /// parameters, qualifications and unsupported premises stay open.
    /// generics.md,
    /// "Static type equality": "`==` between type expressions states exact
    /// normalized type equality".
    fn closed_type_equation(
        &self,
        scope: Scope<'_>,
        left: TypeReferenceHandle,
        right: TypeReferenceHandle,
    ) -> Option<bool> {
        if !self.typed.contains_type_reference(left) || !self.typed.contains_type_reference(right) {
            return None;
        }
        if matches!(scope, Scope::Own)
            && let Some(machine) = self.typed.machine_by_symbol(self.lifetime_owner)
        {
            // Only the generic body's own, already formed structural
            // definitions can introduce this equality. An applied signature
            // keeps its actual binder and must check the original requirement.
            for (parameter, definition) in [(left, right), (right, left)] {
                let TypeReferenceNode::Named { symbol, .. } =
                    self.typed.type_reference_table.type_reference(parameter)
                else {
                    continue;
                };
                if !self.scope.iter().any(|(binder, _)| binder == symbol) {
                    continue;
                }
                for equation in self
                    .typed
                    .declared_type_equations
                    .span_or_empty(machine.declared_type_equations)
                {
                    if !matches!(self.typed.type_reference_table.type_reference(equation.parameter),
                        TypeReferenceNode::Named { symbol: binder, .. } if binder == symbol)
                    {
                        continue;
                    }
                    let expected = self.source_scope.type_identity_in_region_scope(
                        self.typed,
                        equation.definition,
                        self.lifetime_owner,
                    );
                    let actual = self.source_scope.type_identity_in_region_scope(
                        self.typed,
                        definition,
                        self.lifetime_owner,
                    );
                    let supplied = self.source_scope.type_identity_in_region_scope(
                        self.typed,
                        parameter,
                        self.lifetime_owner,
                    );
                    if let (Some(expected), Some(actual), Some(supplied)) =
                        (expected, actual, supplied)
                        && expected.is_valid()
                        && expected == actual
                        && supplied == expected
                    {
                        return Some(true);
                    }
                }
            }
        }
        if let Some((position, excluded)) = self
            .alternative
            .as_ref()
            .and_then(|world| world.remainder.as_ref())
        {
            let rigid = |reference| match self.resolve_written(scope, Written::Reference(reference))
            {
                Bound::Value(value) => self
                    .logical_parameter(value)
                    .is_some_and(|parameter| parameter.0 as usize == *position),
                _ => false,
            };
            let other = match (rigid(left), rigid(right)) {
                (true, false) => Some(right),
                (false, true) => Some(left),
                _ => None,
            };
            if let Some(other) = other
                && excluded
                    .iter()
                    .any(|known| self.closed_type_equation(scope, other, *known) == Some(true))
            {
                return Some(false);
            }
        }
        enum Closed {
            Atom(BuiltinTypeAtom),
            Scalar(ScalarType),
            Record(symbols::SymbolHandle, Option<TypeReferenceHandle>),
        }
        let record = |reference: TypeReferenceHandle| {
            let data = self.typed.closed_data_definition(reference)?;
            // The same source application check that admits record storage
            // checks its complete tuple and substituted members here. A type
            // equation cannot hide an unserved generic premise.
            if !data.requires_facts.is_empty() || !data.lifetime_parameters.is_empty() {
                return None;
            }
            crate::read::source_records::source_application(
                self.typed,
                data,
                reference,
                MachineId::new(1)?,
            )
            .ok()?;
            let declaration = match data.generic_instance {
                Some(origin) => match self.typed.type_reference_table.type_reference(origin) {
                    TypeReferenceNode::Generic { base_symbol, .. } => *base_symbol,
                    _ => return None,
                },
                None => data.symbol,
            };
            Some(Closed::Record(
                declaration,
                data.generic_instance.map(|_| reference),
            ))
        };
        // Qualifications need their own equality rules; retain the existing
        // refusal rather than comparing only their underlying storage.
        let closed = |handle: TypeReferenceHandle, scope: Scope<'_>| {
            if !handle.is_valid()
                || !self
                    .typed
                    .type_reference_table
                    .contains_type_reference(handle)
                || !matches!(
                    self.typed.type_reference_table.type_reference(handle),
                    TypeReferenceNode::Named { .. } | TypeReferenceNode::Generic { .. }
                )
            {
                return None;
            }
            match self.resolve_written(scope, Written::Reference(handle)) {
                Bound::Value(ValueType::Scalar(scalar_type, Qualification::NONE)) => {
                    Some(Closed::Scalar(scalar_type))
                }
                Bound::Value(ValueType::Record(
                    record_id,
                    Qualification::NONE,
                    crate::body::Regions::NONE,
                )) => {
                    let source = self.record_sources.get(record_id)?;
                    if let Some(application) = &source.application {
                        record(application.reference)
                    } else {
                        Some(Closed::Record(source.declaration, None))
                    }
                }
                Bound::Written(Written::Symbol(symbol)) if symbol.is_valid() => self
                    .typed
                    .symbols
                    .builtin_type_atom(symbol)
                    .map(Closed::Atom)
                    .or_else(|| {
                        (self
                            .typed
                            .type_reference_table
                            .type_reference(handle)
                            .as_named_symbol()
                            == Some(symbol))
                        .then(|| record(handle))
                        .flatten()
                    }),
                Bound::Written(Written::Reference(reference)) => record(reference),
                Bound::Value(_) | Bound::Written(_) | Bound::Facts(_) => None,
            }
        };
        // The identity only names a refusal, which is discarded here.
        let scalar = |atom: BuiltinTypeAtom| {
            MachineId::new(1).and_then(|machine| atom_type(atom, machine).ok())
        };
        Some(match (closed(left, scope)?, closed(right, scope)?) {
            (Closed::Atom(left), Closed::Atom(right)) => left == right,
            (Closed::Scalar(left), Closed::Scalar(right)) => left == right,
            (Closed::Scalar(fixed), Closed::Atom(atom))
            | (Closed::Atom(atom), Closed::Scalar(fixed)) => scalar(atom)? == fixed,
            (Closed::Record(left, left_application), Closed::Record(right, right_application)) => {
                left == right
                    && match (left_application, right_application) {
                        (None, None) => true,
                        (Some(left), Some(right)) => {
                            self.typed.normalized_type_identity(left)
                                == self.typed.normalized_type_identity(right)
                        }
                        _ => false,
                    }
            }
            (Closed::Record(..), _) | (_, Closed::Record(..)) => false,
        })
    }

    /// Whether closed type equations make `expression` false read left to
    /// right: it is decided false, or it is a conjunction one of whose
    /// conjuncts is. generics.md, "Static type equality": "A type equation
    /// in a contract guards what follows it, as a case test does ...
    /// Conjuncts are read left to right; a disjunct whose type equation is
    /// false for the instantiation holds vacuously." So in the machine for
    /// `u16`, the disjunct `T == u8 && result == 7u8` contributes nothing,
    /// and `result == 7u8`, which is not well-typed there, is never read.
    pub(in crate::read) fn guarded_false(&self, expression: ExpressionHandle) -> bool {
        use crate::source_state::expression::BinaryOperator;
        if self.clause_truth(expression) == Some(TypeTruth::Known(false)) {
            return true;
        }
        if !expression.is_valid() {
            return false;
        }
        match self.typed.expression_table.expression(expression) {
            ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::And => {
                self.guarded_false(binary.left) || self.guarded_false(binary.right)
            }
            _ => false,
        }
    }

    /// The truth of an expression static type propositions decide
    /// (`type_truth`). `None` when it is no such proposition, and when the
    /// premises of a rigid type parameter leave it open.
    pub(in crate::read) fn static_truth(&self, expression: ExpressionHandle) -> Option<bool> {
        match self.type_truth(Scope::Own, expression, Reading::Value)? {
            TypeTruth::Known(truth) => Some(truth),
            TypeTruth::Open => None,
        }
    }

    /// The truth of a contract clause of the machine being read, as static
    /// type propositions decide it (`type_truth`, `Reading::Clause`).
    pub(in crate::read) fn clause_truth(&self, expression: ExpressionHandle) -> Option<TypeTruth> {
        self.type_truth(Scope::Own, expression, Reading::Clause)
    }

    /// The truth of a static type proposition: an equation between two
    /// closed builtin types, a field of the integer carrier query
    /// (`carriers`), a call whose contract states its result as such a
    /// proposition (`contract_value`), a local bound to one, and `==`, `&&`,
    /// `||` and `!` over those, where `==` may also compare one with a
    /// Boolean literal. A call counts only in a clause (`Reading`).
    /// `TypeTruth::Open` when the premises of a rigid type parameter do not
    /// decide it. `None` for every other expression, a lone Boolean literal
    /// included except in a callee's stated result: only a type proposition
    /// makes a condition static. generics.md, "Static type equality": "a branch with
    /// established `T == u32` may use that equality to check its operations
    /// and values as u32", so in a machine generated for `u32` the branch
    /// `u32 == u64` is one no value reaches and no rule types.
    pub(in crate::read) fn type_truth(
        &self,
        scope: Scope<'_>,
        expression: ExpressionHandle,
        reading: Reading,
    ) -> Option<TypeTruth> {
        self.observed_type_truth(scope, expression, reading, &mut |_| {})
    }

    pub(in crate::read) fn type_truth_operators(
        &self,
        expression: ExpressionHandle,
        reading: Reading,
    ) -> (Option<TypeTruth>, Vec<StaticOperatorRead>) {
        let mut operators = Vec::new();
        let truth = self.observed_type_truth(Scope::Own, expression, reading, &mut |operator| {
            operators.push(operator);
        });
        (truth, operators)
    }

    fn observed_type_truth(
        &self,
        scope: Scope<'_>,
        expression: ExpressionHandle,
        reading: Reading,
        observe: &mut impl FnMut(StaticOperatorRead),
    ) -> Option<TypeTruth> {
        let truth = self.evaluate_type_truth(scope, expression, reading, observe);
        if matches!(scope, Scope::Own) && matches!(truth, Some(TypeTruth::Known(_))) {
            let table = &self.typed.expression_table;
            let type_equation = match table.expression(expression) {
                ExpressionNode::Binary(binary) => {
                    binary.operator == crate::source_state::expression::BinaryOperator::Equal
                        && matches!(
                            table.expression(binary.left),
                            ExpressionNode::TypeExpression(_)
                        )
                        && matches!(
                            table.expression(binary.right),
                            ExpressionNode::TypeExpression(_)
                        )
                }
                ExpressionNode::Unary(_) => false,
                _ => return truth,
            };
            observe(StaticOperatorRead {
                expression,
                type_equation,
            });
        }
        truth
    }

    fn evaluate_type_truth(
        &self,
        scope: Scope<'_>,
        expression: ExpressionHandle,
        reading: Reading,
        observe: &mut impl FnMut(StaticOperatorRead),
    ) -> Option<TypeTruth> {
        use crate::source_state::expression::{BinaryOperator, UnaryOperator};
        if !expression.is_valid() {
            return None;
        }
        let table = &self.typed.expression_table;
        match table.expression(expression) {
            ExpressionNode::Boolean(value) if reading == Reading::Stated => {
                Some(TypeTruth::Known(*value))
            }
            ExpressionNode::Name(path) if matches!(scope, Scope::Own) => {
                let resolved = path.resolved_symbol()?;
                if table.name_path_members(path.members).len() != 1 {
                    return None;
                }
                self.static_truths
                    .iter()
                    .rev()
                    .find(|(symbol, _)| *symbol == resolved)
                    .map(|(_, truth)| TypeTruth::Known(*truth))
            }
            ExpressionNode::Member(_) => {
                self.carrier_member(scope, expression)
                    .map(|truth| match truth {
                        Some(truth) => TypeTruth::Known(truth),
                        None => TypeTruth::Open,
                    })
            }
            ExpressionNode::Call(call) if reading != Reading::Value => {
                let (bindings, value) = self.contract_value(scope, call)?;
                self.observed_type_truth(Scope::Callee(&bindings), value, Reading::Stated, observe)
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => Some(
                match self.observed_type_truth(scope, unary.operand, reading, observe)? {
                    TypeTruth::Known(truth) => TypeTruth::Known(!truth),
                    TypeTruth::Open => TypeTruth::Open,
                },
            ),
            ExpressionNode::Binary(binary) => {
                let literal = |handle: ExpressionHandle| match handle
                    .is_valid()
                    .then(|| table.expression(handle))
                {
                    Some(ExpressionNode::Boolean(value)) => Some(*value),
                    _ => None,
                };
                let compare = |truth: TypeTruth, value: bool| match truth {
                    TypeTruth::Known(truth) => TypeTruth::Known(truth == value),
                    TypeTruth::Open => TypeTruth::Open,
                };
                match binary.operator {
                    BinaryOperator::Equal => {
                        if let (
                            Some(ExpressionNode::TypeExpression(left)),
                            Some(ExpressionNode::TypeExpression(right)),
                        ) = (
                            binary
                                .left
                                .is_valid()
                                .then(|| table.expression(binary.left)),
                            binary
                                .right
                                .is_valid()
                                .then(|| table.expression(binary.right)),
                        ) {
                            return self
                                .closed_type_equation(scope, *left, *right)
                                .map(TypeTruth::Known);
                        }
                        match (
                            self.observed_type_truth(scope, binary.left, reading, observe),
                            self.observed_type_truth(scope, binary.right, reading, observe),
                        ) {
                            (Some(TypeTruth::Known(left)), Some(right)) => {
                                Some(compare(right, left))
                            }
                            (Some(left), Some(TypeTruth::Known(right))) => {
                                Some(compare(left, right))
                            }
                            (Some(TypeTruth::Open), Some(TypeTruth::Open)) => Some(TypeTruth::Open),
                            (Some(truth), None) => {
                                literal(binary.right).map(|value| compare(truth, value))
                            }
                            (None, Some(truth)) => {
                                literal(binary.left).map(|value| compare(truth, value))
                            }
                            (None, None) => None,
                        }
                    }
                    BinaryOperator::And => {
                        let left =
                            self.observed_type_truth(scope, binary.left, reading, observe)?;
                        let right =
                            self.observed_type_truth(scope, binary.right, reading, observe)?;
                        Some(match (left, right) {
                            (TypeTruth::Known(false), _) | (_, TypeTruth::Known(false)) => {
                                TypeTruth::Known(false)
                            }
                            (TypeTruth::Known(true), TypeTruth::Known(true)) => {
                                TypeTruth::Known(true)
                            }
                            _ => TypeTruth::Open,
                        })
                    }
                    BinaryOperator::Or => {
                        let left =
                            self.observed_type_truth(scope, binary.left, reading, observe)?;
                        let right =
                            self.observed_type_truth(scope, binary.right, reading, observe)?;
                        Some(match (left, right) {
                            (TypeTruth::Known(true), _) | (_, TypeTruth::Known(true)) => {
                                TypeTruth::Known(true)
                            }
                            (TypeTruth::Known(false), TypeTruth::Known(false)) => {
                                TypeTruth::Known(false)
                            }
                            _ => TypeTruth::Open,
                        })
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Scalar lenders and byte elements keep the registered carrier's exact
    /// storage identity. Their callers cannot substitute a destination type.
    pub(in crate::read) fn plain_scalar_storage(
        &mut self,
        id: MachineId,
        scalar: ScalarType,
    ) -> Checked<semantic_vocabulary::StructuralTypeId> {
        let reference = self.plain_scalar_reference(id, scalar)?;
        self.storage_type(id, reference, ValueType::plain(scalar))
    }

    pub(in crate::read) fn plain_scalar_reference(
        &self,
        id: MachineId,
        scalar: ScalarType,
    ) -> Checked<TypeReferenceHandle> {
        let atom = scalar_atom(scalar, id)?;
        let symbol = self
            .typed
            .symbols
            .builtin_atom_symbol(atom)
            .ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Type("scalar lender has no registered builtin"),
                )
            })?;
        self.typed
            .type_reference_table
            .find_arithmetic_result_type_reference(
                symbol,
                numerics::arithmetic::ArithmeticDomain::Exact,
            )
            .ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Type("scalar lender has no registered type occurrence"),
                )
            })
    }

    /// A formal's, local's, result's or field's type: a record when the
    /// type is a `Named` data declaration, else whatever the scalar route
    /// says, including its refusals.
    /// Describe the actual carrier without interpreting or establishing its
    /// declared domains. Full qualification remains in the ABI/source contract.
    pub(in crate::read) fn storage_carrier(
        &self,
        id: MachineId,
        mut handle: TypeReferenceHandle,
    ) -> Checked<TypeReferenceHandle> {
        if self.type_purpose == crate::read::storage_metadata::TypePurpose::Value {
            return Ok(handle);
        }
        let mut visiting = Vec::new();
        loop {
            if !self
                .typed
                .type_reference_table
                .contains_type_reference(handle)
                || visiting.contains(&handle)
            {
                return Err(refuse_at(
                    id,
                    Unserved::Type("invalid constrained storage carrier"),
                ));
            }
            visiting.push(handle);
            match self.typed.type_reference_table.type_reference(handle) {
                TypeReferenceNode::Constrained { base_type, .. } => handle = *base_type,
                _ => return Ok(handle),
            }
        }
    }

    pub(in crate::read) fn value_type(
        &mut self,
        id: MachineId,
        handle: TypeReferenceHandle,
    ) -> Checked<ValueType> {
        if self.mathematical
            && let Some((declaration, domain)) =
                crate::read::mathematics::field_domain(self.typed, handle)
        {
            if let Some((_, record)) = self
                .mathematical_fields
                .iter()
                .find(|(known, _)| known == &domain)
            {
                return Ok(ValueType::record(*record));
            }
            // These domains participate only in the mathematical signature.
            // Their source type must never supply a runtime layout.
            let record = self.push_record_row(
                crate::body::RecordType {
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    cleanup: None,
                    identity: self.typed.package_qualified_type_identity_text(handle),
                    shape: crate::StorageShape::Opaque,
                    requires: Vec::new(),
                    authored_layout: false,
                    erased: Vec::new(),
                },
                crate::read::places::RecordSource {
                    constant_input_owner: None,
                    declaration,
                    application: None,
                    cleanup: None,
                    region_owner: symbols::SymbolHandle::invalid(),
                    fields: Vec::new(),
                    cases: Vec::new(),
                    erased: Vec::new(),
                },
            );
            self.mathematical_fields.push((domain, record));
            return Ok(ValueType::record(record));
        }
        if let Some(witness) = self.package_witness_type(id, handle)? {
            return Ok(witness);
        }
        // A machine premise or an applied data invariant can supply a type
        // parameter. The data binder need not appear in the machine's value
        // scope. Read its argument in the frame where that argument was written.
        if let Some(TypeReferenceNode::Named { symbol, .. }) = self
            .typed
            .contains_type_reference(handle)
            .then(|| self.typed.type_reference_table.type_reference(handle))
            && self.typed.symbols.symbols().nodes().is_valid(*symbol)
            && self.typed.symbols.get(*symbol).kind == symbols::SymbolKind::TypeParameter
            && self
                .scope
                .iter()
                .find(|(binder, _)| binder == symbol)
                .is_none_or(|(_, bound)| matches!(bound, ValueType::Rigid(_)))
        {
            let supplied = self
                .source_scope
                .supplied_type_reference(self.typed, handle)
                .map_err(|detail| refuse_at(id, Unserved::Type(detail)))?;
            let readable = self.source_head_is_readable(supplied.reference, &self.scope);
            if supplied.reference != handle && readable {
                let outer = std::mem::replace(&mut self.source_scope, supplied.scope);
                let result = self.value_type(id, supplied.reference);
                self.source_scope = outer;
                return result;
            }
        }
        // A type parameter in scope is what the scope says it stands for,
        // found by the binder's symbol.
        if handle.is_valid()
            && let TypeReferenceNode::Named { symbol, .. } =
                self.typed.type_reference_table.type_reference(handle)
            && symbol.is_valid()
            && let Some((_, bound)) = self.scope.iter().find(|(binder, _)| binder == symbol)
        {
            return match *bound {
                ValueType::Rigid(rigid) if !self.reading_schema => {
                    self.parameter_storage(id, rigid, handle)
                }
                value => Ok(value),
            };
        }
        // Data indexed by values is one type of the mathematical signature
        // at every application (`families`).
        if self.mathematical
            && handle.is_valid()
            && let TypeReferenceNode::Generic { base_symbol, .. } =
                self.typed.type_reference_table.type_reference(handle)
            && base_symbol.is_valid()
            && let Some(data) = self.typed.unique_data_definition_by_symbol(*base_symbol)
            && self.is_family(data)
        {
            return self.family_record(id, data);
        }
        if let Some(atomic) = self.atomic_type(id, handle)? {
            return Ok(atomic);
        }
        if handle.is_valid()
            && let TypeReferenceNode::Callable { contract } =
                self.typed.type_reference_table.type_reference(handle)
        {
            return self.callable_type(id, *contract).map(ValueType::plain);
        }
        if handle.is_valid()
            && let Some(view) = self.view_type(id, handle)?
        {
            return Ok(view);
        }
        if handle.is_valid()
            && let Some(reference) = self.reference_type(id, handle)?
        {
            return Ok(reference);
        }
        if handle.is_valid()
            && let TypeReferenceNode::FixedArray {
                element_type,
                length,
            } = self.typed.type_reference_table.type_reference(handle)
        {
            return self.array_type(id, handle, *element_type, length);
        }
        if handle.is_valid()
            && let TypeReferenceNode::Named { symbol, .. } =
                self.typed.type_reference_table.type_reference(handle)
            && symbol.is_valid()
            && self.typed.symbols.builtin_type_atom(*symbol).is_none()
            && self.data_declaration(*symbol).is_some()
        {
            return self.record_at(id, handle);
        }
        if handle.is_valid()
            && let TypeReferenceNode::Generic {
                arguments,
                lifetime_arguments,
                ..
            } = self.typed.type_reference_table.type_reference(handle)
            && !arguments.is_empty()
            && lifetime_arguments.is_empty()
            && (self.typed.data_application_definition(handle).is_some()
                || self.typed.closed_data_definition(handle).is_some()
                || self.typed.layout_storage_arguments(handle).is_some())
        {
            return self.record_at(id, handle);
        }
        if handle.is_valid()
            && let TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } = self.typed.type_reference_table.type_reference(handle)
        {
            return self.qualified_type(id, *base_type, *constraints);
        }
        // An explicit lifetime belongs to this occurrence, even if other
        // arguments select a shared record layout. Check those lifetimes
        // against the template before using the applied record's storage.
        if handle.is_valid()
            && let TypeReferenceNode::Generic {
                base_symbol,
                lifetime_arguments,
                arguments,
                ..
            } = self.typed.type_reference_table.type_reference(handle)
            && base_symbol.is_valid()
            && self.typed.symbols.builtin_type_atom(*base_symbol).is_none()
            && let Some(data) = self.data_declaration(*base_symbol)
            && ((arguments.is_empty() && data.type_parameters.is_empty())
                || (!lifetime_arguments.is_empty()
                    && !arguments.is_empty()
                    && (self.typed.data_application_definition(handle).is_some()
                        || self.typed.closed_data_definition(handle).is_some())))
        {
            use crate::read::places::RetainedLifetime;
            use crate::source_state::type_identity::{
                lifetime_parameter_identity, lifetime_parameter_name,
            };
            let typed = self.typed;
            let table = &typed.type_reference_table;
            let retained: Vec<RetainedLifetime<'_>> = table
                .operand_lifetimes(handle)
                .iter()
                .map(|region| {
                    if region.declaration.is_valid() {
                        RetainedLifetime::Resolved(
                            lifetime_parameter_name(typed, *region).map(|name| name.as_str()),
                        )
                    } else {
                        RetainedLifetime::Open
                    }
                })
                .collect();
            let owner = match table.operand_lifetime_owner(handle) {
                retained if retained.is_valid() => retained,
                _ => self.lifetime_owner,
            };
            crate::read::places::lifetime_application(
                id,
                data.lifetime_parameters.len(),
                lifetime_arguments,
                &retained,
                |tag| owner.is_valid() && lifetime_parameter_identity(typed, owner, tag).is_some(),
            )?;
            // The occurrence is kept as the record's source application,
            // as a bare `Inner` is: the product's correspondence needs one
            // for every nominal record, however its type was written.
            return self.record_at(id, handle);
        }
        self.scalar_type(id, handle).map(ValueType::plain)
    }

    /// `T in D & E`: the carrier `T` and the domains its type carries, read
    /// from each constraint node's kind and symbol and never from a spelling.
    /// An arithmetic policy and a declared domain are members of the one
    /// qualification (`body::Qualification`), on a scalar or a data carrier.
    ///
    /// numeric_values.md, "Overflow policies": "A type may carry any number
    /// of value qualifications but at most one arithmetic policy", and a
    /// policy qualifies an integer.
    ///
    /// Refused by name: `Trapping`, whose every operation is its own `Trap`
    /// site; a compiler-owned domain; and the declared domains whose meaning
    /// needs more than their own declaration (`declared_domain`).
    fn qualified_type(
        &mut self,
        id: MachineId,
        base_type: TypeReferenceHandle,
        constraints: arena::HandleSpan<crate::source_state::types::TypeConstraintNode>,
    ) -> Checked<ValueType> {
        let carrier = self.value_type(id, base_type)?;
        let qualification =
            self.type_qualification(id, carrier, constraints, DomainSpelling::CompleteType)?;
        let result = carrier
            .qualified(qualification)
            .ok_or_else(|| refuse_at(id, Unserved::Type("domain on a type parameter")))?;
        for domain in qualification.domains.members() {
            if !carrier.qualification().domains.contains(domain) {
                let at = self.written_domain(constraints, domain);
                self.declared_domain(id, domain, result, at)?;
            }
        }
        if let Some(view) =
            self.try_placed_access_view(id, carrier, qualification, carrier.regions())?
        {
            return Ok(view);
        }
        Ok(result)
    }

    /// Read the qualification once for both type formation and casts. Type
    /// formation admits new domains; a clause cast can only retain domains
    /// already checked on its operand.
    fn type_qualification(
        &self,
        id: MachineId,
        carrier: ValueType,
        constraints: arena::HandleSpan<crate::source_state::types::TypeConstraintNode>,
        spelling: DomainSpelling,
    ) -> Checked<Qualification> {
        use crate::source_state::types::{DomainConstraintSubject, TypeConstraintNode};
        use numerics::arithmetic::ArithmeticDomain;
        let unserved = |what| Err(refuse_at(id, Unserved::Type(what)));
        let mut qualification = carrier.qualification();
        let mut written = qualification.domains;
        let typed = self.typed;
        for constraint in typed.type_reference_table.constraints(constraints) {
            match constraint {
                TypeConstraintNode::ArithmeticDomain(ArithmeticDomain::Exact) => {}
                TypeConstraintNode::ArithmeticDomain(policy) => {
                    if qualification.policy.is_some() {
                        return unserved("constrained by more than one arithmetic policy");
                    }
                    if !matches!(carrier, ValueType::Scalar(ScalarType::Integer(_), _)) {
                        return unserved("arithmetic policy on a type that is not an integer");
                    }
                    qualification.policy = Policy::of_domain(*policy);
                }
                TypeConstraintNode::Domain(domain)
                    if domain.subject == DomainConstraintSubject::Declared =>
                {
                    self.named_domain(id, domain)?;
                    let instance = self.supplied_domain_instance(
                        id,
                        crate::body::DomainInstance {
                            declaration: domain.symbol,
                            identity: domain.semantic_id,
                        },
                    )?;
                    written = written.with(instance).ok_or_else(|| {
                        refuse_at(id, Unserved::Type("constrained by one domain twice or by more than four declared domains"),
                        )
                    })?;
                    qualification.domains = match spelling {
                        DomainSpelling::CompleteType => {
                            self.with_refinement(id, qualification.domains, instance)?
                        }
                        DomainSpelling::CastCoordinate => written,
                    };
                }
                TypeConstraintNode::Domain(_) => {
                    return unserved("constrained by a compiler-owned domain");
                }
                TypeConstraintNode::Named(_) => {
                    return unserved("constrained by a name no declaration answers");
                }
            }
        }
        Ok(qualification)
    }

    /// Resolve a forwarded domain telescope to its prepared application in the
    /// supplying scope. An out-of-scope argument still owes the ordinary check.
    pub(in crate::read) fn supplied_domain_instance(
        &self,
        id: MachineId,
        domain: crate::body::DomainInstance,
    ) -> Checked<crate::body::DomainInstance> {
        let typed = self.typed;
        let Some(application) = typed
            .domain_application(domain.declaration, domain.identity)
            .filter(|application| !application.is_closed)
        else {
            return Ok(domain);
        };
        let scope = &self.source_scope;
        let mut arguments = Vec::with_capacity(application.arguments.len());
        for &argument in &application.arguments {
            let held = scope
                .supplied_type_reference(typed, argument)
                .map_err(|detail| refuse_at(id, Unserved::Type(detail)))?;
            // Reading a composite type in the outer frame can still leave
            // another substitution unresolved. Its raw handle is not evidence.
            let identity = scope.type_identity(typed, argument);
            if !identity.is_valid()
                || !scope.admits_argument(typed, argument)
                || identity != typed.normalized_type_identity(held.reference)
            {
                return Ok(domain);
            }
            arguments.push(held.reference);
        }
        if arguments == application.arguments {
            return Ok(domain);
        }
        let definition = typed.domain_definition(domain.declaration).ok_or_else(|| {
            refuse_at(
                id,
                Unserved::Type("forwarded domain without its declaration"),
            )
        })?;
        let label = crate::source_state::domain::indexed_domain_instance_name(
            typed,
            definition,
            typed.domain_type_parameters(definition),
            &arguments,
        )
        .map_err(|_| {
            refuse_at(
                id,
                Unserved::Type("forwarded domain without its complete coordinate"),
            )
        })?;
        let identity = typed
            .semantic_domains
            .lookup(&label)
            .filter(|&identity| {
                typed
                    .domain_application(domain.declaration, identity)
                    .is_some()
            })
            .ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Type("forwarded domain without its prepared application"),
                )
            })?;
        Ok(crate::body::DomainInstance {
            declaration: domain.declaration,
            identity,
        })
    }

    pub(in crate::read) fn with_refinement(
        &self,
        id: MachineId,
        mut domains: crate::body::DomainSet,
        mut member: crate::body::DomainInstance,
    ) -> Checked<crate::body::DomainSet> {
        while !domains.contains(member) {
            let definition = self.domain_theory(id, member)?;
            domains = domains
                .with(member)
                .ok_or_else(|| refuse_at(id, Unserved::Type("more than four declared domains")))?;
            let Some(parent) =
                crate::source_state::domain::refinement_parent(self.typed, definition)
            else {
                break;
            };
            member = crate::body::DomainInstance {
                declaration: parent.domain_symbol,
                identity: parent.semantic_domain,
            };
        }
        Ok(domains)
    }

    /// The parent is part of the hypothetical subject of the child's
    /// declaration. Actual cast operands still owe that membership.
    pub(in crate::read) fn declaration_subject(
        &mut self,
        id: MachineId,
        definition: &crate::source_state::domain::DomainDefinition,
    ) -> Checked<ValueType> {
        let carrier = self.value_type(id, definition.target_type)?;
        let Some(parent) = crate::source_state::domain::refinement_parent(self.typed, definition)
        else {
            return Ok(carrier);
        };
        let mut qualification = carrier.qualification();
        qualification.domains = self.with_refinement(
            id,
            qualification.domains,
            crate::body::DomainInstance {
                declaration: parent.domain_symbol,
                identity: parent.semantic_domain,
            },
        )?;
        carrier
            .qualified(qualification)
            .ok_or_else(|| refuse_at(id, Unserved::Type("domain on a type parameter")))
    }

    /// One intermediate coordinate of a simultaneous cast. Its displayed
    /// domains need a complete carrier only at the input and result of the run.
    pub(in crate::read) fn cast_coordinate_type(
        &mut self,
        id: MachineId,
        handle: TypeReferenceHandle,
    ) -> Checked<ValueType> {
        if let TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } = self.typed.type_reference_table.type_reference(handle)
        {
            let carrier = self.value_type(id, *base_type)?;
            let qualification =
                self.type_qualification(id, carrier, *constraints, DomainSpelling::CastCoordinate)?;
            return carrier
                .qualified(qualification)
                .ok_or_else(|| refuse_at(id, Unserved::Type("domain on a type parameter")));
        }
        self.value_type(id, handle)
    }

    /// Read a scalar domain cast's result without forming a new domain or
    /// storage representation. Its carrier and retained domains must come
    /// from the already checked operand; additions need establishment proof.
    pub(in crate::read) fn scalar_domain_cast_type(
        &self,
        id: MachineId,
        handle: TypeReferenceHandle,
        before: ValueType,
    ) -> Checked<ValueType> {
        let after = self.qualified_scalar_type(id, handle)?;
        if before.qualified(Qualification::NONE) != after.qualified(Qualification::NONE) {
            return Err(refuse_at(
                id,
                Unserved::Typing("domain cast entry that changes the carrier"),
            ));
        }
        if !after
            .qualification()
            .domains
            .is_subset_of(&before.qualification().domains)
        {
            return Err(refuse_at(
                id,
                Unserved::Contract("domain establishment in a clause term"),
            ));
        }
        Ok(after)
    }

    pub(in crate::read) fn qualified_scalar_type(
        &self,
        id: MachineId,
        handle: TypeReferenceHandle,
    ) -> Checked<ValueType> {
        if handle.is_valid() {
            match self.typed.type_reference_table.type_reference(handle) {
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => {
                    let carrier = self.qualified_scalar_type(id, *base_type)?;
                    let qualification = self.type_qualification(
                        id,
                        carrier,
                        *constraints,
                        DomainSpelling::CompleteType,
                    )?;
                    return carrier.qualified(qualification).ok_or_else(|| {
                        refuse_at(id, Unserved::Type("domain on a type parameter"))
                    });
                }
                TypeReferenceNode::Named { symbol, .. } => {
                    if let Some((_, bound @ ValueType::Scalar(..))) =
                        self.scope.iter().find(|(binder, _)| binder == symbol)
                    {
                        return Ok(*bound);
                    }
                }
                _ => {}
            }
        }
        self.scalar_type(id, handle).map(ValueType::plain)
    }

    /// Rejects a type whose domain name no domain visible from its source
    /// has, as typing classified it: `state_contracts.md`, "Statements after
    /// a call that never returns": "an unknown machine name or malformed
    /// type is an error wherever it appears". A name typing did not bind but
    /// that some visible domain has (a domain of another carrier, two
    /// visible candidates) is left to `declared_domain`, which refuses what
    /// it does not read.
    fn named_domain(
        &self,
        id: MachineId,
        domain: &crate::source_state::types::DomainConstraint,
    ) -> Checked<()> {
        if self.typed.domain_definition(domain.symbol).is_some() || !domain.names_no_visible_domain
        {
            return Ok(());
        }
        let Some(written) = domain.source_selection else {
            return Ok(());
        };
        let name = domain.name.as_str();
        Err(crate::reject(
            id,
            crate::SourceOrigin::of(written.source_span),
            format!(
                "this type names the domain `{name}`, but no domain of that name is visible here: \
                 an unknown name in a type is an error wherever it appears"
            ),
        ))
    }

    /// Whether the checker reads the declared domain `domain` on `carrier`:
    /// it must be a domain of exactly that carrier (domains.md,
    /// "Carrier-exact membership": "form membership against the domain's
    /// exact resolved applied carrier"), with nothing typing left unserved
    /// on it.
    ///
    /// A domain whose meaning is not on its own declaration is refused by
    /// name until the checker reads that meaning: an alias (its expansion),
    /// a child (a type carrying it carries every ancestor), an indexed or
    /// carrier-generic family (its application), and a domain that selects
    /// a cleanup machine.
    pub(in crate::read) fn declared_domain(
        &mut self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        carrier: ValueType,
        at: crate::SourceOrigin,
    ) -> Checked<()> {
        self.form_domain(id, domain, carrier, at, DomainUse::Retained)
    }

    pub(in crate::read) fn form_domain(
        &mut self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        carrier: ValueType,
        at: crate::SourceOrigin,
        use_site: DomainUse,
    ) -> Checked<()> {
        let unserved = |what| Err(refuse_at(id, Unserved::Type(what)));
        let typed = self.typed;
        let definition = self.domain_theory(id, domain)?;
        self.served(id, domain.declaration)?;
        let declaration = typed.domain_definition(domain.declaration).ok_or_else(|| {
            refuse_at(
                id,
                Unserved::Type("domain application lost its declaring family"),
            )
        })?;
        self.domain_type_bounds(id, declaration, carrier, at)?;
        self.check_domain_carrier_eligibility(id, domain, definition, at)?;
        if definition.alias.is_some() {
            return unserved("constrained by a domain alias");
        }
        if !typed.domain_type_parameters(definition).is_empty()
            || !definition.index_arguments.is_empty()
        {
            return unserved("constrained by a generic or indexed domain family");
        }
        if definition.cleanup_selection.is_some() {
            return unserved("constrained by a domain that selects a cleanup machine");
        }
        let parent = crate::source_state::domain::refinement_parent(typed, definition);
        let Some(plain) = carrier.qualified(crate::body::Qualification::NONE) else {
            return unserved("domain on a type parameter");
        };
        let subject =
            match self.logical_byte_domain_carrier(id, definition.target_type, Some(plain))? {
                Some(subject) => subject,
                None => {
                    // A domain on a bare lifetime-parameterized record describes
                    // that declaration, not a new elided loan. The qualified
                    // occurrence already carries its exact record and regions.
                    if let TypeReferenceNode::Named { symbol, .. } = typed
                        .type_reference_table
                        .type_reference(definition.target_type)
                        && self.data_declaration(*symbol).is_some_and(|data| {
                            !data.lifetime_parameters.is_empty()
                                && data.type_parameters.is_empty()
                                && data.generic_instance.is_none()
                        })
                    {
                        let previous = std::mem::replace(
                            &mut self.elision,
                            crate::read::regions::Elision::Declaration,
                        );
                        let subject = self.value_type(id, definition.target_type);
                        self.elision = previous;
                        crate::read::places::with_regions(subject?, plain.regions())
                    } else {
                        self.value_type(id, definition.target_type)?
                    }
                }
            };
        let mut required = subject.qualification();
        let parent = parent.map(|parent| crate::body::DomainInstance {
            declaration: parent.domain_symbol,
            identity: parent.semantic_domain,
        });
        if let Some(instance) = parent
            && !required.domains.contains(instance)
        {
            required.domains = required
                .domains
                .with(instance)
                .ok_or_else(|| refuse_at(id, Unserved::Type("more than four declared domains")))?;
        }
        if required.policy.is_some() {
            return unserved("a domain declared on an arithmetic-policy-qualified carrier");
        }
        if subject.qualified(Qualification::NONE) != Some(plain)
            && !self.represented_domain_carrier(id, plain, subject, definition)?
        {
            return unserved("constrained by a domain declared on another carrier");
        }
        if let Some(missing) = required
            .domains
            .members()
            .find(|required| !carrier.qualification().domains.contains(*required))
        {
            return Err(crate::reject(
                id,
                at,
                format!(
                    "the carrier of domain {} requires membership in {}",
                    self.domain_named(domain),
                    self.domain_named(missing),
                ),
            ));
        }
        if !declaration.content_projections.is_empty()
            && (!matches!(plain, ValueType::Record(..))
                || crate::source_state::byte_predicates::byte_slice_domain_predicate(
                    typed, definition,
                )
                .is_some())
        {
            return unserved("a content projection without an ordinary structural carrier");
        }
        self.admitted_declarations.include(domain.declaration);
        // The tested expression owns the substituted predicate, including any
        // rigid const index in its machine's scope. It never qualifies a value.
        if matches!(use_site, DomainUse::Predicate)
            && definition.has_complete_predicate_theory()
            && self.require_domain_predicate_form(id, declaration)
        {
            return Ok(());
        }
        // Primitive byte domains already retain their predicate on the byte
        // storage descriptor. Ordinary scalar/record domains need their own
        // generic declaration alongside the instantiated use-site clauses.
        if crate::source_state::byte_predicates::byte_slice_domain_predicate(typed, definition)
            .is_none()
            && !self.declared_domains.iter().any(|declared| {
                declared.instance == domain && declared.carrier.erased() == plain.erased()
            })
        {
            // An unused child can be the only occurrence of this parent application.
            // The published prerequisite must have an identity before the child uses it.
            if let Some(parent) = parent {
                self.declared_domain(id, parent, carrier, at)?;
            }
            let schema_scope = typed
                .domain_application(domain.declaration, domain.identity)
                .filter(|application| !application.is_closed)
                .map(|_| crate::read::traits::RequirementTypeScope {
                    values: self.scope.clone(),
                    source: self.source_scope.clone(),
                });
            let content_projection = self.form_content_projection(id, declaration, plain)?;
            self.declared_domains.push(crate::read::DeclaredDomain {
                content_projection,
                schema_scope,
                instance: domain,
                carrier: plain,
                required_memberships: required.domains,
                predicate: None,
                complete_predicate_theory: false,
            });
        }
        Ok(())
    }

    /// Domain formation and executable membership follow the same retained
    /// LayoutStorage<T, L> to its exact semantic T, including after a projection.
    pub(in crate::read) fn represented_domain_carrier(
        &mut self,
        id: MachineId,
        actual: ValueType,
        subject: ValueType,
        definition: &crate::source_state::domain::DomainDefinition,
    ) -> Checked<bool> {
        let typed = self.typed;
        let ValueType::Record(record, ..) = actual else {
            return Ok(false);
        };
        let Some(layout) = self
            .record_sources
            .get(record)
            .and_then(|source| source.application.as_ref())
            .and_then(|application| typed.layout_storage_arguments(application.reference))
        else {
            return Ok(false);
        };
        if self.value_type(id, layout.semantic_type)? != subject {
            return Ok(false);
        }
        let unserved = |what| Err(refuse_at(id, Unserved::Type(what)));
        if !subject.qualification().domains.is_empty()
            || crate::source_state::domain::refinement_parent(typed, definition).is_some()
        {
            return unserved("a qualified domain carrier on laid layout storage");
        }
        let Some(declaration) = typed.domain_definition(definition.symbol) else {
            return unserved("domain application lost its declaring family");
        };
        if !declaration.content_projections.is_empty() {
            return unserved("a content projection on laid layout storage");
        }
        if definition.predicate_presence != language_core::DomainPredicatePresence::Absent
            || !definition.facts.is_empty()
        {
            return unserved("a predicate domain on laid layout storage");
        }
        Ok(true)
    }

    /// Where `T in D` wrote the domain `domain`: the constraint typing
    /// selected for it, or no position when typing kept none.
    fn written_domain(
        &self,
        constraints: arena::HandleSpan<crate::source_state::types::TypeConstraintNode>,
        domain: crate::body::DomainInstance,
    ) -> crate::SourceOrigin {
        self.typed
            .type_reference_table
            .constraints(constraints)
            .iter()
            .find_map(|constraint| match constraint {
                crate::source_state::types::TypeConstraintNode::Domain(written)
                    if written.symbol == domain.declaration
                        && written.semantic_id == domain.identity =>
                {
                    written.source_selection
                }
                _ => None,
            })
            .map_or(
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                |written| crate::SourceOrigin::of(written.source_span),
            )
    }

    /// Whether `carrier` meets the type bounds the domain family
    /// `declaration` puts on its carrier parameter (ownership.md, "type
    /// properties": `domain<T [copy]> T::Plain` admits only a `copy` `T`).
    ///
    /// The carrier is judged by the record the reader built from its exact
    /// declaration, so another package's `data` with the same name never
    /// answers for it. A carrier that is not `copy` breaks the rule and is
    /// rejected where the type names the domain. Only `[copy]` on the
    /// carrier parameter itself is read: a `[linear]` or `carry(...)` bound,
    /// or a bound on another parameter, is refused by name until the reader
    /// judges it.
    fn domain_type_bounds(
        &self,
        id: MachineId,
        declaration: &crate::source_state::domain::DomainDefinition,
        carrier: ValueType,
        at: crate::SourceOrigin,
    ) -> Checked<()> {
        let unserved = |what| Err(refuse_at(id, Unserved::Type(what)));
        let typed = self.typed;
        for parameter in typed.domain_type_parameters(declaration) {
            if parameter.bounds == crate::source_state::data::DataProperties::default() {
                continue;
            }
            let names_carrier = parameter.kind
                == crate::source_state::data::TypeParameterKind::Type
                && matches!(
                    typed.type_reference_table.type_reference(declaration.target_type),
                    TypeReferenceNode::Named { symbol, .. } if *symbol == parameter.symbol
                );
            let copy_bound = crate::source_state::data::DataProperties {
                multiplicity: language_core::Multiplicity::Unrestricted,
            };
            if !names_carrier || parameter.bounds != copy_bound {
                return unserved("domain application needs its declared type bounds");
            }
            let copies = match carrier {
                ValueType::Scalar(..) => true,
                ValueType::Record(record, _, _) => self.data_type(id, record)?.is_copyable(),
                ValueType::Rigid(_) => return unserved("domain on a type parameter"),
            };
            if !copies {
                return Err(crate::reject(
                    id,
                    at,
                    format!(
                        "the domain `{}` admits only a `copy` carrier, and this carrier is not \
                         `copy`: a type argument must meet the bounds of the parameter it fills",
                        declaration.name.as_str(),
                    ),
                ));
            }
        }
        Ok(())
    }

    /// Check every static carrier-eligibility conjunct of an applied domain
    /// before admitting the application or reading its value predicates.
    /// `generics.md`, "Integer carrier constraints": failure rejects the
    /// application as invalid, never as an empty domain; conjunct position
    /// does not matter.
    fn check_domain_carrier_eligibility(
        &mut self,
        id: MachineId,
        domain: crate::body::DomainInstance,
        definition: &crate::source_state::domain::DomainDefinition,
        at: crate::SourceOrigin,
    ) -> Checked<()> {
        use crate::source_state::domain::ProofFact;
        use crate::source_state::expression::BinaryOperator;

        let table = &self.typed.expression_table;
        let facts = self.typed.proof_facts.span_or_empty(definition.facts);
        let mut conjuncts = Vec::new();
        for fact in facts {
            let ProofFact::Expression(expression) = fact else {
                continue;
            };
            let mut pending = vec![*expression];
            while let Some(current) = pending.pop() {
                if !current.is_valid() {
                    continue;
                }
                if let ExpressionNode::Binary(binary) = table.expression(current)
                    && binary.operator == BinaryOperator::And
                    && self.clause_truth(current).is_none()
                {
                    pending.push(binary.right);
                    pending.push(binary.left);
                } else {
                    conjuncts.push(current);
                }
            }
        }
        for conjunct in conjuncts {
            match self.read_static_truth(id, definition.symbol, conjunct, Reading::Clause)? {
                Some(TypeTruth::Known(true)) => {}
                Some(TypeTruth::Known(false)) => {
                    return Err(crate::reject(
                        id,
                        at,
                        format!(
                            "the carrier does not satisfy admission requirement `{}` of domain \
                             {}: an ineligible carrier application is rejected, not an empty \
                             domain",
                            table.display_name(conjunct),
                            self.domain_named(domain),
                        ),
                    ));
                }
                Some(TypeTruth::Open) if !self.reading_schema => {
                    return Err(crate::reject(
                        id,
                        at,
                        format!(
                            "the generic body does not establish admission requirement `{}` of \
                             domain {} for its type parameter",
                            table.display_name(conjunct),
                            self.domain_named(domain),
                        ),
                    ));
                }
                Some(TypeTruth::Open) | None => {}
            }
        }
        Ok(())
    }

    /// A state's result: the invalid handle and `Unit` are both a Unit
    /// machine, because that is how the typed trees record "no result".
    pub(in crate::read) fn result_type(
        &mut self,
        id: MachineId,
        handle: TypeReferenceHandle,
    ) -> Checked<Option<ValueType>> {
        if !handle.is_valid() {
            return Ok(None);
        }
        // Every other node kind goes through `scalar_type`'s exhaustive match.
        if matches!(
            self.typed.type_reference_table.type_reference(handle),
            TypeReferenceNode::Unit
        ) {
            return Ok(None);
        }
        self.value_type(id, handle).map(Some)
    }

    /// An integer literal that stage 04 left without a landed type: it lands
    /// in the type its context expects (`wiki/spec/language/domains.md`,
    /// "Literals and expected types").
    /// Whether `expression` is wholly anonymous: an integer or decimal
    /// literal no suffix landed, or a binary operation over two such
    /// operands. numeric_values.md: "Decimal literals and wholly anonymous
    /// arithmetic denote exact rationals", so such a tree has no carrier of
    /// its own and lands, complete, in its context's type
    /// (`anonymous_value`). Its partner in a binary operation is therefore
    /// read first.
    pub(in crate::read) fn wholly_anonymous(&self, expression: ExpressionHandle) -> bool {
        let table = &self.typed.expression_table;
        let mut pending = vec![expression];
        while let Some(expression) = pending.pop() {
            if !expression.is_valid() {
                return false;
            }
            match table.expression(expression) {
                ExpressionNode::Integer(literal) if literal.landing().is_none() => {}
                ExpressionNode::Float(literal) if literal.landing().is_none() => {}
                // A suffixed operator has no anonymous meaning
                // (numeric_values.md, "Policy operators": "A wholly
                // anonymous tree rejects"), so a tree holding one is read
                // operator by operator and refused there.
                ExpressionNode::Binary(binary)
                    if binary.policy == numerics::arithmetic::ArithmeticDomain::Exact =>
                {
                    pending.extend([binary.left, binary.right]);
                }
                _ => return false,
            }
        }
        true
    }

    /// Evaluate one exact rational and retain every admitted operator folded into it.
    fn anonymous_calculation(
        &self,
        id: MachineId,
        expression: ExpressionHandle,
    ) -> Checked<(closed_numeric::AnonymousNumericValue, Vec<ExpressionHandle>)> {
        let typed = self.typed;
        let mut operators = Vec::new();
        let Some(evaluated) = closed_numeric::evaluate_anonymous_value::<true>(
            typed,
            expression,
            &[],
            &mut |expression| {
                let admitted = closed_numeric::has_anonymous_operator_meaning(typed, expression);
                if admitted
                    && typed
                        .expression_table
                        .authored_selection_occurrences(expression)
                        .next()
                        .is_some()
                {
                    operators.push(expression);
                }
                admitted
            },
        ) else {
            return Err(refuse_at(
                id,
                Unserved::Expression("anonymous operation without an exact meaning"),
            ));
        };
        Ok((evaluated, operators))
    }

    /// The value a wholly anonymous binary tree lands as in `expected`.
    /// numeric_values.md: anonymous integer-literal division "is rational
    /// division, not truncation", and the tree keeps "exact rational
    /// intermediates until landing requires an integral, in-range value".
    /// So `7 / 2` is `7/2`, never an `i32` division by two that yields 3,
    /// and `(2147483647 + 1) - 1` is an `i32` value although its
    /// intermediate is not. The tree is evaluated exactly, by the same
    /// typed-tree evaluator stage 05 lands it with, and only a value that is
    /// an integer of `expected`, with no fractional intermediate, becomes a
    /// literal. Every other tree is refused: one whose operator has no anonymous meaning
    /// (remainder, bitwise, shift, comparison: "Builtin remainder requires
    /// integer operand meaning before folding"), one whose value is
    /// fractional, one with a fractional intermediate that no `as`
    /// acknowledges (`AnonymousLanding`), and one outside `expected`.
    pub(in crate::read) fn anonymous_value(
        &self,
        id: MachineId,
        expression: ExpressionHandle,
        expected: Option<ScalarType>,
        landing: AnonymousLanding,
    ) -> Checked<AnonymousValue> {
        let unserved = |what| Err(refuse_at(id, Unserved::Expression(what)));
        let typed = self.typed;
        let (evaluated, operators) = self.anonymous_calculation(id, expression)?;
        // Only an integer destination makes these errors in the program;
        // without one the reader cannot say what the value lands as.
        let Some(ScalarType::Integer(integer)) = expected else {
            return match evaluated.value.to_integer_exact() {
                None => unserved("fractional anonymous value"),
                Some(_) if evaluated.fractional_origin.is_valid() => {
                    unserved("anonymous value with a fractional intermediate")
                }
                Some(_) => unserved("anonymous value without an expected integer type"),
            };
        };
        let destination = semantic_vocabulary::fixed_integer_type(integer).map_or_else(
            |_| "its integer type".to_owned(),
            |fixed| format!("`{fixed}`"),
        );
        let at =
            |expression| crate::SourceOrigin::of(typed.expression_table.source_span(expression));
        // numeric_values.md, "Fractional-intermediate diagnostics": "Integer
        // landing of a fractional final value rejects with its exact value and
        // destination type."
        let Some(value) = evaluated.value.to_integer_exact() else {
            return Err(crate::reject(
                id,
                at(expression),
                format!(
                    "this anonymous calculation has the exact value {} and lands in {destination}, which holds only integers; typing a computational integer operand asks for integer quotient, typing only the destination does not",
                    evaluated.value
                ),
            ));
        };
        // "An authored anonymous calculation with a fractional intermediate
        // rejects at an implicit computational integer landing", and the
        // diagnostic identifies that origin: `(7 / 2) * 2` is 7, but lands
        // only through an `as`.
        if evaluated.fractional_origin.is_valid() && landing == AnonymousLanding::Implicit {
            return Err(crate::reject(
                id,
                at(evaluated.fractional_origin),
                format!(
                    "this part of an anonymous calculation is fractional, and the calculation lands its exact value {value} in {destination} without `as`: write `as` around the whole calculation to land its exact value, or type an operand if integer arithmetic was intended"
                ),
            ));
        }
        if let Some(landed) = integer.compact_literal(&value) {
            return Ok(AnonymousValue {
                value: landed,
                integer,
                operators,
            });
        }
        if integer.admits_big(&value) {
            return unserved("anonymous value beyond compact 128-bit integer");
        }
        // "computational integer landing requires an integral result,
        // destination range where bounded".
        Err(crate::reject(
            id,
            at(expression),
            format!(
                "this anonymous calculation has the exact value {value}, which does not fit in {destination}"
            ),
        ))
    }

    /// Lands a wholly anonymous calculation as either a compact or wide
    /// fixed-width integer expression.
    pub(in crate::read) fn anonymous_expression_value(
        &self,
        id: MachineId,
        expression: ExpressionHandle,
        expected: Option<ScalarType>,
        landing: AnonymousLanding,
    ) -> Checked<(
        crate::body::ExpressionKind,
        IntegerType,
        Vec<ExpressionHandle>,
    )> {
        let unserved = |what| Err(refuse_at(id, Unserved::Expression(what)));
        let typed = self.typed;
        let (evaluated, operators) = self.anonymous_calculation(id, expression)?;
        let Some(ScalarType::Integer(integer)) = expected else {
            return match evaluated.value.to_integer_exact() {
                None => unserved("fractional anonymous value"),
                Some(_) if evaluated.fractional_origin.is_valid() => {
                    unserved("anonymous value with a fractional intermediate")
                }
                Some(_) => unserved("anonymous value without an expected integer type"),
            };
        };
        let destination = semantic_vocabulary::fixed_integer_type(integer).map_or_else(
            |_| "its integer type".to_owned(),
            |fixed| format!("`{fixed}`"),
        );
        let at =
            |expression| crate::SourceOrigin::of(typed.expression_table.source_span(expression));
        let Some(value) = evaluated.value.to_integer_exact() else {
            return Err(crate::reject(
                id,
                at(expression),
                format!(
                    "this anonymous calculation has the exact value {} and lands in {destination}, which holds only integers; typing a computational integer operand asks for integer quotient, typing only the destination does not",
                    evaluated.value
                ),
            ));
        };
        if evaluated.fractional_origin.is_valid() && landing == AnonymousLanding::Implicit {
            return Err(crate::reject(
                id,
                at(evaluated.fractional_origin),
                format!(
                    "this part of an anonymous calculation is fractional, and the calculation lands its exact value {value} in {destination} without `as`: write `as` around the whole calculation to land its exact value, or type an operand if integer arithmetic was intended"
                ),
            ));
        }
        if let Some(landed) = integer.compact_literal(&value) {
            return Ok((
                crate::body::ExpressionKind::Integer(landed),
                integer,
                operators,
            ));
        }
        if integer.width().is_some() && integer.admits_big(&value) {
            return Ok((
                crate::body::ExpressionKind::WideInteger(Box::new(value)),
                integer,
                operators,
            ));
        }
        if integer.width().is_none() && integer.admits_big(&value) {
            return unserved(
                "integer literal requires an admitted unbounded runtime representation",
            );
        }
        Err(crate::reject(
            id,
            at(expression),
            format!(
                "this anonymous calculation has the exact value {value}, which does not fit in {destination}"
            ),
        ))
    }

    /// A wholly anonymous calculation has one exact rational value. Its float
    /// destination rounds that completed value once, including when a division
    /// introduced a fractional intermediate.
    pub(in crate::read) fn anonymous_float(
        &self,
        id: MachineId,
        expression: ExpressionHandle,
        format: semantic_vocabulary::IeeeFloatFormat,
    ) -> Checked<(semantic_vocabulary::IeeeFloatValue, Vec<ExpressionHandle>)> {
        let (evaluated, operators) = self.anonymous_calculation(id, expression)?;
        let value = round_float(format, bignum::ExactFloat::Finite(evaluated.value));
        Ok((value, operators))
    }

    /// A literal keeps its explicit format, or lands in its receiving format.
    /// Decimal spelling is rounded directly by FloatSemantics; reading a binary32
    /// literal through host binary64 first would round twice. Presented bits
    /// (including NaN payloads and signed zero) are already landed and stay exact.
    pub(in crate::read) fn float_literal(
        &self,
        id: MachineId,
        literal: &numeric_literals::FloatLiteral,
        expected: Option<ScalarType>,
    ) -> Checked<semantic_vocabulary::IeeeFloatValue> {
        use numeric_literals::FloatFormat as Landing;
        use numerics::float_semantics::{FloatFormat, FloatSemantics};
        use semantic_vocabulary::{IeeeFloatFormat, IeeeFloatValue};
        let format = literal
            .landing()
            .or(match expected {
                Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)) => Some(Landing::F32),
                Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)) => Some(Landing::F64),
                _ => None,
            })
            .ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Expression("anonymous float literal without an expected float type"),
                )
            })?;
        if let Some((presented, bits)) = literal.presented_bits() {
            return match presented {
                Landing::F32 => u32::try_from(bits)
                    .map(IeeeFloatValue::Binary32)
                    .map_err(|_| {
                        refuse_at(
                            id,
                            Unserved::Expression("binary32 literal has excess representation bits"),
                        )
                    }),
                Landing::F64 => Ok(IeeeFloatValue::Binary64(bits)),
            };
        }
        let semantic_format = match format {
            Landing::F32 => FloatFormat::BINARY32,
            Landing::F64 => FloatFormat::BINARY64,
        };
        let value =
            FloatSemantics::from_decimal(semantic_format, literal.text()).ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Expression("float literal has no exact numeric meaning"),
                )
            })?;
        Ok(match format {
            Landing::F32 => IeeeFloatValue::Binary32(value.to_f32().to_bits()),
            Landing::F64 => IeeeFloatValue::Binary64(value.to_f64().to_bits()),
        })
    }

    /// An integer literal's value and type: the type stage 04 landed it in,
    /// or else the type its context expects. Both, when present, must agree.
    pub(in crate::read) fn literal_carrier(
        &self,
        id: MachineId,
        literal: &numeric_literals::IntegerLiteral,
        expected: Option<ScalarType>,
    ) -> Checked<IntegerType> {
        let unserved = |what| Err(refuse_at(id, Unserved::Expression(what)));
        let landed = literal
            .landing()
            .map(|landing| landed_type(landing.landed_type, id))
            .transpose()?;
        let scalar_type = match (landed, expected) {
            (Some(landed), Some(expected)) if landed != expected => {
                return Err(refuse_at(id, Unserved::Typing("literal landed type")));
            }
            (Some(scalar_type), _) | (None, Some(scalar_type)) => scalar_type,
            (None, None) => return unserved("anonymous integer literal without an expected type"),
        };
        let ScalarType::Integer(integer) = scalar_type else {
            return Err(refuse_at(
                id,
                Unserved::Typing("integer literal in a non-integer place"),
            ));
        };
        Ok(integer)
    }

    pub(in crate::read) fn require_exact_integer_literal(
        id: MachineId,
        literal: &numeric_literals::IntegerLiteral,
    ) -> Checked<()> {
        if literal
            .landing()
            .is_some_and(|landing| Policy::of_domain(landing.domain).is_some())
        {
            return Err(refuse_at(
                id,
                Unserved::Expression("integer literal in a non-exact domain"),
            ));
        }
        Ok(())
    }

    pub(in crate::read) fn literal(
        &self,
        id: MachineId,
        literal: &numeric_literals::IntegerLiteral,
        expected: Option<ScalarType>,
    ) -> Checked<(IntegerValue, IntegerType)> {
        Self::require_exact_integer_literal(id, literal)?;
        self.integer_literal_value(id, literal, expected)
    }

    pub(in crate::read) fn integer_literal_expression(
        &self,
        id: MachineId,
        literal: &numeric_literals::IntegerLiteral,
        expected: Option<ScalarType>,
    ) -> Checked<(crate::body::ExpressionKind, IntegerType)> {
        let unserved = |what| Err(refuse_at(id, Unserved::Expression(what)));
        let integer = self.literal_carrier(id, literal, expected)?;
        let exact = literal
            .value_bignum()
            .ok_or_else(|| refuse_at(id, Unserved::Expression("invalid integer literal")))?;
        if let Some(value) = integer.compact_literal(&exact) {
            return Ok((crate::body::ExpressionKind::Integer(value), integer));
        }
        if integer.width().is_some() && integer.admits_big(&exact) {
            return Ok((
                crate::body::ExpressionKind::WideInteger(Box::new(exact)),
                integer,
            ));
        }
        if integer.width().is_none() {
            return unserved(
                "integer literal requires an admitted unbounded runtime representation",
            );
        }
        unserved("integer literal outside its type")
    }

    pub(in crate::read) fn integer_literal_value(
        &self,
        id: MachineId,
        literal: &numeric_literals::IntegerLiteral,
        expected: Option<ScalarType>,
    ) -> Checked<(IntegerValue, IntegerType)> {
        let unserved = |what| Err(refuse_at(id, Unserved::Expression(what)));
        let integer = self.literal_carrier(id, literal, expected)?;
        let exact = literal
            .value_bignum()
            .ok_or_else(|| refuse_at(id, Unserved::Expression("invalid integer literal")))?;
        if let Some(value) = integer.compact_literal(&exact) {
            return Ok((value, integer));
        }
        if integer.width().is_none() {
            return unserved(
                "integer literal requires an admitted unbounded runtime representation",
            );
        }
        unserved("integer literal outside its type")
    }
}

/// Format is a semantic type, independent of the host's floating registers.
fn round_float(
    format: semantic_vocabulary::IeeeFloatFormat,
    exact: bignum::ExactFloat,
) -> semantic_vocabulary::IeeeFloatValue {
    use numerics::float_semantics::{FloatFormat, FloatSemantics};
    use semantic_vocabulary::{IeeeFloatFormat, IeeeFloatValue};
    match format {
        IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32(
            FloatSemantics::round_exact(FloatFormat::BINARY32, exact)
                .to_f32()
                .to_bits(),
        ),
        IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(
            FloatSemantics::round_exact(FloatFormat::BINARY64, exact)
                .to_f64()
                .to_bits(),
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn served_scalar_atoms_keep_their_storage_identity() {
        let machine = MachineId::new(1).unwrap();
        for atom in BuiltinTypeAtom::ALL {
            if symbols::PrimitiveType::from_builtin_atom(atom).is_none() {
                continue;
            }
            let scalar = atom_type(atom, machine).unwrap();
            assert_eq!(scalar_atom(scalar, machine).unwrap(), atom);
        }
        // Dynamically installed widths must retain their sign and width too,
        // rather than becoming one of the fixed root-slot integer atoms.
        for bits in [1, 7, 31, 65, 127] {
            for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
                let atom = BuiltinTypeAtom::Integer(FixedInteger::new(sign, bits).unwrap());
                let scalar = atom_type(atom, machine).unwrap();
                assert_eq!(scalar_atom(scalar, machine).unwrap(), atom);
            }
        }
    }
}
