use crate::read::refuse_at;
/*
The reader's rejections: where it meets a program the specification says is
wrong, as opposed to one it does not read yet.

The reader computes each supported expression's type while resolving its
body, so receiving-type comparisons share this diagnostic owner. Differences
it cannot judge (a view whose region it does not follow, for example) stay
refusals
(`crate::refuse`, "not supported yet"). A difference is a rejection
(`crate::reject`) only when the specification defines the error for every
program of that form, and each rule here names its sentence:

- `wiki/spec/language/numeric_values.md`, "Integer equality and order":
  comparison "adds neither implicit arithmetic widening nor conversion at
  assignments, arguments, or returns", and "Literal landing and
  destinations": a suffixed literal retains its carrier through storage,
  arguments and returns. Once source and destination have scalar types,
  different carriers cannot agree by value or by sharing a storage width. Anonymous
  literal landing has already happened in the expression reader.
- `wiki/spec/language/domains.md`, "Literals and expected types": "the same
  rule governs arguments, field initializers, returns and arm results: the
  supplied expression's static type must carry exactly the domains the
  destination declares", and "Domain casts": "A declared type gains or loses
  a domain only through a cast that names that domain. No proof, expected
  type, literal, call boundary or join attaches or drops one." So one
  carrier with two domain sets is always an error, whatever the checker can
  prove about the value.
- `wiki/spec/language/generics.md`, "Static type equality": equal layout
  or bytes do not identify different nominal types. A value of one declared
  data type cannot supply a destination of another declared data type.
  Under "Closed applications and canonical identity", the value of a closed
  const argument also identifies the application. Two different values for
  the same binder distinguish the types.
- `wiki/spec/language/lifetimes.md`, "Returned views": "An explicit result
  lifetime relates its reference leaves to the corresponding input lifetime
  ... A signature does not authorize returning unrelated storage", and the
  language has no "general authored outlives bounds". So a machine that
  returns a view of one of its own lifetimes where its result names another
  of its own lifetimes is always an error. Any other difference of regions
  (an elided lifetime, a lifetime a data declaration binds, a region not
  yet decided) stays a refusal. A loan of the machine's own storage is also
  known: "A view of local storage does not [qualify], even when empty" under
  caller-chosen result lifetimes. It cannot establish an independently declared
  machine lifetime at any receiving position.
- `wiki/spec/terminal-psi/loans.md`, "Reborrow lineage and access": a
  shared ("Read") parent rejects a mutable child and a write-only child, and
  "Attenuation never alters the parent's original access". So a shared
  reference or shared view supplied where the destination declares mutable
  or write-only access to the same referent is always an error: no local,
  field, arm or result can hold more access than the value it receives.
- `wiki/spec/language/generics.md`, "Static type equality": "Unspecialized
  bodies check every admitted alternative; one caller never rescues an
  invalid generic body", and "an open `T` has no such list and relies only
  on its bounds". In a generic check form where no type equation or
  alternative fixes the type parameter, a value of a concrete type (or a
  reference to one) supplied where the destination requires the open
  parameter (or the same reference to it), or the reverse, is always an
  error: no bound makes `bool` equal every `T`.

Every other rejection is made where its rule is checked (`casts`,
`contracts`, a domain name nothing declares in `types`, an `invokes` row
naming nothing in `services`), through the same `crate::reject`.
*/

use semantic_vocabulary::{IeeeFloatFormat, IntegerSign, IntegerWidth, MachineId, ScalarType};
use terminal_check_tables::Refusal;

use crate::body::{Policy, Qualification, ValueType};
use crate::read::Program;
use crate::read::regions::Region;
use crate::{SourceOrigin, Unserved, reject};

/// What a value is supplied to, for the rules above.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum Destination {
    Parameter,
    /// The machine's result, from a returned value or an arm's value.
    Result,
    /// The common scalar type chosen by a match's destination or earlier arm.
    MatchArm,
    RecordPattern,
    CasePattern,
    Field,
    Local,
    /// The place an assignment stores into.
    Assigned,
    /// The element type of the array an array literal constructs.
    ArrayElement,
    AtomicOperand,
    Referent,
}

impl Destination {
    const fn named(self) -> &'static str {
        match self {
            Self::Parameter => "the parameter it is passed for",
            Self::AtomicOperand => "the atomic cell",
            Self::Result => "the machine's result",
            Self::RecordPattern => "the record pattern",
            Self::CasePattern => "the case pattern",
            Self::MatchArm => "the match's common result type",
            Self::Field => "the field it initializes",
            Self::Local => "the local it initializes",
            Self::Assigned => "the place it is assigned to",
            Self::Referent => "the borrow's referent type",
            Self::ArrayElement => "the array element it initializes",
        }
    }
}

impl Program<'_> {
    pub(in crate::read) fn scalar_in_reference_place(
        &self,
        id: MachineId,
        at: SourceOrigin,
        expected: ValueType,
    ) -> Option<Refusal> {
        let ValueType::Record(row, _, _) = expected else {
            return None;
        };
        matches!(
            self.records.get(row)?.shape,
            crate::StorageShape::Reference { .. }
        )
        .then(|| {
            reject(
                id,
                at,
                "this destination requires a reference. The supplied value is a scalar",
            )
        })
    }

    /// The refusal for a value of type `found` supplied at `at` to a
    /// destination of type `expected`, which differ: a rejection when one of
    /// this file's rules makes the difference an error, else the refusal
    /// `unserved` names.
    pub(in crate::read) fn mistyped(
        &self,
        id: MachineId,
        at: SourceOrigin,
        destination: Destination,
        expected: Option<ValueType>,
        found: Option<ValueType>,
        unserved: &'static str,
    ) -> Refusal {
        let refused = || refuse_at(id, Unserved::Typing(unserved));
        let (Some(expected), Some(found)) = (expected, found) else {
            return refused();
        };
        if found.scalar().is_some()
            && let Some(rejection) = self.scalar_in_reference_place(id, at, expected)
        {
            return rejection;
        }
        if destination != Destination::Parameter
            && let Some(rejection) = self.fixed_array_slice_rejection(id, at, expected, found, None)
        {
            return rejection;
        }
        let array_length = |ty| {
            let ValueType::Record(row, _, _) = ty else {
                return None;
            };
            self.records.get(row)?.shape.fixed_array_extent()?.literal()
        };
        if let (Some(wanted), Some(actual)) = (array_length(expected), array_length(found))
            && wanted != actual
        {
            return reject(
                id,
                at,
                format!(
                    "{} expects an array with {wanted} elements but the supplied array has {actual}",
                    destination.named()
                ),
            );
        }
        if let (Some((wanted, wanted_length)), Some((actual, actual_length))) = (
            self.scalar_array_carrier(expected),
            self.scalar_array_carrier(found),
        ) && wanted != actual
        {
            return reject(
                id,
                at,
                format!(
                    "{} requires the array carrier `[{}; {wanted_length}]` but the supplied array has \
                     carrier `[{}; {actual_length}]`: array elements do not undergo an implicit scalar conversion",
                    destination.named(),
                    scalar_named(wanted),
                    scalar_named(actual),
                ),
            );
        }
        if let Some((parameter, concrete, parameter_expected)) =
            self.open_parameter_mismatch(id, expected, found)
        {
            return reject(
                id,
                at,
                if parameter_expected {
                    format!(
                        "this value has type `{concrete}` but {} requires the type parameter \
                         `{parameter}`: a generic body must be valid for every `{parameter}`, and \
                         no type equation fixes `{parameter}` here",
                        destination.named(),
                    )
                } else {
                    format!(
                        "this value has the type parameter `{parameter}` but {} requires \
                         `{concrete}`: a generic body must be valid for every `{parameter}`, and \
                         no type equation fixes `{parameter}` here",
                        destination.named(),
                    )
                },
            );
        }
        if let (ValueType::Scalar(expected, _), ValueType::Scalar(found, _)) = (expected, found)
            && expected != found
        {
            return reject(
                id,
                at,
                format!(
                    "this value has scalar carrier `{}` but {} requires `{}`: there is no \
                     implicit scalar conversion at a receiving type",
                    scalar_named(found),
                    destination.named(),
                    scalar_named(expected),
                ),
            );
        }
        let (wanted, carried) = (expected.qualification(), found.qualification());
        let carrier = |value_type: ValueType| value_type.erased().qualified(Qualification::NONE);
        if wanted != carried
            && let Some(expected_carrier) = carrier(expected)
            && Some(expected_carrier) == carrier(found)
        {
            return reject(
                id,
                at,
                format!(
                    "this value's type carries {} and {} declares {}: a type gains or loses a \
                     domain only through a cast that names the domain (`as +D`, `as -D`), never \
                     by where the value is supplied",
                    self.domains_named(carried),
                    destination.named(),
                    self.domains_named(wanted),
                ),
            );
        }
        if let Some(reason) = self.different_static_arguments(destination, expected, found) {
            return reject(id, at, reason);
        }
        let nominal = |value| {
            let ValueType::Record(record, _, _) = value else {
                return None;
            };
            if !matches!(
                self.records.get(record)?.shape,
                crate::StorageShape::Record(_)
                    | crate::StorageShape::Sum(_)
                    | crate::StorageShape::Opaque
            ) {
                return None;
            }
            let symbol = self.record_sources.get(record)?.declaration;
            let declaration = self.typed.unique_data_definition_by_symbol(symbol)?;
            if declaration.generic_instance.is_some() {
                return None;
            }
            Some((symbol, self.typed.normalized_nominal_type_identity(symbol)?))
        };
        if self.is_borrowed_view(expected)
            && let Some((carried, _)) = nominal(found)
        {
            return reject(
                id,
                at,
                format!(
                    "{} expects a slice, but the supplied data type is `{}`",
                    destination.named(),
                    self.typed.symbols.display_path(carried, "::"),
                ),
            );
        }
        if let (Some((wanted, wanted_identity)), Some((carried, carried_identity))) =
            (nominal(expected), nominal(found))
            && wanted_identity != carried_identity
        {
            return reject(
                id,
                at,
                format!(
                    "{} expects the `{}` data type but got `{}`, and these are incompatible data types because their declarations differ",
                    destination.named(),
                    self.typed.symbols.display_path(wanted, "::"),
                    self.typed.symbols.display_path(carried, "::"),
                ),
            );
        }
        if let Some(wanted) = self.widened_shared_access(expected, found) {
            return reject(
                id,
                at,
                format!(
                    "this value grants only shared access and {} requires {wanted} access to \
                     the same referent: a shared loan cannot supply a mutable or write-only \
                     reference, and nothing widens the access a reference already has",
                    destination.named(),
                ),
            );
        }
        if expected.erased() == found.erased() {
            let declared = self.region_tuple(expected.regions());
            let supplied = self.region_tuple(found.regions());
            if declared.len() == supplied.len() {
                let borrowed_view = self.is_borrowed_view(found);
                if let Some(rejection) =
                    declared
                        .iter()
                        .zip(supplied)
                        .find_map(|(required, actual)| {
                            self.local_lifetime_rejection(
                                id,
                                at,
                                *required,
                                *actual,
                                destination,
                                borrowed_view,
                            )
                        })
                {
                    return rejection;
                }
            }
            // Two lifetime parameters of one machine are unrelated wherever the
            // value goes: a result, a field of a record literal, a local or an
            // argument that names the other lifetime.
            if let Some(source) = self.unrelated_input_region(expected, found) {
                let message = match (source, destination) {
                    (Region::Variable(_), _) => format!(
                        "this view may borrow from an input with a different lifetime than the one \
                         declared for {}. Every possible source must outlive the declared lifetime",
                        destination.named()
                    ),
                    (_, Destination::Result) => String::from(
                        "this view is of the region of another lifetime of the machine than its \
                         result names: a result lifetime relates the returned view to the input \
                         of that lifetime, and nothing relates two lifetimes of one machine",
                    ),
                    (_, other) => format!(
                        "this view is of the region of another lifetime of the machine than {} \
                         names: nothing relates two lifetimes of one machine",
                        other.named()
                    ),
                };
                return reject(id, at, message);
            }
        }
        refused()
    }

    /// Identify a concrete type that cannot satisfy a rigid parameter, including
    /// through references with the same access. An unconstrained parameter must
    /// accept every type. In a remaining alternative, an excluded scalar gives
    /// a mismatch only for the binder whose alternatives excluded it.
    /// The flag records whether the expected type contains the parameter.
    fn open_parameter_mismatch(
        &self,
        id: MachineId,
        expected: ValueType,
        found: ValueType,
    ) -> Option<(String, String, bool)> {
        if !self.rigid && self.alternative.is_none() {
            return None;
        }
        let unconstrained = self.rigid
            && self.alternative.is_none()
            && self.static_truths.is_empty()
            && self.open_equation_inputs.is_none()
            && !self.owner_declares_type_equations();
        let mismatch = |parameter: terminal_check_tables::values::RigidType,
                        concrete: ValueType,
                        parameter_expected| {
            if !unconstrained {
                // The remaining types exclude each earlier closed alternative of this binder.
                let (position, excluded) = self.alternative.as_ref()?.remainder.as_ref()?;
                let ValueType::Scalar(scalar, Qualification::NONE) = concrete else {
                    return None;
                };
                let reference = self.plain_scalar_reference(id, scalar).ok()?;
                if *position != parameter.0 as usize
                    || !excluded.iter().any(|&earlier| {
                        self.closed_type_equation(
                            crate::read::carriers::Scope::Own,
                            reference,
                            earlier,
                        ) == Some(true)
                    })
                {
                    return None;
                }
            }
            Some((
                self.rigid_named(parameter),
                self.value_type_named(concrete)?,
                parameter_expected,
            ))
        };
        enum Leaf {
            Parameter(terminal_check_tables::values::RigidType),
            Concrete(ValueType),
            Reference(
                semantic_vocabulary::StructuralTypeId,
                terminal_psi::StructuralAccess,
            ),
            Other,
        }
        let leaf = |value: ValueType| match value {
            ValueType::Rigid(rigid) => Leaf::Parameter(rigid),
            ValueType::Scalar(..) => Leaf::Concrete(value),
            ValueType::Record(row, _, _) => match self.records.get(row).map(|record| &record.shape)
            {
                Some(crate::StorageShape::TypeParameter(rigid)) => Leaf::Parameter(*rigid),
                Some(crate::StorageShape::Reference { referent, access }) => {
                    Leaf::Reference(*referent, *access)
                }
                Some(crate::StorageShape::PrimitiveScalar {
                    scalar_type,
                    qualification,
                }) => Leaf::Concrete(ValueType::Scalar(*scalar_type, *qualification)),
                Some(crate::StorageShape::Record(_) | crate::StorageShape::Sum(_)) => {
                    Leaf::Concrete(value)
                }
                _ => Leaf::Other,
            },
        };
        let (mut expected, mut found) = (expected, found);
        loop {
            match (leaf(expected), leaf(found)) {
                (Leaf::Reference(wanted, wanted_access), Leaf::Reference(supplied, access))
                    if wanted_access == access =>
                {
                    expected = ValueType::Record(wanted, Qualification::NONE, Default::default());
                    found = ValueType::Record(supplied, Qualification::NONE, Default::default());
                }
                (Leaf::Parameter(rigid), Leaf::Concrete(concrete)) => {
                    return mismatch(rigid, concrete, true);
                }
                (Leaf::Concrete(concrete), Leaf::Parameter(rigid)) => {
                    return mismatch(rigid, concrete, false);
                }
                (Leaf::Parameter(expected_rigid), Leaf::Parameter(found_rigid))
                    if expected_rigid != found_rigid && unconstrained =>
                {
                    return Some((
                        self.rigid_named(expected_rigid),
                        self.rigid_named(found_rigid),
                        true,
                    ));
                }
                _ => return None,
            }
        }
    }

    /// Whether the machine being read declares a type equation (`where
    /// T = ...`), which can identify its parameter with a concrete type.
    fn owner_declares_type_equations(&self) -> bool {
        self.typed
            .machine_by_symbol(self.lifetime_owner)
            .is_none_or(|machine| {
                !self
                    .typed
                    .declared_type_equations
                    .span_or_empty(machine.declared_type_equations)
                    .is_empty()
                    || machine.structural_type_equations_pending
            })
    }

    /// The source name of a rigid type parameter in scope.
    fn rigid_named(&self, rigid: terminal_check_tables::values::RigidType) -> String {
        self.scope
            .iter()
            .find(|(_, value)| *value == ValueType::Rigid(rigid))
            .map_or_else(
                || String::from("T"),
                |(symbol, _)| {
                    let path = self.typed.symbols.display_path(*symbol, "::");
                    path.rsplit("::").next().unwrap_or(&path).to_owned()
                },
            )
    }

    /// The access `expected` declares when it is a mutable or write-only
    /// reference or view and `found` is a shared reference or view of the same
    /// referent. Both types must state their access: a bare slice formal
    /// records its access on `Borrowed`, so this rule does not judge it.
    fn widened_shared_access(&self, expected: ValueType, found: ValueType) -> Option<&'static str> {
        use terminal_psi::StructuralAccess;
        let reference = |value| {
            let ValueType::Record(row, _, _) = value else {
                return None;
            };
            match self.records.get(row)?.shape {
                crate::StorageShape::Reference { referent, access } => {
                    Some((Some(referent), None, access))
                }
                crate::StorageShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(access),
                    },
                ) => Some((None, None, access)),
                crate::StorageShape::ElementView {
                    element,
                    qualification,
                    access: Some(access),
                } => Some((Some(element), Some(qualification), access)),
                _ => None,
            }
        };
        let (wanted_referent, wanted_qualification, wanted) = reference(expected)?;
        let (referent, qualification, access) = reference(found)?;
        if (wanted_referent, wanted_qualification) != (referent, qualification)
            || access != StructuralAccess::SharedBorrow
        {
            return None;
        }
        match wanted {
            StructuralAccess::MutableBorrow => Some("mutable"),
            StructuralAccess::WriteOnlyBorrow => Some("write-only"),
            StructuralAccess::Owned | StructuralAccess::SharedBorrow => None,
        }
    }

    /// Whether `value` is a slice view (`@[T]` or `@mutable [T]`, including a
    /// direct slice formal whose access is recorded on `Borrowed`), returning
    /// `(is_byte_view, typed_element, declared_access)`.
    fn slice_view_shape(
        &self,
        value: ValueType,
    ) -> Option<(
        bool,
        Option<(semantic_vocabulary::StructuralTypeId, Qualification)>,
        Option<terminal_psi::StructuralAccess>,
    )> {
        let ValueType::Record(row, _, _) = value else {
            return None;
        };
        match self.records.get(row)?.shape {
            crate::StorageShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { access },
            ) => Some((true, None, access)),
            crate::StorageShape::ElementView {
                element,
                qualification,
                access,
            } => Some((false, Some((element, qualification)), access)),
            _ => None,
        }
    }

    /// A fixed row of scalars whose element carrier and extent are closed.
    /// Open widths may coincide after instantiation.
    fn scalar_array_carrier(&self, value: ValueType) -> Option<(ScalarType, u64)> {
        let ValueType::Record(row, _, _) = value else {
            return None;
        };
        let crate::StorageShape::FixedArray {
            element, length, ..
        } = self.records.get(row)?.shape
        else {
            return None;
        };
        let crate::StorageShape::PrimitiveScalar { scalar_type, .. } =
            self.records.get(element)?.shape
        else {
            return None;
        };
        match scalar_type {
            ScalarType::Integer(integer)
                if matches!(integer.width(), Some(IntegerWidth::Parameter(_))) =>
            {
                None
            }
            ScalarType::Callable(_) => None,
            _ => Some((scalar_type, length.literal()?)),
        }
    }

    /// Whether `value` is a fixed array `[T; N]` or a reference `@[T; N]` /
    /// `@mutable [T; N]` to one, returning `(array_row, reference_access)`.
    fn fixed_array_or_reference(
        &self,
        value: ValueType,
    ) -> Option<(
        semantic_vocabulary::StructuralTypeId,
        Option<terminal_psi::StructuralAccess>,
    )> {
        let ValueType::Record(row, _, _) = value else {
            return None;
        };
        match self.records.get(row)?.shape {
            crate::StorageShape::FixedArray { .. } => Some((row, None)),
            crate::StorageShape::Reference { referent, access } => matches!(
                self.records.get(referent)?.shape,
                crate::StorageShape::FixedArray { .. }
            )
            .then_some((referent, Some(access))),
            _ => None,
        }
    }

    /// `wiki/spec/language/expressions.md`, "Views of a fixed array": a
    /// reference to a fixed array retains its array type at every receiving
    /// position. Forming an element view requires explicit range syntax when
    /// the array's element matches the destination slice's element.
    pub(in crate::read) fn fixed_array_slice_rejection(
        &self,
        id: MachineId,
        at: SourceOrigin,
        expected: ValueType,
        found: ValueType,
        access: Option<language_core::ReferenceAccess>,
    ) -> Option<Refusal> {
        let (byte_view, expected_element, expected_access) = self.slice_view_shape(expected)?;
        let (array_row, found_access) = self.fixed_array_or_reference(found)?;
        let crate::StorageShape::FixedArray {
            element: actual_element,
            qualification: actual_qualification,
            ..
        } = self.records.get(array_row)?.shape
        else {
            return None;
        };
        let element_matches = match expected_element {
            None => self
                .byte_array_element(Some(ValueType::record(array_row)))
                .is_some(),
            Some((element, qualification)) => {
                actual_element == element && actual_qualification == qualification
            }
        };
        if !element_matches {
            return None;
        }
        let mutable = matches!(
            expected_access,
            Some(terminal_psi::StructuralAccess::MutableBorrow)
        ) || matches!(
            found_access,
            Some(terminal_psi::StructuralAccess::MutableBorrow)
        ) || access == Some(language_core::ReferenceAccess::Mutable);
        let borrow = if mutable {
            "@mutable array[..]"
        } else {
            "@array[..]"
        };
        let view = if byte_view { "byte view" } else { "slice view" };
        Some(reject(
            id,
            at,
            format!(
                "a reference to a fixed array is not a {view}; use `{borrow}` to borrow an explicit view of the array"
            ),
        ))
    }

    /// Compare closed arguments of the same declaration in their supplying scopes.
    /// An unresolved argument or reference region can still require proof.
    fn different_static_arguments(
        &self,
        destination: Destination,
        expected: ValueType,
        found: ValueType,
    ) -> Option<String> {
        use crate::source_state::{data::TypeParameterKind, types::TypeReferenceNode};

        let source = |value| {
            let ValueType::Record(row, ..) = value else {
                return None;
            };
            self.record_sources.get(row)?.application.as_ref()
        };
        let wanted_source = source(expected)?;
        let carried_source = source(found)?;
        // A literal names the semantic data even when its destination selects
        // storage. Compare its written arguments to that exact semantic type.
        // Two storage applications still compare their own selected policies.
        let (wanted_reference, carried_reference) = match (
            self.typed.layout_storage_arguments(wanted_source.reference),
            self.typed
                .layout_storage_arguments(carried_source.reference),
        ) {
            (Some(layout), None) => (layout.semantic_type, carried_source.reference),
            (None, Some(layout)) => (wanted_source.reference, layout.semantic_type),
            _ => (wanted_source.reference, carried_source.reference),
        };
        let applied = |reference| {
            let table = &self.typed.type_reference_table;
            let mut reference = table.unconstrained_type_reference(reference);
            if let TypeReferenceNode::Named { symbol, .. } = table.type_reference(reference) {
                reference = self
                    .typed
                    .unique_data_definition_by_symbol(*symbol)?
                    .generic_instance?;
            }
            let TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                ..
            } = table.type_reference(reference)
            else {
                return None;
            };
            Some((
                reference,
                *base_symbol,
                table.type_reference_handles(*arguments),
            ))
        };
        let (wanted, family, wanted_args) = applied(wanted_reference)?;
        let (carried, other_family, carried_args) = applied(carried_reference)?;
        let wanted_scope = &wanted_source.scope;
        let carried_scope = &carried_source.scope;
        let definition = self.typed.unique_data_definition_by_symbol(family)?;
        let parameters = self.typed.data_type_parameters(definition);
        if family != other_family
            || wanted_args.len() != parameters.len()
            || carried_args.len() != parameters.len()
        {
            return None;
        }
        let implementation = |source: &crate::source_state::SourceTypeApplication| {
            let selected = self
                .typed
                .static_operand_from_type_reference(source.reference)
                .ok()?
                .symbol;
            if !selected.is_valid()
                || self.typed.symbols.get(selected).kind != symbols::SymbolKind::Conformance
            {
                return None;
            }
            source
                .scope
                .region_free_type_identity(self.typed, source.reference)
                .or_else(|| self.typed.normalized_nominal_type_identity(selected))
        };
        let different_implementations =
            |left: &crate::source_state::SourceTypeApplication,
             right: &crate::source_state::SourceTypeApplication| {
                let (Some(left), Some(right)) = (implementation(left), implementation(right))
                else {
                    return None;
                };
                (left != right).then(|| {
                format!(
                    "{} expects `{}` but got `{}`; these types select different implementations",
                    destination.named(),
                    self.typed.display_type_reference(wanted),
                    self.typed.display_type_reference(carried),
                )
            })
            };
        for ((parameter, wanted_arg), carried_arg) in
            parameters.iter().zip(wanted_args).zip(carried_args)
        {
            let (Ok(left), Ok(right)) = (
                wanted_scope.supplied_type_reference(self.typed, *wanted_arg),
                carried_scope.supplied_type_reference(self.typed, *carried_arg),
            ) else {
                continue;
            };
            match parameter.kind {
                TypeParameterKind::Type => {
                    let closed_type = |source: &crate::source_state::SourceTypeApplication| {
                        crate::source_state::domain::index_argument_is_closed(
                            self.typed,
                            source.reference,
                        )
                        .then(|| {
                            source
                                .scope
                                .region_free_type_identity(self.typed, source.reference)
                        })
                        .flatten()
                    };
                    if let (Some(wanted), Some(carried)) = (closed_type(&left), closed_type(&right))
                        && wanted != carried
                    {
                        return Some(format!(
                            "{} requires `{}` with `{} = {}`, but this value carries `{}`",
                            destination.named(),
                            definition.name.as_str(),
                            parameter.name.as_str(),
                            self.typed
                                .display_type_reference_with_constraints(left.reference),
                            self.typed
                                .display_type_reference_with_constraints(right.reference),
                        ));
                    }
                }
                TypeParameterKind::Implementation => {
                    if let Some(reason) = different_implementations(&left, &right) {
                        return Some(reason);
                    }
                }
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } => {
                    if let Some(reason) = different_implementations(&left, &right) {
                        return Some(reason);
                    }
                    if let Some((expected, actual)) =
                        self.different_const_values(type_reference, left.reference, right.reference)
                    {
                        return Some(format!(
                            "type mismatch: {} requires `{}` with `{} = {expected}` but this value supplies {actual}",
                            destination.named(),
                            definition.name.as_str(),
                            parameter.name.as_str(),
                        ));
                    }
                }
                _ => {}
            }
        }
        None
    }

    fn different_const_values(
        &self,
        carrier: crate::source_state::types::TypeReferenceHandle,
        expected: crate::source_state::types::TypeReferenceHandle,
        found: crate::source_state::types::TypeReferenceHandle,
    ) -> Option<(String, String)> {
        use crate::source_state::expression::ExpressionNode;

        let Some(carrier) = self.typed.primitive_type_reference(carrier) else {
            let carrier = self.typed.normalized_type_identity_text(carrier);
            let expected =
                crate::source_state::canonical_const_argument_value(self.typed, expected)?;
            let found = crate::source_state::canonical_const_argument_value(self.typed, found)?;
            return (expected.type_name == carrier
                && found.type_name == carrier
                && expected.encoding != found.encoding)
                .then_some((expected.display, found.display));
        };
        let value = |reference| {
            let operand = self
                .typed
                .static_operand_from_type_reference(reference)
                .ok()?;
            self.typed
                .prepare_callable_scalar_argument(carrier, &operand)
                .ok()
        };
        match (value(expected)?, value(found)?) {
            (ExpressionNode::Integer(left), ExpressionNode::Integer(right)) => {
                let (left, right) = (left.value_bignum()?, right.value_bignum()?);
                (left != right).then(|| (left.to_string(), right.to_string()))
            }
            (ExpressionNode::Boolean(left), ExpressionNode::Boolean(right)) => {
                (left != right).then(|| (left.to_string(), right.to_string()))
            }
            _ => None,
        }
    }

    /// Only an exact local-storage ceiling supplies this error. Unknown fixed
    /// regions and unresolved loan classes retain their ordinary refusal.
    pub(in crate::read) fn local_lifetime_rejection(
        &self,
        id: MachineId,
        at: SourceOrigin,
        required: Region,
        actual: Region,
        destination: Destination,
        is_view: bool,
    ) -> Option<Refusal> {
        use crate::read::regions::OwnedStorageRoot;
        let Region::Parameter(lifetime) = self.resolved(required) else {
            return None;
        };
        let Region::Storage { machine, root } = self.named_ceiling(actual) else {
            return None;
        };
        let symbol = *self.symbols.get(id)?;
        if machine != id
            || !(self.machine_lifetimes(symbol).contains(&lifetime)
                || self
                    .typed
                    .enclosing_source_conformance(self.typed.lifetime_declaration_owner(symbol))
                    .is_some_and(|conformance| {
                        self.machine_lifetimes(conformance.symbol)
                            .contains(&lifetime)
                    }))
        {
            return None;
        }
        let backing = match root {
            OwnedStorageRoot::Binding(binding) if binding.is_valid() => {
                format!("Storage for `{}`", self.typed.symbols.name(binding))
            }
            OwnedStorageRoot::Binding(_) | OwnedStorageRoot::Temporary(_) => {
                "The borrowed storage".to_owned()
            }
        };
        let empty_view = if is_view {
            ", even for an empty view"
        } else {
            ""
        };
        Some(reject(
            id,
            at,
            format!(
                "{} requires one of the machine's declared lifetimes. {backing} does not outlive the call, so local storage cannot establish that promise{empty_view}",
                destination.named(),
            ),
        ))
    }

    /// The source region when a view is bounded by an unrelated input of this
    /// machine. A variable with several ceilings has no single input lifetime.
    fn unrelated_input_region(&self, expected: ValueType, found: ValueType) -> Option<Region> {
        let declared = self.region_tuple(expected.regions());
        let supplied = self.region_tuple(found.regions());
        if declared.len() != supplied.len() {
            return None;
        }
        declared
            .iter()
            .zip(supplied)
            .find_map(|(declared, supplied)| {
                let Region::Parameter(declared) = self.resolved(*declared) else {
                    return None;
                };
                if self.data_declaration(declared.declaration).is_some() {
                    return None;
                }
                let unrelated = |bound| {
                    let Region::Parameter(input) = bound else {
                        return false;
                    };
                    input.declaration == declared.declaration && input.ordinal != declared.ordinal
                };
                self.has_region_ceiling(*supplied, unrelated)
                    .then(|| self.named_ceiling(*supplied))
            })
    }

    /// The rejection when exactly one side of a machine's result is Unit.
    /// A machine that declares no result type completes with Unit, so a
    /// value it supplies as an arm or final value has nowhere to go, and a
    /// call of such a machine supplies no value to a machine that declares
    /// one. Result compatibility is the ordinary call rule
    /// (`wiki/spec/language/state_contracts.md`, "Terminal calls in
    /// transition arms"). The diagnostic names the machine whose header
    /// lacks the result type, because that header is what the author must
    /// change, even when the mismatch is found in its caller.
    pub(in crate::read) fn unit_result_mismatch(
        &self,
        id: MachineId,
        expected: Option<ValueType>,
        supplied: &crate::body::Expression,
    ) -> Option<Refusal> {
        let machine = self.machine_named(id);
        match (expected, supplied.result) {
            (None, Some(found)) => {
                let (found, hint) = match self.value_type_named(found) {
                    Some(name) => (format!("`{name}`"), format!(" (`-> {name}`)")),
                    None => (String::from("other than Unit"), String::new()),
                };
                Some(reject(
                    id,
                    supplied.source,
                    format!(
                        "machine `{machine}` declares no result type, so it completes with \
                         Unit, but this value has type {found}: declare the result in its \
                         header{hint}"
                    ),
                ))
            }
            (Some(expected), None) => {
                let declared = self
                    .value_type_named(expected)
                    .map_or_else(String::new, |name| format!(" `{name}`"));
                let callee = match &supplied.kind {
                    crate::body::ExpressionKind::Call {
                        callee: crate::body::CallTarget::Machine(callee),
                        ..
                    } => Some(self.machine_named(*callee)),
                    _ => None,
                };
                Some(reject(
                    id,
                    supplied.source,
                    match callee {
                        Some(callee) => format!(
                            "machine `{machine}` declares the result type{declared}, but this \
                             value is the result of `{callee}`, which declares no result type \
                             and so completes with Unit: declare the result in `{callee}`'s \
                             header"
                        ),
                        None => format!(
                            "machine `{machine}` declares the result type{declared}, but this \
                             value is Unit"
                        ),
                    },
                ))
            }
            _ => None,
        }
    }

    /// The machine `id` as a diagnostic names it.
    fn machine_named(&self, id: MachineId) -> String {
        self.symbols
            .get(id)
            .copied()
            .filter(|symbol| symbol.is_valid())
            .map_or_else(
                || String::from("<unnamed>"),
                |symbol| self.typed.symbols.display_path(symbol, "::"),
            )
    }

    /// A value type as a diagnostic names it, when its name is known.
    fn value_type_named(&self, value_type: ValueType) -> Option<String> {
        match value_type {
            ValueType::Scalar(scalar, _) => Some(scalar_named(scalar)),
            ValueType::Record(row, _, _) => match self.record_sources.get(row) {
                Some(source) if source.declaration.is_valid() => {
                    Some(self.typed.symbols.display_path(source.declaration, "::"))
                }
                _ => self.records.get(row).map(|record| record.identity.clone()),
            },
            ValueType::Rigid(_) => None,
        }
    }

    /// The domains of `qualification` as a diagnostic names them.
    pub(in crate::read) fn domains_named(&self, qualification: Qualification) -> String {
        let mut names = Vec::new();
        match qualification.policy {
            Some(Policy::Wrapping) => names.push("`Wrapping`".to_owned()),
            Some(Policy::Saturating) => names.push("`Saturating`".to_owned()),
            Some(Policy::Trapping) => names.push("`Trapping`".to_owned()),
            None => {}
        }
        names.extend(
            qualification
                .domains
                .members()
                .map(|domain| self.domain_named(domain)),
        );
        if names.is_empty() {
            "no domain".to_owned()
        } else {
            names.join(" and ")
        }
    }

    /// One declared domain as a diagnostic names it.
    pub(crate) fn domain_named(&self, domain: crate::body::DomainInstance) -> String {
        match self.typed.domain_definition(domain.declaration) {
            Some(definition) => {
                match self
                    .typed
                    .domain_arguments_for_instance(domain.declaration, domain.identity)
                {
                    Some([]) => format!("`{}`", definition.name.as_str()),
                    Some(arguments) => format!(
                        "`{}` at ({})",
                        definition.name.as_str(),
                        arguments
                            .iter()
                            .map(|argument| self
                                .typed
                                .display_type_reference_with_constraints(*argument))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    None => format!(
                        "`{}` with an unavailable application",
                        definition.name.as_str()
                    ),
                }
            }
            None => "a domain with no declaration".to_owned(),
        }
    }
}

/// The rejection for a call that names a point inside a machine's body other
/// than its entry. `wiki/spec/language/machines.md`, "Nested machines and
/// identity": a call "invokes its entry, not a saved activation or a private
/// point inside its body", and the source `state` declaration is retired, so
/// no source name denotes such a point. The rule holds for a runtime call and
/// for a call a clause unfolds alike. Resolution gives a call only a machine
/// or its entry state, so reaching this means the typed trees named another
/// state: it is refused as the rule, never read as the machine's entry.
pub(in crate::read) fn call_inside_a_machine_body(id: MachineId) -> Refusal {
    Refusal {
        reason: terminal_check_tables::RefusalReason::Violation,
        site: terminal_check_tables::RefusalSite::Machine(id, crate::Construct::Machine),
        source_span: None,
        detail: String::from(
            "a call runs a machine from its entry; this call names a point inside a \
             machine's body other than its entry",
        ),
        obligation: None,
    }
}

/// The rejection for a reference to a scalar supplied where a value is
/// read. `wiki/spec/language/expressions.md`, "Explicit dereference": "Omega
/// never inserts a dereference to satisfy an expected value type, including
/// for `[copy]` types", at bindings, assignments, field initializers,
/// returns, call arguments, operator operands and value patterns; and
/// `domains.md`: "Reading a copyable primitive through a reference requires
/// explicit dereference". A projection through a reference (`entry.owner`)
/// is a place and is not this case: only the whole reference read as its
/// scalar is.
pub(in crate::read) fn implicit_dereference(
    id: MachineId,
    at: SourceOrigin,
    referent: ScalarType,
) -> Refusal {
    reject(
        id,
        at,
        format!(
            "this is a reference to `{}`, not a `{}`: Omega never inserts a dereference, so \
             write `$` before it to read the referenced value",
            scalar_named(referent),
            scalar_named(referent),
        ),
    )
}

/// The rejection for `x in D` where `x` has another carrier than `D`'s.
/// `wiki/spec/language/domains.md`, "Carrier-exact membership".
pub(in crate::read) fn membership_carrier(
    id: MachineId,
    at: SourceOrigin,
    found: ScalarType,
    wanted: ScalarType,
) -> Refusal {
    reject(
        id,
        at,
        format!(
            "this value has carrier `{}` but the domain classifies `{}` values: membership is \
             formed against the domain's exact carrier, so convert first, as in `(x as {}) in D`",
            scalar_named(found),
            scalar_named(wanted),
            scalar_named(wanted),
        ),
    )
}

/// The resolved scalar carrier, without domains or physical storage choices.
pub(in crate::read) fn scalar_named(scalar: ScalarType) -> String {
    match scalar {
        ScalarType::Boolean => "bool".to_owned(),
        ScalarType::Integer(integer) if integer.is_address() => "address".to_owned(),
        ScalarType::Integer(integer) => {
            let prefix = match integer.sign() {
                IntegerSign::Signed => 'i',
                IntegerSign::Unsigned => 'u',
            };
            match integer.width() {
                None => prefix.to_string(),
                Some(IntegerWidth::Bits(bits)) => format!("{prefix}{bits}"),
                // Proof input IDs depend on allocation order and are not
                // the source name of this width parameter.
                Some(IntegerWidth::Parameter(_)) => format!("{prefix}<width parameter>"),
            }
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => "f32".to_owned(),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => "f64".to_owned(),
        ScalarType::Callable(contract) => format!("machine contract {}", contract.get()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use semantic_vocabulary::{IntegerType, StructuralTypeId, ValueId, WidthParameter};
    use terminal_check_tables::{RefusalReason, values::RigidType};

    #[test]
    fn scalar_names_distinguish_closed_and_parameter_widths() {
        assert_eq!(
            scalar_named(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 1).unwrap()
            )),
            "u1",
        );
        assert_eq!(
            scalar_named(ScalarType::Integer(IntegerType::parameterized(
                IntegerSign::Signed,
                WidthParameter {
                    owner: MachineId::new(1).unwrap(),
                    value: ValueId::new(1).unwrap(),
                },
            ))),
            "i<width parameter>",
        );
    }

    #[test]
    fn distinct_scalar_carriers_reject_for_every_receiving_destination() {
        let typed = TypedTrees::default();
        let program = Program::new(&typed, false);
        let scalars = [
            ScalarType::Boolean,
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 1).unwrap()),
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap()),
            ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap()),
            ScalarType::Integer(IntegerType::supported_address_representation()),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        ];
        for destination in [
            Destination::Parameter,
            Destination::Result,
            Destination::MatchArm,
            Destination::Field,
            Destination::Local,
            Destination::Assigned,
        ] {
            for expected in scalars {
                for found in scalars {
                    if expected == found {
                        continue;
                    }
                    let refusal = program.mistyped(
                        MachineId::new(1).unwrap(),
                        SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                        destination,
                        Some(ValueType::plain(expected)),
                        Some(ValueType::plain(found)),
                        "test mismatch",
                    );
                    assert_eq!(refusal.reason, RefusalReason::Violation);
                    assert_eq!(refusal.source_span, None);
                    assert!(
                        refusal
                            .detail
                            .contains(&format!("`{}`", scalar_named(expected)))
                    );
                    assert!(
                        refusal
                            .detail
                            .contains(&format!("`{}`", scalar_named(found)))
                    );
                    assert!(refusal.detail.contains(destination.named()));
                }
            }
        }
        // A definite family mismatch still names an open integer carrier
        // without inventing its width or changing its parameter identity.
        let open_integer = ScalarType::Integer(IntegerType::parameterized(
            IntegerSign::Unsigned,
            semantic_vocabulary::WidthParameter {
                owner: MachineId::new(1).unwrap(),
                value: semantic_vocabulary::ValueId::new(1).unwrap(),
            },
        ));
        let refusal = program.mistyped(
            MachineId::new(1).unwrap(),
            SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            Destination::Result,
            Some(ValueType::plain(ScalarType::Boolean)),
            Some(ValueType::plain(open_integer)),
            "test mismatch",
        );
        assert_eq!(refusal.reason, RefusalReason::Violation);
        assert_eq!(refusal.source_span, None);
        assert!(refusal.detail.contains("`u<width parameter>`"));
        assert!(refusal.detail.contains("`bool`"));
    }

    #[test]
    fn a_fixed_array_length_mismatch_names_both_lengths() {
        use crate::body::{RecordType, StorageShape};
        use terminal_psi::ArrayExtent;
        let typed = TypedTrees::default();
        let mut program = Program::new(&typed, false);
        let id = MachineId::new(1).unwrap();
        let element_type = RecordType {
            identity: "u8".into(),
            shape: StorageShape::PrimitiveScalar {
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
                ),
                qualification: Qualification::NONE,
            },
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            cleanup: None,
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        };
        let element = program.push_record_row(element_type, Default::default());
        let mut array = |length| {
            let array_type = RecordType {
                shape: StorageShape::FixedArray {
                    element,
                    qualification: Qualification::NONE,
                    length,
                },
                identity: format!("[u8; {length}]"),
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                cleanup: None,
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            };
            ValueType::record(program.push_record_row(array_type, Default::default()))
        };
        let three = array(ArrayExtent::Literal(3));
        let four = array(ArrayExtent::Literal(4));
        let unknown = array(ArrayExtent::Parameter {
            owner: id,
            value: ValueId::new(1).unwrap(),
        });
        let mismatch = |actual| {
            program.mistyped(
                id,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                Destination::Parameter,
                Some(four),
                Some(actual),
                "argument types",
            )
        };
        let refused = mismatch(three);
        assert_eq!(refused.reason, RefusalReason::Violation);
        assert!(
            refused
                .detail
                .contains("expects an array with 4 elements but the supplied array has 3")
        );
        assert_eq!(mismatch(unknown).reason, RefusalReason::Unsupported);
    }

    #[test]
    fn an_undecided_type_relationship_stays_unsupported() {
        let typed = TypedTrees::default();
        let program = Program::new(&typed, false);
        let boolean = Some(ValueType::plain(ScalarType::Boolean));
        let record = Some(ValueType::record(StructuralTypeId::new(1).unwrap()));
        for (expected, found) in [
            (None, boolean),
            (boolean, None),
            (boolean, Some(ValueType::Rigid(RigidType(1)))),
            (record, boolean),
            (
                record,
                Some(ValueType::record(StructuralTypeId::new(2).unwrap())),
            ),
        ] {
            let refusal = program.mistyped(
                MachineId::new(1).unwrap(),
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                Destination::Result,
                expected,
                found,
                "undecided relationship",
            );
            assert_eq!(refusal.reason, RefusalReason::Unsupported, "{refusal:?}");
            assert_eq!(refusal.detail, "typing undecided relationship");
        }
    }
}
