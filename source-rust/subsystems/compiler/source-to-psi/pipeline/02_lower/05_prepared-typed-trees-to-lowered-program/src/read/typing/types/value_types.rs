//! Resolving typed-tree value shapes, scalar carriers, storage types, and qualifications.
#![deny(clippy::wildcard_enum_match_arm)]

use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, ScalarType};
use terminal_check_tables::Checked;

use super::{DomainSpelling, foreign_at, scalar_atom};
use crate::Unserved;
use crate::body::{Policy, Qualification, ValueType};
use crate::read::Program;
use crate::read::refuse_at;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};

impl Program<'_> {
    /// A caller-owned rigid binder already has its exact bound storage.
    /// Resolving its source identity does not put that lexical binder into
    /// the callee's value scope. Constructors and locally bound heads can be
    /// read normally; foreign rigid heads retain that existing storage.
    pub(super) fn source_head_is_readable(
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
            TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Unit => true,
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
        let no_span = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let mut source_scope = self.source_scope.clone();
        for _ in 0..=self.typed.type_reference_table.type_reference_count() {
            if !handle.is_valid() {
                return Err(foreign_at(id, "formal type reference handle is invalid"));
            }
            let supplied = source_scope
                .supplied_type_reference(self.typed, handle)
                .map_err(|detail| foreign_at(id, detail))?;
            if self.source_head_is_readable(supplied.reference, scope) {
                handle = supplied.reference;
                source_scope = supplied.scope;
            }
            match self.typed.type_reference_table.type_reference(handle) {
                TypeReferenceNode::Named { symbol, .. } => {
                    if !symbol.is_valid() {
                        return Err(foreign_at(
                            id,
                            "formal named type has an invalid symbol handle",
                        ));
                    }
                    if !scope.is_empty()
                        && let Ok(position) = scope.binary_search_by_key(
                            &(symbol.arena_index(), symbol.generation()),
                            |(symbol, _)| (symbol.arena_index(), symbol.generation()),
                        )
                    {
                        let value = scope[position].1;
                        return Ok(value.declared().is_some()
                            && (self.reading_schema || !matches!(value, ValueType::Rigid(_))));
                    }
                    if self.typed.symbols.builtin_type_atom(*symbol).is_some() {
                        return Ok(true);
                    }
                    if self.data_declaration(*symbol).is_some() {
                        return Ok(false);
                    }
                    if self.typed.symbols.get(*symbol).kind == symbols::SymbolKind::TypeParameter {
                        return Err(unserved());
                    }
                    return Err(crate::reject(
                        id,
                        no_span,
                        "formal type name does not refer to a declared value type",
                    ));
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
                    if self.typed.symbols.symbols().nodes().is_valid(*base_symbol)
                        && self.typed.symbols.get(*base_symbol).kind
                            == symbols::SymbolKind::TypeAlias
                    {
                        return Err(unserved());
                    }
                    return Err(crate::reject(
                        id,
                        no_span,
                        "generic formal type does not refer to a declared value type",
                    ));
                }
                TypeReferenceNode::Callable { contract } => {
                    if !self.typed.runtime_callable_contracts.is_valid(*contract) {
                        return Err(foreign_at(
                            id,
                            "callable formal references an invalid runtime contract handle",
                        ));
                    }
                    return Ok(true);
                }
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. } => return Ok(false),
                TypeReferenceNode::ConstExpression(_) => {
                    return Err(crate::reject(
                        id,
                        no_span,
                        "const expression cannot be used as a value type",
                    ));
                }
                TypeReferenceNode::Unit => {
                    return Err(crate::reject(
                        id,
                        no_span,
                        "unit cannot be used as a value type",
                    ));
                }
            }
        }
        Err(foreign_at(
            id,
            "constrained formal type reference forms a cycle",
        ))
    }

    pub(in crate::read) fn scalar_type(
        &self,
        id: MachineId,
        handle: TypeReferenceHandle,
    ) -> Checked<ScalarType> {
        let typed = self.typed;
        if !handle.is_valid() {
            return Err(foreign_at(id, "missing scalar type reference handle"));
        }
        let unserved = |what| Err(refuse_at(id, Unserved::Type(what)));
        let no_span = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        match typed.type_reference_table.type_reference(handle) {
            TypeReferenceNode::Named { symbol, .. } => {
                if !symbol.is_valid() {
                    return Err(foreign_at(id, "scalar type reference without a symbol"));
                }
                match typed.symbols.builtin_type_atom(*symbol) {
                    Some(atom) => self.atom_type(atom, id),
                    None => Err(crate::reject(
                        id,
                        no_span,
                        "expected a scalar type, not a nominal type",
                    )),
                }
            }
            TypeReferenceNode::Reference { .. } => Err(crate::reject(
                id,
                no_span,
                "expected a scalar type, not a reference type",
            )),
            TypeReferenceNode::Constrained { .. } => Err(crate::reject(
                id,
                no_span,
                "expected an unqualified scalar type, not a constrained type",
            )),
            TypeReferenceNode::FixedArray { .. } => Err(crate::reject(
                id,
                no_span,
                "expected a scalar type, not a fixed array type",
            )),
            TypeReferenceNode::Slice { .. } => Err(crate::reject(
                id,
                no_span,
                "expected a scalar type, not a slice type",
            )),
            TypeReferenceNode::Generic {
                base_symbol,
                lifetime_arguments,
                arguments,
                ..
            } => {
                let Some(sign) = typed.symbols.integer_family(*base_symbol) else {
                    return Err(crate::reject(
                        id,
                        no_span,
                        "expected a scalar type, not a generic nominal application",
                    ));
                };
                if !lifetime_arguments.is_empty() {
                    return Err(crate::reject(
                        id,
                        no_span,
                        "an integer width family takes one `const u64` width argument, not \
                         lifetime arguments",
                    ));
                }
                let [argument] = typed
                    .type_reference_table
                    .type_reference_handles(*arguments)
                else {
                    return Err(crate::reject(
                        id,
                        no_span,
                        "an integer width family requires exactly one `const u64` width argument",
                    ));
                };
                let sign = match sign {
                    numerics::integer_carrier::IntegerSign::Signed => IntegerSign::Signed,
                    numerics::integer_carrier::IntegerSign::Unsigned => IntegerSign::Unsigned,
                };
                match typed.type_reference_table.type_reference(*argument) {
                    TypeReferenceNode::Named { symbol, .. } => {
                        if !symbol.is_valid() {
                            return Err(foreign_at(id, "integer width argument without a symbol"));
                        }
                        let key = (symbol.arena_index(), symbol.generation());
                        let Ok(position) = self.const_scope.binary_search_by_key(&key, |binding| {
                            (binding.symbol.arena_index(), binding.symbol.generation())
                        }) else {
                            if matches!(
                                typed.symbols.get(*symbol).kind,
                                symbols::SymbolKind::TypeParameter | symbols::SymbolKind::Const
                            ) {
                                return unserved("integer width without an owned const u64 binder");
                            }
                            return Err(crate::reject(
                                id,
                                no_span,
                                "an integer width family requires a `const u64` width parameter",
                            ));
                        };
                        if self.const_scope[position].scalar_type
                            != ScalarType::Integer(IntegerType::width_binder())
                        {
                            return Err(crate::reject(
                                id,
                                no_span,
                                "an integer width family requires a `const u64` width parameter",
                            ));
                        }
                        Ok(ScalarType::Integer(IntegerType::parameterized(
                            sign,
                            semantic_vocabulary::WidthParameter {
                                owner: self.const_scope[position].owner,
                                value: self.const_scope[position].value,
                            },
                        )))
                    }
                    TypeReferenceNode::ConstExpression(_) => {
                        let identity = typed.normalized_type_identity_text(*argument);
                        if let Some(open) = self
                            .open_widths
                            .iter()
                            .find(|open| open.identity == identity)
                        {
                            return Ok(ScalarType::Integer(IntegerType::parameterized(
                                sign,
                                semantic_vocabulary::WidthParameter {
                                    owner: open.owner,
                                    value: open.value,
                                },
                            )));
                        }
                        unserved("integer width without an owned const binder")
                    }
                    TypeReferenceNode::Reference { .. }
                    | TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::Generic { .. }
                    | TypeReferenceNode::Slice { .. }
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::Unit => Err(crate::reject(
                        id,
                        no_span,
                        "an integer width family requires a `const u64` width argument",
                    )),
                }
            }
            TypeReferenceNode::ConstExpression(_) => Err(crate::reject(
                id,
                no_span,
                "a const expression is not a scalar type",
            )),
            TypeReferenceNode::Callable { contract } => {
                if !typed.runtime_callable_contracts.is_valid(*contract) {
                    return Err(foreign_at(
                        id,
                        "scalar callable type references an invalid runtime contract handle",
                    ));
                }
                self.callables
                    .source_contract(*contract)
                    .map_err(|reason| foreign_at(id, reason))?
                    .map(ScalarType::Callable)
                    .ok_or_else(|| refuse_at(id, Unserved::Type("unprepared runtime callable")))
            }
            TypeReferenceNode::Unit => Err(crate::reject(
                id,
                no_span,
                "unit cannot be used as a value type",
            )),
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
            .ok_or_else(|| foreign_at(id, "scalar lender has no registered builtin"))?;
        self.typed
            .type_reference_table
            .find_arithmetic_result_type_reference(
                symbol,
                numerics::arithmetic::ArithmeticDomain::Exact,
            )
            .ok_or_else(|| foreign_at(id, "scalar lender has no registered type occurrence"))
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
        let table = &self.typed.type_reference_table;
        if !table.contains_type_reference(handle) {
            return Err(foreign_at(id, "invalid constrained storage carrier"));
        }
        let TypeReferenceNode::Constrained { base_type, .. } = table.type_reference(handle) else {
            return Ok(handle);
        };
        let mut inline_visited = [TypeReferenceHandle::invalid(); 16];
        inline_visited[0] = handle;
        let mut inline_len = 1usize;
        let mut overflow = Vec::new();
        handle = *base_type;
        loop {
            if !table.contains_type_reference(handle)
                || inline_visited[..inline_len].contains(&handle)
                || overflow.contains(&handle)
            {
                return Err(foreign_at(id, "invalid constrained storage carrier"));
            }
            if inline_len < inline_visited.len() {
                inline_visited[inline_len] = handle;
                inline_len += 1;
            } else {
                overflow.push(handle);
            }
            if let TypeReferenceNode::Constrained { base_type, .. } = table.type_reference(handle) {
                handle = *base_type;
            } else {
                return Ok(handle);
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
                    authored_layout: None,
                    has_erased_lifetimes: false,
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
                .map_err(|detail| foreign_at(id, detail))?;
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
        if !self.scope.is_empty()
            && handle.is_valid()
            && let TypeReferenceNode::Named { symbol, .. } =
                self.typed.type_reference_table.type_reference(handle)
            && symbol.is_valid()
            && let Some((_, bound)) = self.scope.iter().find(|(binder, _)| binder == symbol)
        {
            return match *bound {
                ValueType::Rigid(rigid) if !self.reading_schema => {
                    self.parameter_storage(id, rigid, handle)
                }
                value @ (ValueType::Scalar(..) | ValueType::Record(..) | ValueType::Rigid(_)) => {
                    Ok(value)
                }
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
        if handle.is_valid() {
            match self.typed.type_reference_table.type_reference(handle) {
                TypeReferenceNode::FixedArray {
                    element_type,
                    length,
                } => {
                    return self.array_type(id, handle, *element_type, length);
                }
                TypeReferenceNode::Named { symbol, .. } => {
                    if symbol.is_valid()
                        && self.typed.symbols.builtin_type_atom(*symbol).is_none()
                        && self.data_declaration(*symbol).is_some()
                    {
                        return self.record_at(id, handle);
                    }
                }
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => {
                    return self.qualified_type(id, *base_type, *constraints);
                }
                TypeReferenceNode::Generic {
                    base_symbol,
                    lifetime_arguments,
                    arguments,
                    ..
                } => {
                    if !arguments.is_empty()
                        && lifetime_arguments.is_empty()
                        && (self.typed.data_application_definition(handle).is_some()
                            || self.typed.closed_data_definition(handle).is_some()
                            || self.typed.layout_storage_arguments(handle).is_some())
                    {
                        return self.record_at(id, handle);
                    }
                    // An explicit lifetime belongs to this occurrence, even if other
                    // arguments select a shared record layout. Check those lifetimes
                    // against the template before using the applied record's storage.
                    if base_symbol.is_valid()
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
                                        lifetime_parameter_name(typed, *region)
                                            .map(|name| name.as_str()),
                                    )
                                } else {
                                    RetainedLifetime::Open
                                }
                            })
                            .collect();
                        let retained_owner = table.operand_lifetime_owner(handle);
                        let owner = if retained_owner.is_valid() {
                            retained_owner
                        } else {
                            self.lifetime_owner
                        };
                        crate::read::places::lifetime_application(
                            id,
                            data.lifetime_parameters.len(),
                            lifetime_arguments,
                            &retained,
                            |tag| {
                                owner.is_valid()
                                    && lifetime_parameter_identity(typed, owner, tag).is_some()
                            },
                        )?;
                        // The occurrence is kept as the record's source application,
                        // as a bare `Inner` is: the product's correspondence needs one
                        // for every nominal record, however its type was written.
                        return self.record_at(id, handle);
                    }
                }
                TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Unit => {}
            }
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
    pub(super) fn qualified_type(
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
            for domain in view.qualification().domains.members() {
                let at = self.written_domain(constraints, domain);
                self.declared_domain(id, domain, view, at)?;
            }
            return Ok(view);
        }
        Ok(result)
    }

    /// Read the qualification once for both type formation and casts. Type
    /// formation admits new domains; a clause cast can only retain domains
    /// already checked on its operand.
    pub(super) fn type_qualification(
        &self,
        id: MachineId,
        carrier: ValueType,
        constraints: arena::HandleSpan<crate::source_state::types::TypeConstraintNode>,
        spelling: DomainSpelling,
    ) -> Checked<Qualification> {
        use crate::source_state::types::{DomainConstraintSubject, TypeConstraintNode};
        use numerics::arithmetic::ArithmeticDomain;
        let no_span = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let mut qualification = carrier.qualification();
        let mut written = qualification.domains;
        let typed = self.typed;
        for constraint in typed.type_reference_table.constraints(constraints) {
            match constraint {
                TypeConstraintNode::ArithmeticDomain(ArithmeticDomain::Exact) => {}
                TypeConstraintNode::ArithmeticDomain(policy) => {
                    if qualification.policy.is_some() {
                        return Err(crate::reject(
                            id,
                            no_span,
                            "this type names more than one arithmetic policy: a fixed-width \
                             integer carries at most one arithmetic policy",
                        ));
                    }
                    let ValueType::Scalar(ScalarType::Integer(integer), _) = carrier else {
                        return Err(crate::reject(
                            id,
                            no_span,
                            "this type attaches an arithmetic policy to a non-integer carrier: \
                             arithmetic policies apply only to fixed-width integers",
                        ));
                    };
                    if integer.is_unbounded() {
                        return Err(crate::reject(
                            id,
                            no_span,
                            "this type attaches an arithmetic policy to an unbounded integer: \
                             `i` and `u` are always exact and cannot carry a policy",
                        ));
                    }
                    qualification.policy = Policy::of_domain(*policy);
                }
                TypeConstraintNode::Domain(domain) => match domain.subject {
                    DomainConstraintSubject::Declared => {
                        self.named_domain(id, domain)?;
                        let instance = self.supplied_domain_instance(
                            id,
                            crate::body::DomainInstance {
                                declaration: domain.symbol,
                                identity: domain.semantic_id,
                            },
                        )?;
                        if written.contains(instance) {
                            let origin = domain
                                .source_selection
                                .map_or(no_span, |s| crate::SourceOrigin::of(s.source_span));
                            return Err(crate::reject(
                                id,
                                origin,
                                format!(
                                    "this type names {} more than once",
                                    self.domain_named(instance),
                                ),
                            ));
                        }
                        written = written.with(instance).ok_or_else(|| {
                            refuse_at(
                                id,
                                Unserved::Type("constrained by more than four declared domains"),
                            )
                        })?;
                        let _ = written;
                        qualification.domains = match spelling {
                            DomainSpelling::CompleteType => {
                                self.with_refinement(id, qualification.domains, instance)?
                            }
                        };
                    }
                    DomainConstraintSubject::Value(_)
                    | DomainConstraintSubject::OmegaLayout { .. } => {
                        return Err(refuse_at(
                            id,
                            Unserved::Type("constrained by a compiler-owned domain"),
                        ));
                    }
                },
                TypeConstraintNode::Named(_) => {
                    return Err(crate::reject(
                        id,
                        no_span,
                        "this type constraint names no visible domain declaration",
                    ));
                }
            }
        }
        Ok(qualification)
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
}
