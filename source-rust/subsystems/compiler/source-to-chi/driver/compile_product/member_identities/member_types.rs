// Canonical type-identity encoder for closed member types in `member_identities/`,
// pairing Stage 03's expanded carrier with syntactic occurrence details (access,
// region elision, and domain membership) that the erased carrier alone cannot distinguish.

use crate::source_inputs::SourceMap;
use application_identity::type_identity::{
    compiler_type_identity,
    encoding::{atom, bare, compound},
    schema_region,
    vocabulary::{
        ArrayLengthForm, CallableForm, ConstraintForm, IndexForm, Label, RegionForm, TypeForm,
    },
};
use language_core::sealed_intrinsics::{SealedIntrinsic, SealedIntrinsicCatalog};
use language_core::{DataSupplyMode, ReferenceAccess};
use source_admission::SourceOrigin;
use source_provenance::DependencyScope;
use std::cell::{Cell, RefCell};
use symbol_resolved_trees::side_table::SymbolId;
use symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram;
use syntax_trees::item::{
    ConformanceItem, ConformanceMember, DataMember, DomainDefinition, Item, TypeParameterKind,
};
use syntax_trees::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
use typed_trees::side_table::{TypeId, TypeKind};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Qualification {
    Ordinary, // Callable-coordinate encoding: bare elided regions and source-scope domain names.
    PackageQualified, // Package-description encoding: explicit elided-region markers, compiler-type wrappers, and package-qualified names.
}

pub(super) fn member_type(
    program: &TypedSyntaxProgram,
    files: &SourceMap,
    reference: TypeReferenceHandle,
    qualification: Qualification,
    exact_toolchain: bool,
) -> Result<String, String> {
    Encoder {
        program,
        files,
        qualification,
        exact_toolchain,
        lifetimes: RefCell::new(Vec::new()),
        in_callable: Cell::new(false),
    }
    .reference(reference, 0)
}

pub(super) fn authenticated_layout_subject(
    program: &TypedSyntaxProgram,
    files: &SourceMap,
    carrier: TypeId,
) -> Option<TypeId> {
    Encoder {
        program,
        files,
        qualification: Qualification::PackageQualified,
        exact_toolchain: true,
        lifetimes: RefCell::new(Vec::new()),
        in_callable: Cell::new(false),
    }
    .layout_subject(carrier)
    .ok()
}

struct Encoder<'program> {
    program: &'program TypedSyntaxProgram,
    files: &'program SourceMap,
    qualification: Qualification,
    exact_toolchain: bool,
    lifetimes: RefCell<Vec<Box<str>>>, // First-seen region table assigning stable ordinals; elided callable regions push synthetic `#elided:{pos}` names so they never alias user regions.
    in_callable: Cell<bool>, // True inside callable signatures, where elided reference lifetimes become fresh numbered schema regions rather than bare/elided markers.
}

impl Encoder<'_> {
    fn region_ordinal(&self, name: &str) -> usize {
        let mut lifetimes = self.lifetimes.borrow_mut();
        if let Some(position) = lifetimes
            .iter()
            .position(|existing| existing.as_ref() == name)
        {
            position
        } else {
            let position = lifetimes.len();
            lifetimes.push(Box::from(name));
            position
        }
    }

    fn fresh_region_ordinal(&self) -> usize {
        let mut lifetimes = self.lifetimes.borrow_mut();
        let position = lifetimes.len();
        lifetimes.push(format!("#elided:{position}").into_boxed_str());
        position
    }

    fn callable_signature(
        &self,
        signature_handle: syntax_trees::item::StateSignatureHandle,
        depth: usize,
    ) -> Result<String, String> {
        // :DepthCap — cap recursive expansion at 32 so cyclic type aliases or
        // self-referential generic applications fail closed instead of overflowing the stack.
        if depth > 32 {
            return Err("member type exceeds the supported substitution depth".into());
        }
        let previous = self.in_callable.replace(true);
        let result = (|| {
            let syntax = &self.program.ast;
            let signature = syntax.items.state_signature(signature_handle);
            let mut children = Vec::new();
            children.push(atom(Label::Kind, "machine"));
            if !signature.lifetime_parameters.is_empty() {
                children.push(compound(
                    CallableForm::Atom,
                    [
                        atom(Label::Kind, "lifetimes"),
                        atom(
                            Label::Encoding,
                            &signature.lifetime_parameters.len().to_string(),
                        ),
                    ],
                ));
            }
            let type_parameters = syntax.items.type_parameters(signature.type_parameters);
            if !type_parameters.is_empty() {
                children.push(compound(
                    CallableForm::Atom,
                    [
                        atom(Label::Kind, "type-parameters"),
                        atom(Label::Encoding, &type_parameters.len().to_string()),
                    ],
                ));
            }
            for &param_handle in syntax.items.state_parameters(signature.parameters) {
                let parameter = syntax.items.state_parameter(param_handle);
                let encoded = self.reference(parameter.type_reference, depth + 1)?;
                let kind = match (parameter.is_const, parameter.is_mutable) {
                    (true, _) => "const-param",
                    (false, true) => "mut-param",
                    (false, false) => "param",
                };
                children.push(compound(
                    CallableForm::Type,
                    [atom(Label::Kind, kind), encoded],
                ));
            }
            if signature.return_type.is_valid() {
                let encoded = self.reference(signature.return_type, depth + 1)?;
                children.push(compound(
                    CallableForm::Type,
                    [atom(Label::Kind, "return"), encoded],
                ));
            }
            Ok(compound(
                TypeForm::Callable,
                [compound(CallableForm::Record, children)],
            ))
        })();
        self.in_callable.set(previous);
        result
    }
    fn declaration(&self, symbol: SymbolId) -> Result<&Item, String> {
        let program = self.program;
        let mut matches = program.ast.roots.items.iter().copied().filter(|&handle| {
            program.resolved.item_symbol(&program.dense_index, handle) == Some(symbol)
        });
        let handle = matches.next().ok_or("member type lost its declaration")?;
        if matches.next().is_some() {
            return Err("member type has multiple declarations".into());
        }
        Ok(program.ast.items.item(handle))
    }

    fn reference(&self, reference: TypeReferenceHandle, depth: usize) -> Result<String, String> {
        let program = self.program;
        let types = &program.ast.type_references;
        let carrier = program
            .type_reference_type(reference)
            .ok_or("member description lost its typed occurrence")?;
        // :DepthCap
        if depth > 32 {
            return Err("member type exceeds the supported substitution depth".into());
        }
        match types.type_reference(reference) {
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } => {
                let form = match access {
                    ReferenceAccess::Shared => TypeForm::Reference,
                    ReferenceAccess::Mutable => TypeForm::MutableReference,
                    ReferenceAccess::WriteOnly => TypeForm::WriteOnlyReference,
                };
                let referent = self.reference(*referee, depth + 1)?;
                if let Some(name) = lifetime {
                    let ordinal = self.region_ordinal(name.as_str(&program.ast));
                    Ok(compound(form, [referent, schema_region(ordinal)]))
                } else if self.in_callable.get() {
                    let ordinal = self.fresh_region_ordinal();
                    Ok(compound(form, [referent, schema_region(ordinal)]))
                } else {
                    Ok(match self.qualification {
                        Qualification::Ordinary => compound(form, [referent]),
                        Qualification::PackageQualified => {
                            compound(form, [referent, bare(RegionForm::Elided)])
                        }
                    })
                }
            }
            TypeReferenceNode::Constrained { .. } => {
                let mut base = reference;
                let mut domains = Vec::new();
                while let TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } = types.type_reference(base)
                {
                    if constraints.is_empty() {
                        return Err("member type has an empty domain list".into());
                    }
                    for (ordinal, constraint) in types.constraints(*constraints).iter().enumerate()
                    {
                        let symbol = if let Some(symbol) =
                            program
                                .resolved
                                .constraint_domain(&program.dense_index, base, ordinal)
                        {
                            symbol
                        } else {
                            // Overloaded domain names (e.g. `domain [u8]::Ascii` and
                            // `domain [u8; 32]::Ascii`) disambiguate by carrier type.
                            let raw_name = constraint.name.as_str(&program.ast);
                            let lookup_name = raw_name
                                .strip_prefix('|')
                                .and_then(|rest| rest.split_once("|::").map(|(_, tail)| tail))
                                .unwrap_or(raw_name);
                            let subject_carrier = program.typed.type_pool.peel_references(
                                program.type_reference_type(*base_type).unwrap_or(carrier),
                            );
                            let mut exact_matches = Vec::new();
                            let mut compat_matches = Vec::new();
                            for &handle in &program.ast.roots.items {
                                let Item::Domain(domain) = program.ast.items.item(handle) else {
                                    continue;
                                };
                                let Some(symbol) =
                                    program.resolved.item_symbol(&program.dense_index, handle)
                                else {
                                    continue;
                                };
                                if domain.name.as_str(&program.ast) != lookup_name
                                    && !program.resolved.domain_named(symbol.raw(), lookup_name)
                                {
                                    continue;
                                }
                                let Some(target) = program.type_reference_type(domain.target_type)
                                else {
                                    continue;
                                };
                                if target == subject_carrier {
                                    exact_matches.push(symbol);
                                } else if self.domain_carrier_matches(target, subject_carrier) {
                                    compat_matches.push(symbol);
                                }
                            }
                            if let [symbol] = exact_matches.as_slice() {
                                *symbol
                            } else if exact_matches.is_empty()
                                && let [symbol] = compat_matches.as_slice()
                            {
                                *symbol
                            } else {
                                return Err("member type lost a resolved domain".into());
                            }
                        };
                        // The bundled policy domains infer their single type argument
                        // from the constrained integer. Retain that carrier before
                        // looking up an AST item (builtin intrinsics may have none).
                        use symbol_resolved_trees::side_table::IntrinsicDeclaration;
                        if let Some(intrinsic_name) = match program.resolved.intrinsic(symbol.raw())
                        {
                            Some(IntrinsicDeclaration::Wrapping) => Some("Wrapping"),
                            Some(IntrinsicDeclaration::Trapping) => Some("Trapping"),
                            Some(IntrinsicDeclaration::Saturating) => Some("Saturating"),
                            _ => None,
                        } && self.qualification == Qualification::PackageQualified
                        {
                            if !constraint.arguments.is_empty()
                                || !program.typed.type_pool.is_integer(carrier)
                                || program.type_reference_type(*base_type) != Some(carrier)
                            {
                                return Err(
                                    "member arithmetic policy lost its integer subject".into()
                                );
                            }
                            domains.push(compound(
                                ConstraintForm::ArithmeticDomain,
                                [atom(Label::Name, intrinsic_name)],
                            ));
                            continue;
                        }
                        if let Some(compiler_domain_name) =
                            match program.resolved.intrinsic(symbol.raw()) {
                                Some(IntrinsicDeclaration::Strict) => Some("Strict"),
                                Some(IntrinsicDeclaration::Binary32) => Some("Binary32"),
                                Some(IntrinsicDeclaration::Binary64) => Some("Binary64"),
                                _ => None,
                            }
                        {
                            if !constraint.arguments.is_empty() {
                                return Err("member type requires a closed declared domain".into());
                            }
                            domains.push(compound(
                                ConstraintForm::CompilerDomain,
                                [
                                    atom(Label::Family, "value"),
                                    atom(Label::Domain, compiler_domain_name),
                                ],
                            ));
                            continue;
                        }
                        let Item::Domain(domain) = self.declaration(symbol)? else {
                            return Err("member constraint does not select a domain".into());
                        };
                        let domain_parameters =
                            program.ast.items.type_parameters(domain.type_parameters);
                        let constraint_arguments =
                            types.type_reference_handles(constraint.arguments);
                        let index_arguments = types.type_reference_handles(domain.index_arguments);
                        let target_is_generic = matches!(
                            types.type_reference(domain.target_type),
                            TypeReferenceNode::Generic { .. }
                        );
                        let expected_constraint_arguments = if !index_arguments.is_empty() {
                            index_arguments.len()
                        } else if target_is_generic {
                            0
                        } else {
                            domain_parameters.len()
                        };
                        if constraint_arguments.len() != expected_constraint_arguments
                            || !domain_parameters.iter().all(|param| {
                                matches!(
                                    param.kind,
                                    TypeParameterKind::Type
                                        | TypeParameterKind::Const { .. }
                                        | TypeParameterKind::Value { .. }
                                )
                            })
                            || (domain.alias.is_some() && !constraint_arguments.is_empty())
                        {
                            return Err("member type requires a closed declared domain".into());
                        }
                        let target = program
                            .type_reference_type(domain.target_type)
                            .ok_or("member domain lost its checked target")?;
                        // A qualified target may itself impose predicates. Never
                        // compare just its erased carrier in that case.
                        self.check_arguments(domain.target_type, depth + 1)?;
                        if !self.domain_carrier_matches(target, carrier) {
                            return Err("member domain requires its exact declared carrier".into());
                        }
                        if let Some(alias) = &domain.alias {
                            if alias.constituents.is_empty() {
                                return Err("member type requires a closed declared domain".into());
                            }
                            for constituent in &alias.constituents {
                                let segments =
                                    program.ast.items.identifier_path_members(*constituent);
                                let Some(last) = segments.last() else {
                                    return Err(
                                        "member type requires a closed declared domain".into()
                                    );
                                };
                                let lookup_name = last.as_str(&program.ast);
                                let mut matches =
                                    program.ast.root_item_handles().iter().copied().filter_map(
                                        |item_handle| {
                                            let Item::Domain(candidate) =
                                                program.ast.root_item(item_handle)
                                            else {
                                                return None;
                                            };
                                            let candidate_sym = program
                                                .resolved
                                                .item_symbol(&program.dense_index, item_handle)?;
                                            let candidate_target = program
                                                .type_reference_type(candidate.target_type)?;
                                            if candidate_target != target {
                                                return None;
                                            }
                                            if candidate.name.as_str(&program.ast) == lookup_name
                                                || program
                                                    .resolved
                                                    .domain_named(candidate_sym.raw(), lookup_name)
                                            {
                                                Some(candidate)
                                            } else {
                                                None
                                            }
                                        },
                                    );
                                let (Some(constituent_domain), None) =
                                    (matches.next(), matches.next())
                                else {
                                    return Err(
                                        "member type requires a closed declared domain".into()
                                    );
                                };
                                if constituent_domain.alias.is_some() {
                                    return Err(
                                        "member type requires a closed declared domain".into()
                                    );
                                }
                                let constituent_name = self.domain_name(constituent_domain)?;
                                domains.push(declared_domain(&constituent_name));
                            }
                            continue;
                        }
                        let domain_name = self.domain_name(domain)?;
                        if constraint_arguments.is_empty() {
                            domains.push(declared_domain(&domain_name));
                        } else {
                            let mut parts = Vec::with_capacity(1 + constraint_arguments.len());
                            parts.push(atom(Label::Name, &domain_name));
                            for (arg_index, &arg) in constraint_arguments.iter().enumerate() {
                                let param = if !index_arguments.is_empty() {
                                    let index_handle = index_arguments[arg_index];
                                    match types.type_reference(index_handle) {
                                        TypeReferenceNode::Named(index_name) => {
                                            let target_name = index_name.as_str(&program.ast);
                                            domain_parameters.iter().find(|candidate| {
                                                candidate.name.as_str(&program.ast) == target_name
                                            })
                                        }
                                        _ => None,
                                    }
                                    .ok_or_else(|| {
                                        "member type requires a closed declared domain".to_owned()
                                    })?
                                } else {
                                    &domain_parameters[arg_index]
                                };
                                let encoded = match param.kind {
                                    TypeParameterKind::Type => self.reference(arg, depth + 1)?,
                                    TypeParameterKind::Const { .. }
                                    | TypeParameterKind::Value { .. } => {
                                        if let Some(arg_type) = program.type_reference_type(arg)
                                            && let Ok(closed) =
                                                self.closed(arg_type, true, depth + 1)
                                        {
                                            closed
                                        } else if let TypeReferenceNode::ConstExpression(expr) =
                                            types.type_reference(arg)
                                            && let syntax_trees::expression::ExpressionNode::Integer(
                                                literal,
                                            ) = program.ast.expressions.expression(*expr)
                                            && let Some(number) = literal.value_bignum()
                                        {
                                            atom(IndexForm::Integer, &number.to_string())
                                        } else if let TypeReferenceNode::Named(param_name) =
                                            types.type_reference(arg)
                                        {
                                            atom(
                                                IndexForm::ConstName,
                                                param_name.as_str(&program.ast),
                                            )
                                        } else {
                                            return Err(
                                                "member domain lost a closed const argument".into(),
                                            );
                                        }
                                    }
                                    _ => {
                                        return Err(
                                            "member type requires a closed declared domain".into(),
                                        );
                                    }
                                };
                                parts.push(encoded);
                            }
                            domains.push(compound(ConstraintForm::DeclaredDomain, parts));
                        }
                    }
                    base = *base_type;
                }
                // Domain sets are order-independent in canonical type identity, so sorting
                // and deduplicating normalizes nested `Constrained` wrappers into one encoding.
                domains.sort_unstable();
                domains.dedup();
                let carrier = self.reference(base, depth + 1)?;
                Ok(compound(
                    TypeForm::Constrained,
                    std::iter::once(carrier).chain(domains),
                ))
            }
            TypeReferenceNode::Unit => self.closed(carrier, false, depth),
            TypeReferenceNode::Named(name) => {
                let text = name.as_str(&program.ast);
                if matches!(
                    text,
                    "AtomicBool"
                        | "AtomicU8"
                        | "AtomicU16"
                        | "AtomicU32"
                        | "AtomicU64"
                        | "AtomicU128"
                        | "AtomicI8"
                        | "AtomicI16"
                        | "AtomicI32"
                        | "AtomicI64"
                        | "AtomicI128"
                        | "AtomicAddress"
                        | "AtomicUsize"
                        | "AtomicIsize"
                ) && program
                    .resolved
                    .type_symbol(&program.dense_index, reference)
                    .is_some_and(|symbol| self.declaration(symbol).is_err())
                {
                    return Ok(match self.qualification {
                        Qualification::Ordinary => {
                            compound(TypeForm::Named, [atom(Label::Name, text)])
                        }
                        Qualification::PackageQualified => compiler_type_identity(text),
                    });
                }
                if let Some(symbol) = program
                    .resolved
                    .type_symbol(&program.dense_index, reference)
                    && let Ok(Item::TypeAlias(alias)) = self.declaration(symbol)
                    && alias.type_parameters.is_empty()
                    && alias.lifetime_parameters.is_empty()
                {
                    return self.reference(alias.expansion, depth + 1);
                }
                if program
                    .typed
                    .type_pool
                    .row(carrier)
                    .is_some_and(|row| row.kind == TypeKind::GenericParam)
                {
                    return Ok(compound(
                        TypeForm::Named,
                        [atom(Label::Name, name.as_str(&program.ast))],
                    ));
                }
                self.check_arguments(reference, depth)?;
                self.closed(carrier, false, depth)
            }
            TypeReferenceNode::Generic {
                lifetime_arguments,
                arguments,
                ..
            } => {
                if let Some(symbol) = program
                    .resolved
                    .type_symbol(&program.dense_index, reference)
                {
                    if program.resolved.intrinsic(symbol.raw())
                        == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Classified)
                    {
                        let [scalar_arg, secrecy_arg] = types.type_reference_handles(*arguments)
                        else {
                            return Err("member type lost Classified constructor arguments".into());
                        };
                        if !lifetime_arguments.is_empty() {
                            return Err(
                                "member type Classified constructor does not accept lifetimes"
                                    .into(),
                            );
                        }
                        let row = program
                            .typed
                            .type_pool
                            .row(carrier)
                            .ok_or("member type lost Classified carrier")?;
                        if row.kind != TypeKind::ClassifiedScalar {
                            // `Classified<T, Secrecy::Public>` normalizes directly to `T`.
                            return self.reference(*scalar_arg, depth + 1);
                        }
                        let classified_nominal = self.classified_nominal()?;
                        let scalar_encoded = self.reference(*scalar_arg, depth + 1)?;
                        let secrecy_encoded = match row.data_second {
                            typed_trees::side_table::SECRECY_MODALITY_SECRET => {
                                self.secrecy_secret_index()?
                            }
                            typed_trees::side_table::SECRECY_MODALITY_PARAM => {
                                if let TypeReferenceNode::Named(param_name) =
                                    types.type_reference(*secrecy_arg)
                                {
                                    atom(IndexForm::ConstName, param_name.as_str(&program.ast))
                                } else {
                                    return Err(
                                        "member type lost Classified secrecy parameter name".into(),
                                    );
                                }
                            }
                            _ => {
                                return Err("member type lost Classified secrecy modality".into());
                            }
                        };
                        return Ok(compound(
                            TypeForm::Generic,
                            [
                                atom(Label::Name, &classified_nominal),
                                scalar_encoded,
                                secrecy_encoded,
                            ],
                        ));
                    }
                    if let Some(builtin_name) = match program.resolved.intrinsic(symbol.raw()) {
                        Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Atomic) => {
                            Some("Atomic")
                        }
                        Some(
                            symbol_resolved_trees::side_table::IntrinsicDeclaration::TypeWitness,
                        ) => Some("Type"),
                        _ => None,
                    } {
                        let [argument] = types.type_reference_handles(*arguments) else {
                            return Err("member type lost a builtin constructor argument".into());
                        };
                        if !lifetime_arguments.is_empty() {
                            return Err(
                                "member type builtin constructor does not accept lifetimes".into(),
                            );
                        }
                        let nominal = match self.qualification {
                            Qualification::Ordinary => builtin_name.to_owned(),
                            Qualification::PackageQualified => compound(
                                application_identity::type_identity::vocabulary::NameForm::CompilerType,
                                [atom(Label::Atom, builtin_name)],
                            ),
                        };
                        return Ok(compound(
                            TypeForm::Generic,
                            [
                                atom(Label::Name, &nominal),
                                self.reference(*argument, depth + 1)?,
                            ],
                        ));
                    }
                    match self.declaration(symbol) {
                        Ok(Item::TypeAlias(alias))
                            if (alias.type_parameters.is_empty()
                                || matches!(
                                    types.type_reference(alias.expansion),
                                    TypeReferenceNode::Callable { .. }
                                ))
                                && alias.lifetime_parameters.len() == lifetime_arguments.len() =>
                        {
                            for lt in lifetime_arguments {
                                let _ = self.region_ordinal(lt.as_str(&program.ast));
                            }
                            return self.reference(alias.expansion, depth + 1);
                        }
                        Ok(Item::Data(data)) if data.generic_instance.is_none() => {
                            let data_parameters =
                                program.ast.items.type_parameters(data.type_parameters);
                            let argument_handles = types.type_reference_handles(*arguments);
                            let public_param_count = data_parameters
                                .iter()
                                .filter(|param| !matches!(param.kind, TypeParameterKind::SomeType))
                                .count();
                            let includes_some_openings =
                                argument_handles.len() == data_parameters.len();
                            let omits_some_openings = argument_handles.len() == public_param_count;
                            if (includes_some_openings || omits_some_openings)
                                && (lifetime_arguments.is_empty()
                                    || lifetime_arguments.len() == data.lifetime_parameters.len())
                            {
                                let nominal = super::nominal_name(
                                    self.files,
                                    data.name.source_span(),
                                    data.name.as_str(&program.ast),
                                    self.exact_toolchain,
                                )?;
                                let pool = &program.typed.type_pool;
                                let carrier_arguments = pool
                                    .row(carrier)
                                    .filter(|row| row.kind == TypeKind::GenericInstance)
                                    .map(|row| {
                                        pool.arguments_slice(row.data_second, row.data_third)
                                    });
                                let mut parts = Vec::with_capacity(
                                    1 + lifetime_arguments.len() + public_param_count,
                                );
                                parts.push(atom(Label::Name, &nominal));
                                for lt in lifetime_arguments {
                                    let ordinal = self.region_ordinal(lt.as_str(&program.ast));
                                    parts.push(schema_region(ordinal));
                                }
                                let mut arg_cursor = 0usize;
                                let mut public_arg_index = 0usize;
                                for param in data_parameters {
                                    match param.kind {
                                        TypeParameterKind::SomeType => {
                                            if includes_some_openings {
                                                let arg_handle = argument_handles[arg_cursor];
                                                arg_cursor += 1;
                                                if !matches!(
                                                    types.type_reference(arg_handle),
                                                    TypeReferenceNode::SomeOpening(_)
                                                ) {
                                                    return Err(
                                                        "member type requires an unsupported argument kind"
                                                            .into(),
                                                    );
                                                }
                                            }
                                            continue;
                                        }
                                        TypeParameterKind::Type => {
                                            let arg_handle = argument_handles[arg_cursor];
                                            arg_cursor += 1;
                                            if matches!(
                                                types.type_reference(arg_handle),
                                                TypeReferenceNode::SomeOpening(_)
                                            ) {
                                                return Err(
                                                    "member type requires an unsupported argument kind"
                                                        .into(),
                                                );
                                            }
                                            parts.push(self.reference(arg_handle, depth + 1)?);
                                            public_arg_index += 1;
                                        }
                                        TypeParameterKind::Const { .. }
                                        | TypeParameterKind::Value { .. } => {
                                            let arg_handle = argument_handles[arg_cursor];
                                            arg_cursor += 1;
                                            if matches!(
                                                types.type_reference(arg_handle),
                                                TypeReferenceNode::SomeOpening(_)
                                            ) {
                                                return Err(
                                                    "member type requires an unsupported argument kind"
                                                        .into(),
                                                );
                                            }
                                            let arg_id = carrier_arguments
                                                .and_then(|slice| slice.get(public_arg_index))
                                                .copied()
                                                .and_then(TypeId::new)
                                                .ok_or("member type lost a const argument")?;
                                            let encoded =
                                                if (pool.row(arg_id).is_some_and(|row| {
                                                    row.kind == TypeKind::GenericParam
                                                }) || (matches!(
                                                    param.kind,
                                                    TypeParameterKind::Value { .. }
                                                ) && !pool.row(arg_id).is_some_and(
                                                    |row| row.kind == TypeKind::ConstInteger,
                                                ))) && let TypeReferenceNode::Named(param_name) =
                                                    types.type_reference(arg_handle)
                                                {
                                                    atom(
                                                        IndexForm::ConstName,
                                                        param_name.as_str(&program.ast),
                                                    )
                                                } else {
                                                    self.closed(arg_id, true, depth + 1)?
                                                };
                                            parts.push(encoded);
                                            public_arg_index += 1;
                                        }
                                        TypeParameterKind::Implementation
                                        | TypeParameterKind::Proof { .. }
                                        | TypeParameterKind::Machine { .. }
                                        | TypeParameterKind::Proposition { .. } => {
                                            return Err(
                                                "member type requires an unsupported argument kind"
                                                    .into(),
                                            );
                                        }
                                    }
                                }
                                return Ok(if parts.len() == 1 {
                                    compound(TypeForm::Named, parts)
                                } else {
                                    compound(TypeForm::Generic, parts)
                                });
                            }
                        }
                        Ok(
                            Item::Conformance(..)
                            | Item::Const(..)
                            | Item::Data(..)
                            | Item::Domain(..)
                            | Item::Measure(..)
                            | Item::Package(..)
                            | Item::Use(..)
                            | Item::Machine(..)
                            | Item::Trait(..)
                            | Item::TypeAlias(..),
                        )
                        | Err(_) => {}
                    }
                }
                self.check_arguments(reference, depth)?;
                self.closed(carrier, false, depth)
            }
            TypeReferenceNode::Slice { element_type } => Ok(compound(
                TypeForm::Slice,
                [self.reference(*element_type, depth + 1)?],
            )),
            TypeReferenceNode::Callable { signature } => {
                self.callable_signature(*signature, depth + 1)
            }
            // A literal or const-parameter extent preserves the whole array identity;
            // the element keeps its own occurrence (qualifiers, domains) through recursion.
            TypeReferenceNode::FixedArray {
                element_type,
                length: FixedArrayLength::Literal(length),
            } => Ok(compound(
                TypeForm::Array,
                [
                    self.reference(*element_type, depth + 1)?,
                    atom(ArrayLengthForm::Literal, &length.to_string()),
                ],
            )),
            TypeReferenceNode::FixedArray {
                element_type,
                length: FixedArrayLength::ConstParameter(name),
            } => Ok(compound(
                TypeForm::Array,
                [
                    self.reference(*element_type, depth + 1)?,
                    atom(ArrayLengthForm::ConstParameter, name.as_str(&program.ast)),
                ],
            )),
            _ => Err("member type needs an unsupported region or type application".into()),
        }
    }

    // A generic argument's carrier has no record of a qualifier or region
    // supplied inside an alias. Only accept applications that lose neither.
    fn check_arguments(&self, reference: TypeReferenceHandle, depth: usize) -> Result<(), String> {
        // :DepthCap
        if depth > 32 {
            return Err("member type exceeds the supported substitution depth".into());
        }
        let program = self.program;
        let types = &program.ast.type_references;
        match types.type_reference(reference) {
            TypeReferenceNode::Unit
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Callable { .. } => {}
            TypeReferenceNode::Generic { arguments, .. } => {
                for &argument in types.type_reference_handles(*arguments) {
                    self.check_arguments(argument, depth + 1)?;
                }
            }
            TypeReferenceNode::Slice { element_type } => {
                self.check_arguments(*element_type, depth + 1)?;
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length:
                    FixedArrayLength::Literal(_)
                    | FixedArrayLength::ConstParameter(_)
                    | FixedArrayLength::Expression(_),
            } => self.check_arguments(*element_type, depth + 1)?,
            _ => return Err("member type needs a richer argument identity".into()),
        }
        if let Some(symbol) = program
            .resolved
            .type_symbol(&program.dense_index, reference)
            && let Ok(Item::TypeAlias(alias)) = self.declaration(symbol)
        {
            self.check_arguments(alias.expansion, depth + 1)?;
        }
        Ok(())
    }

    // Only the authenticated core placement constructor exposes its first
    // argument as a domain subject. Keep the whole application in the identity.
    fn domain_carrier_matches(&self, target: TypeId, carrier: TypeId) -> bool {
        let matches_value = |candidate: TypeId| -> bool {
            if candidate == target {
                return true;
            }
            if self.layout_subject(candidate).ok() == Some(target) {
                return true;
            }
            let pool = &self.program.typed.type_pool;
            match (pool.row(target), pool.row(candidate)) {
                (Some(t), Some(c))
                    if t.kind == TypeKind::Slice
                        && c.kind == TypeKind::Array
                        && t.data_first == c.data_first =>
                {
                    true
                }
                (Some(t), Some(c))
                    if t.kind == TypeKind::GenericInstance
                        && c.kind == TypeKind::GenericInstance
                        && t.data_first == c.data_first
                        && t.data_third == c.data_third =>
                {
                    let target_arguments = pool.arguments_slice(t.data_second, t.data_third);
                    let carrier_arguments = pool.arguments_slice(c.data_second, c.data_third);
                    target_arguments
                        .iter()
                        .zip(carrier_arguments)
                        .all(|(&targ, &carg)| {
                            targ == carg
                                || TypeId::new(targ)
                                    .and_then(|id| pool.row(id))
                                    .is_some_and(|row| row.kind == TypeKind::GenericParam)
                        })
                }
                _ => false,
            }
        };
        if matches_value(carrier) {
            return true;
        }
        let pool = &self.program.typed.type_pool;
        if let Some(row) = pool.row(carrier)
            && row.kind == TypeKind::Reference
            && let Some(referee) = TypeId::new(row.data_first)
        {
            return matches_value(referee);
        }
        false
    }

    fn layout_subject(&self, carrier: TypeId) -> Result<TypeId, String> {
        let pool = &self.program.typed.type_pool;
        let Some(row) = pool
            .row(carrier)
            .filter(|row| row.kind == TypeKind::GenericInstance)
        else {
            return Err("member domain requires its exact declared carrier".into());
        };
        let [subject, policy] = pool.arguments_slice(row.data_second, row.data_third) else {
            return Err("member domain requires its exact declared carrier".into());
        };
        let symbol = SymbolId::new(row.data_first).ok_or("layout lost its constructor")?;
        let Item::Data(data) = self.declaration(symbol)? else {
            return Err("member domain requires its exact declared carrier".into());
        };
        let intrinsic = self
            .files
            .file_at(data.name.source_span())
            .filter(|source| self.files.source_is_selected(source.source_id))
            .and_then(source_symbol_table::source_symbols::recognize_bundled_core_file)
            .and_then(|file| {
                SealedIntrinsicCatalog::classify_bundled(file, data.name.as_str(&self.program.ast))
            });
        if data.supply_mode != DataSupplyMode::BoundaryOpaque
            || intrinsic != Some(SealedIntrinsic::LayoutStorageData)
        {
            return Err("member domain requires its exact declared carrier".into());
        }
        let policy = TypeId::new(*policy)
            .and_then(|id| pool.row(id))
            .ok_or("layout lost its policy application")?;
        let subject_id =
            TypeId::new(*subject).ok_or_else(|| "layout lost its semantic type".to_owned())?;
        let policy_matches_subject = if policy.kind == TypeKind::GenericInstance {
            pool.arguments_slice(policy.data_second, policy.data_third) == [*subject]
        } else if let Some(policy_sym) = SymbolId::new(policy.data_first)
            && let Ok(Item::Conformance(conformance)) = self.declaration(policy_sym)
            && let [trait_arg] = self
                .program
                .ast
                .type_references
                .type_reference_handles(conformance.trait_arguments)
        {
            self.program.type_reference_type(*trait_arg) == Some(subject_id)
        } else {
            false
        };
        if !policy_matches_subject {
            return Err("layout requires a policy applied to its semantic type".into());
        }
        TypeId::new(*subject).ok_or_else(|| "layout lost its semantic type".into())
    }

    // A callable key may canonicalize a selected implementation by its
    // operations and binder use. Inline operations and a direct, positional
    // trait application leave the declaration and argument order unchanged.
    fn positional_implementation(&self, implementation: &ConformanceItem) -> bool {
        let syntax = &self.program.ast;
        let parameters = syntax.items.type_parameters(implementation.type_parameters);
        let arguments = syntax
            .type_references
            .type_reference_handles(implementation.trait_arguments);
        let members = syntax.items.conformance_members(implementation.members);
        implementation.trait_lifetime_arguments.is_empty()
            && !members.is_empty()
            && members.iter().all(|member| matches!(member, ConformanceMember::Machine(_)))
            && arguments.len() == parameters.len()
            && parameters.iter().zip(arguments).all(|(parameter, &argument)| {
                matches!(parameter.kind, TypeParameterKind::Type)
                    && matches!(syntax.type_references.type_reference(argument), TypeReferenceNode::Named(name)
                        if name.as_str(syntax) == parameter.name.as_str(syntax))
            })
    }

    fn closed(&self, carrier: TypeId, index: bool, depth: usize) -> Result<String, String> {
        // :DepthCap
        if depth > 32 {
            return Err("member type exceeds the supported substitution depth".into());
        }
        let pool = &self.program.typed.type_pool;
        let row = pool.row(carrier).ok_or("member type lost its carrier")?;
        if index && row.kind == TypeKind::ConstInteger {
            let bits = u64::from(row.data_second) | (u64::from(row.data_third) << 32);
            let signed = TypeId::new(row.data_first)
                .and_then(|id| pool.row(id))
                .is_some_and(|carrier_row| {
                    carrier_row.kind == TypeKind::Int && carrier_row.data_first == 1
                });
            let text = if signed {
                (bits as i64).to_string()
            } else {
                bits.to_string()
            };
            return Ok(atom(IndexForm::Integer, &text));
        }
        if !index {
            if carrier == TypeId::UNIT {
                return Ok(bare(TypeForm::Unit));
            }
            if row.kind == TypeKind::Reference {
                let referent =
                    TypeId::new(row.data_first).ok_or("member type lost reference target")?;
                let form = match row.data_second {
                    0 => TypeForm::Reference,
                    1 => TypeForm::MutableReference,
                    2 => TypeForm::WriteOnlyReference,
                    _ => return Err("member type lost reference access".into()),
                };
                let encoded = self.closed(referent, false, depth + 1)?;
                return Ok(if self.in_callable.get() {
                    let ordinal = self.fresh_region_ordinal();
                    compound(form, [encoded, schema_region(ordinal)])
                } else {
                    match self.qualification {
                        Qualification::Ordinary => compound(form, [encoded]),
                        Qualification::PackageQualified => {
                            compound(form, [encoded, bare(RegionForm::Elided)])
                        }
                    }
                });
            }
            if row.kind == TypeKind::Machine {
                let previous = self.in_callable.replace(true);
                let result = (|| {
                    let mut children = Vec::new();
                    for &param_raw in pool.arguments_slice(row.data_first, row.data_second) {
                        let param_id =
                            TypeId::new(param_raw).ok_or("member type lost callable parameter")?;
                        let encoded = self.closed(param_id, false, depth + 1)?;
                        children.push(compound(
                            CallableForm::Type,
                            [atom(Label::Kind, "param"), encoded],
                        ));
                    }
                    let return_id =
                        TypeId::new(row.data_third).ok_or("member type lost callable return")?;
                    if return_id != TypeId::UNIT {
                        let encoded = self.closed(return_id, false, depth + 1)?;
                        children.push(compound(
                            CallableForm::Type,
                            [atom(Label::Kind, "return"), encoded],
                        ));
                    }
                    Ok(compound(
                        TypeForm::Callable,
                        [compound(CallableForm::Record, children)],
                    ))
                })();
                self.in_callable.set(previous);
                return result;
            }
            if row.kind == TypeKind::ClassifiedScalar {
                let scalar = TypeId::new(row.data_first)
                    .ok_or("member type lost classified scalar carrier")?;
                let classified_nominal = self.classified_nominal()?;
                let secrecy_encoded = match row.data_second {
                    typed_trees::side_table::SECRECY_MODALITY_SECRET => {
                        self.secrecy_secret_index()?
                    }
                    typed_trees::side_table::SECRECY_MODALITY_PARAM => {
                        let param_symbol = SymbolId::new(row.data_third)
                            .ok_or("member type lost secrecy parameter symbol")?;
                        let param_span = self
                            .program
                            .resolved
                            .parameter_symbols
                            .iter()
                            .find_map(|&(span, sym)| (sym == param_symbol).then_some(span))
                            .ok_or("member type lost secrecy parameter span")?;
                        let param_name = self.files.text_at(param_span);
                        atom(IndexForm::ConstName, param_name)
                    }
                    _ => return Err("member type lost classified scalar secrecy modality".into()),
                };
                return Ok(compound(
                    TypeForm::Generic,
                    [
                        atom(Label::Name, &classified_nominal),
                        self.closed(scalar, false, depth + 1)?,
                        secrecy_encoded,
                    ],
                ));
            }
            if row.kind == TypeKind::Slice {
                let element =
                    TypeId::new(row.data_first).ok_or("member type lost slice element")?;
                return Ok(compound(
                    TypeForm::Slice,
                    [self.closed(element, false, depth + 1)?],
                ));
            }
            if row.kind == TypeKind::Array
                && let typed_trees::side_table::FixedArrayExtent::Literal(length) =
                    pool.array_extent(carrier)
            {
                let element =
                    TypeId::new(row.data_first).ok_or("member type lost array element")?;
                return Ok(compound(
                    TypeForm::Array,
                    [
                        self.closed(element, false, depth + 1)?,
                        atom(ArrayLengthForm::Literal, &length.to_string()),
                    ],
                ));
            }
            let primitive = match carrier {
                TypeId::BOOL => Some("bool".to_owned()),
                _ if row.kind == TypeKind::Bool => pool.scalar_name(carrier),
                TypeId::ADDRESS => Some("address".to_owned()),
                TypeId::F32 => Some("f32".to_owned()),
                TypeId::F64 => Some("f64".to_owned()),
                _ if row.kind == TypeKind::Int
                    && row.data_first <= 1
                    && (1..=128).contains(&row.data_second)
                    && row.data_third == 0 =>
                {
                    let sign = if row.data_first == 1 { 'i' } else { 'u' };
                    Some(format!("{sign}{}", row.data_second))
                }
                _ => None,
            };
            if let Some(name) = primitive {
                return Ok(match self.qualification {
                    Qualification::Ordinary => {
                        compound(TypeForm::Named, [atom(Label::Name, &name)])
                    }
                    Qualification::PackageQualified => compiler_type_identity(&name),
                });
            }
        }
        let arguments = match row.kind {
            TypeKind::Data => &[][..],
            TypeKind::GenericInstance if row.data_third > 0 => {
                pool.arguments_slice(row.data_second, row.data_third)
            }
            _ => return Err("member type requires a closed nominal application".into()),
        };
        let symbol = SymbolId::new(row.data_first).ok_or("member type lost its nominal owner")?;
        if !index
            && let Some(builtin_name) = match self.program.resolved.intrinsic(symbol.raw()) {
                Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Atomic) => {
                    Some("Atomic")
                }
                Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::TypeWitness) => {
                    Some("Type")
                }
                _ => None,
            }
        {
            let [argument] = arguments else {
                return Err("member type lost a builtin constructor argument".into());
            };
            let arg_id = TypeId::new(*argument).ok_or("member type lost a type argument")?;
            let nominal = match self.qualification {
                Qualification::Ordinary => builtin_name.to_owned(),
                Qualification::PackageQualified => compound(
                    application_identity::type_identity::vocabulary::NameForm::CompilerType,
                    [atom(Label::Atom, builtin_name)],
                ),
            };
            return Ok(compound(
                TypeForm::Generic,
                [
                    atom(Label::Name, &nominal),
                    self.closed(arg_id, false, depth + 1)?,
                ],
            ));
        }
        if index
            && row.kind == TypeKind::Data
            && let Some((owner_symbol, ordinal)) = self.program.resolved.variant_owner(symbol)
        {
            let Item::Data(data) = self.declaration(owner_symbol)? else {
                return Err("member type has an unsupported nominal owner".into());
            };
            let syntax = &self.program.ast;
            if data.generic_instance.is_some()
                || !data.lifetime_parameters.is_empty()
                || !syntax
                    .items
                    .type_parameters(data.type_parameters)
                    .is_empty()
            {
                return Err("member type has an unsupported nominal owner".into());
            }
            let Some(DataMember::Variant(variant)) = syntax
                .items
                .data_members(data.members)
                .get(ordinal as usize)
            else {
                return Err("member type lost its case declaration".into());
            };
            if !variant.payload.is_empty() {
                return Err("member type requires a unit case constant".into());
            }
            let local = format!(
                "{}::{}",
                data.name.as_str(syntax),
                variant.name.as_str(syntax)
            );
            let nominal = super::nominal_name(
                self.files,
                data.name.source_span(),
                &local,
                self.exact_toolchain,
            )?;
            return Ok(if self.qualification == Qualification::PackageQualified {
                atom(IndexForm::ConstName, &nominal)
            } else {
                compound(TypeForm::Named, [atom(Label::Name, &nominal)])
            });
        }
        let (name, parameters, allow_some_type) = match self.declaration(symbol)? {
            Item::Data(data) if !index && data.generic_instance.is_none() => {
                (&data.name, data.type_parameters, true)
            }
            Item::Trait(definition) if !index && definition.lifetime_parameters.is_empty() => {
                (&definition.name, definition.type_parameters, false)
            }
            Item::Conformance(implementation)
                if (index || self.qualification == Qualification::PackageQualified)
                    && implementation.lifetime_parameters.is_empty()
                    && (self.positional_implementation(implementation)
                        || (implementation.trait_lifetime_arguments.is_empty()
                            && !implementation.members.is_empty()
                            && self
                                .program
                                .ast
                                .items
                                .conformance_members(implementation.members)
                                .iter()
                                .all(|member| {
                                    matches!(member, ConformanceMember::Machine(_))
                                })
                            && self
                                .program
                                .ast
                                .items
                                .type_parameters(implementation.type_parameters)
                                .iter()
                                .all(|parameter| {
                                    matches!(
                                        parameter.kind,
                                        TypeParameterKind::Type | TypeParameterKind::Const { .. }
                                    )
                                }))) =>
            {
                (
                    implementation
                        .alias
                        .as_ref()
                        .ok_or("member type lost its selected implementation")?,
                    implementation.type_parameters,
                    false,
                )
            }
            _ => return Err("member type has an unsupported nominal owner".into()),
        };
        let syntax = &self.program.ast;
        let parameters = syntax.items.type_parameters(parameters);
        let public_parameter_count = parameters
            .iter()
            .filter(|parameter| {
                !(allow_some_type && matches!(parameter.kind, TypeParameterKind::SomeType))
            })
            .count();
        if arguments.len() != public_parameter_count || arguments.len() != row.data_third as usize {
            return Err("member type lost its closed argument tuple".into());
        }
        let nominal = super::nominal_name(
            self.files,
            name.source_span(),
            name.as_str(syntax),
            self.exact_toolchain,
        )?;
        // A selected implementation in a const slot (for example the policy
        // of LayoutStorage) keeps its static application in a description.
        let indexed = index && self.qualification == Qualification::PackageQualified;
        let mut parts = Vec::with_capacity(1 + arguments.len());
        parts.push(if indexed {
            atom(IndexForm::ConstName, &nominal)
        } else {
            atom(Label::Name, &nominal)
        });
        for (parameter, &argument) in parameters
            .iter()
            .filter(|parameter| {
                !(allow_some_type && matches!(parameter.kind, TypeParameterKind::SomeType))
            })
            .zip(arguments)
        {
            let index = match parameter.kind {
                TypeParameterKind::Type => false,
                TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. } => true,
                TypeParameterKind::SomeType
                | TypeParameterKind::Implementation
                | TypeParameterKind::Proof { .. }
                | TypeParameterKind::Machine { .. }
                | TypeParameterKind::Proposition { .. } => {
                    return Err("member type requires an unsupported argument kind".into());
                }
            };
            parts.push(self.closed(
                TypeId::new(argument).ok_or("member type lost an argument")?,
                index,
                depth + 1,
            )?);
        }
        Ok(if indexed {
            if arguments.is_empty() {
                parts.into_iter().next().unwrap_or_default()
            } else {
                compound(IndexForm::StaticApplication, parts)
            }
        } else if arguments.is_empty() {
            compound(TypeForm::Named, parts)
        } else {
            compound(TypeForm::Generic, parts)
        })
    }

    fn classified_nominal(&self) -> Result<String, String> {
        let symbol = self
            .program
            .resolved
            .unique_intrinsic(symbol_resolved_trees::side_table::IntrinsicDeclaration::Classified)
            .ok_or("member type lost Classified declaration")?;
        let Item::Data(data) = self.declaration(symbol)? else {
            return Err("member type lost Classified data declaration".into());
        };
        super::nominal_name(
            self.files,
            data.name.source_span(),
            data.name.as_str(&self.program.ast),
            self.exact_toolchain,
        )
    }

    fn secrecy_secret_index(&self) -> Result<String, String> {
        let symbol = self
            .program
            .resolved
            .unique_intrinsic(symbol_resolved_trees::side_table::IntrinsicDeclaration::Secrecy)
            .ok_or("member type lost Secrecy declaration")?;
        let Item::Data(data) = self.declaration(symbol)? else {
            return Err("member type lost Secrecy data declaration".into());
        };
        let local = format!("{}::Secret", data.name.as_str(&self.program.ast));
        let nominal = super::nominal_name(
            self.files,
            data.name.source_span(),
            &local,
            self.exact_toolchain,
        )?;
        Ok(if self.qualification == Qualification::PackageQualified {
            atom(IndexForm::ConstName, &nominal)
        } else {
            compound(TypeForm::Named, [atom(Label::Name, &nominal)])
        })
    }

    fn domain_name(&self, domain: &DomainDefinition) -> Result<String, String> {
        let declared_at = domain.name.source_span();
        let name = domain.name.as_str(&self.program.ast);
        if self.qualification == Qualification::PackageQualified {
            let nominal = super::nominal_name(self.files, declared_at, name, self.exact_toolchain)?;
            return Ok(declared_domain(&nominal));
        }
        // Ordinary callable coordinates use the domain's source scope.
        let source = self
            .files
            .file_at(declared_at)
            .ok_or("member type lost a domain source")?;
        let scope = match source.dependency_scope {
            DependencyScope::Product => "product",
            DependencyScope::Build => "build",
        };
        if source.origin == SourceOrigin::ToolchainLibrary && source.package_identity.is_none() {
            return Ok(format!(
                "toolchain-library:{scope}:{}::{name}",
                source.logical_filename()?
            ));
        }
        let namespace = source.directory_namespace()?;
        let qualified = if namespace.is_empty() {
            name.to_owned()
        } else {
            format!("{}::{name}", namespace.join("::"))
        };
        if let Some(package) = source.package_identity {
            return Ok(format!(
                "package:{}:{scope}::{qualified}",
                wire::digest_encoder::hex(&package.digest())
            ));
        }
        match source.origin {
            SourceOrigin::Toolchain => Ok(format!("toolchain:{scope}::{name}")),
            SourceOrigin::ToolchainContract => {
                Ok(format!("toolchain-contract:{scope}::{qualified}"))
            }
            _ => Err("member type lost its domain package".into()),
        }
    }
}

fn declared_domain(name: &str) -> String {
    compound(ConstraintForm::DeclaredDomain, [atom(Label::Name, name)])
}
