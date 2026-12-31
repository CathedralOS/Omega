// Generic inductive family declaration, constructor terms, structural matches,
// and checked structural recursion for named mathematical definitions.
use super::*;
use syntax_trees::expression::{
    MatchFieldAction, MatchPattern, TableCallExpression, TableMatchExpression, TableStructLiteral,
};
use syntax_trees::item::{DataMember, DataProperties, TypeParameterKind};

pub(super) enum FamilyShape {
    Plain(PlainData),
    Generic(GenericPlainData),
}

impl FamilyShape {
    fn parameters(&self) -> u32 {
        match self {
            Self::Plain(_) => 0,
            Self::Generic(shape) => shape.parameters(),
        }
    }

    fn cases(&self) -> usize {
        match self {
            Self::Plain(shape) => shape.cases(),
            Self::Generic(shape) => shape.cases(),
        }
    }

    fn field_count(&self, case: usize) -> Option<usize> {
        match self {
            Self::Plain(shape) => (case < shape.cases()).then(|| shape.fields(case).len()),
            Self::Generic(shape) => shape.fields(case).map(<[GenericPlainField]>::len),
        }
    }

    fn recursive_fields(&self, case: usize) -> Vec<usize> {
        match self {
            Self::Plain(shape) => {
                if case >= shape.cases() {
                    return Vec::new();
                }
                shape
                    .fields(case)
                    .iter()
                    .enumerate()
                    .filter_map(|(field_index, kind)| {
                        matches!(kind, PlainField::Recursive).then_some(field_index)
                    })
                    .collect()
            }
            Self::Generic(shape) => shape
                .fields(case)
                .into_iter()
                .flatten()
                .enumerate()
                .filter_map(|(field_index, kind)| {
                    (*kind == GenericPlainField::Recursive).then_some(field_index)
                })
                .collect(),
        }
    }
}

pub(super) struct GenericFamily<'syntax> {
    pub(super) symbol: SymbolId,
    pub(super) first: u32,
    pub(super) shape: FamilyShape,
    pub(super) case_fields: Vec<Vec<&'syntax str>>,
}

struct AppliedSum {
    family: usize,
    symbol: SymbolId,
    first: u32,
    arguments: Vec<TermHandle>,
    levels: Vec<Level>,
}

fn remap_free_vars(
    arena: &mut mathematical_kernel::TermArena,
    root: TermHandle,
    depth: u32,
    map_free: &impl Fn(u32) -> u32,
) -> TermHandle {
    match arena.get(root) {
        Term::Dummy
        | Term::Sort(_)
        | Term::Two
        | Term::TwoZero
        | Term::TwoOne
        | Term::Empty
        | Term::Constant { .. } => root,
        Term::Variable(index) => {
            if index < depth {
                root
            } else {
                arena.insert(Term::Variable(depth + map_free(index - depth)))
            }
        }
        Term::Pi { domain, codomain } => {
            let domain = remap_free_vars(arena, domain, depth, map_free);
            let codomain = remap_free_vars(arena, codomain, depth + 1, map_free);
            arena.insert(Term::Pi { domain, codomain })
        }
        Term::Sigma { domain, codomain } => {
            let domain = remap_free_vars(arena, domain, depth, map_free);
            let codomain = remap_free_vars(arena, codomain, depth + 1, map_free);
            arena.insert(Term::Sigma { domain, codomain })
        }
        Term::Lambda { domain, body } => {
            let domain = remap_free_vars(arena, domain, depth, map_free);
            let body = remap_free_vars(arena, body, depth + 1, map_free);
            arena.insert(Term::Lambda { domain, body })
        }
        Term::Apply { function, argument } => {
            let function = remap_free_vars(arena, function, depth, map_free);
            let argument = remap_free_vars(arena, argument, depth, map_free);
            arena.insert(Term::Apply { function, argument })
        }
        Term::Pair { first, second } => {
            let first = remap_free_vars(arena, first, depth, map_free);
            let second = remap_free_vars(arena, second, depth, map_free);
            arena.insert(Term::Pair { first, second })
        }
        Term::Fst { pair } => {
            let pair = remap_free_vars(arena, pair, depth, map_free);
            arena.insert(Term::Fst { pair })
        }
        Term::Snd { pair } => {
            let pair = remap_free_vars(arena, pair, depth, map_free);
            arena.insert(Term::Snd { pair })
        }
        Term::CaseTwo {
            motive,
            zero_branch,
            one_branch,
            scrutinee,
        } => {
            let motive = remap_free_vars(arena, motive, depth, map_free);
            let zero_branch = remap_free_vars(arena, zero_branch, depth, map_free);
            let one_branch = remap_free_vars(arena, one_branch, depth, map_free);
            let scrutinee = remap_free_vars(arena, scrutinee, depth, map_free);
            arena.insert(Term::CaseTwo {
                motive,
                zero_branch,
                one_branch,
                scrutinee,
            })
        }
        Term::Id { ty, left, right } => {
            let ty = remap_free_vars(arena, ty, depth, map_free);
            let left = remap_free_vars(arena, left, depth, map_free);
            let right = remap_free_vars(arena, right, depth, map_free);
            arena.insert(Term::Id { ty, left, right })
        }
        Term::Refl { ty, value } => {
            let ty = remap_free_vars(arena, ty, depth, map_free);
            let value = remap_free_vars(arena, value, depth, map_free);
            arena.insert(Term::Refl { ty, value })
        }
        Term::IdEliminate {
            motive,
            base,
            endpoint,
            proof,
        } => {
            let motive = remap_free_vars(arena, motive, depth, map_free);
            let base = remap_free_vars(arena, base, depth, map_free);
            let endpoint = remap_free_vars(arena, endpoint, depth, map_free);
            let proof = remap_free_vars(arena, proof, depth, map_free);
            arena.insert(Term::IdEliminate {
                motive,
                base,
                endpoint,
                proof,
            })
        }
        Term::EmptyEliminate { ty, scrutinee } => {
            let ty = remap_free_vars(arena, ty, depth, map_free);
            let scrutinee = remap_free_vars(arena, scrutinee, depth, map_free);
            arena.insert(Term::EmptyEliminate { ty, scrutinee })
        }
        Term::Squash { ty } => {
            let ty = remap_free_vars(arena, ty, depth, map_free);
            arena.insert(Term::Squash { ty })
        }
        Term::Box { ty } => {
            let ty = remap_free_vars(arena, ty, depth, map_free);
            arena.insert(Term::Box { ty })
        }
        Term::SquashIntro { ty, value } => {
            let ty = remap_free_vars(arena, ty, depth, map_free);
            let value = remap_free_vars(arena, value, depth, map_free);
            arena.insert(Term::SquashIntro { ty, value })
        }
        Term::BoxIntro { ty, value } => {
            let ty = remap_free_vars(arena, ty, depth, map_free);
            let value = remap_free_vars(arena, value, depth, map_free);
            arena.insert(Term::BoxIntro { ty, value })
        }
        Term::SquashEliminate {
            proposition,
            function,
            scrutinee,
        } => {
            let proposition = remap_free_vars(arena, proposition, depth, map_free);
            let function = remap_free_vars(arena, function, depth, map_free);
            let scrutinee = remap_free_vars(arena, scrutinee, depth, map_free);
            arena.insert(Term::SquashEliminate {
                proposition,
                function,
                scrutinee,
            })
        }
        Term::BoxEliminate {
            motive,
            body,
            scrutinee,
        } => {
            let motive = remap_free_vars(arena, motive, depth, map_free);
            let body = remap_free_vars(arena, body, depth, map_free);
            let scrutinee = remap_free_vars(arena, scrutinee, depth, map_free);
            arena.insert(Term::BoxEliminate {
                motive,
                body,
                scrutinee,
            })
        }
    }
}

pub(super) fn term_mentions_var(
    arena: &mathematical_kernel::TermArena,
    root: TermHandle,
    target: u32,
) -> bool {
    let mut stack = vec![(root, target)];
    while let Some((handle, wanted)) = stack.pop() {
        match arena.get(handle) {
            Term::Dummy
            | Term::Sort(_)
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::Empty
            | Term::Constant { .. } => {}
            Term::Variable(index) => {
                if index == wanted {
                    return true;
                }
            }
            Term::Pi { domain, codomain }
            | Term::Sigma { domain, codomain }
            | Term::Lambda {
                domain,
                body: codomain,
            } => {
                stack.push((domain, wanted));
                if let Some(next) = wanted.checked_add(1) {
                    stack.push((codomain, next));
                }
            }
            Term::Apply { function, argument } => {
                stack.push((function, wanted));
                stack.push((argument, wanted));
            }
            Term::Pair { first, second } => {
                stack.push((first, wanted));
                stack.push((second, wanted));
            }
            Term::Fst { pair } | Term::Snd { pair } => {
                stack.push((pair, wanted));
            }
            Term::CaseTwo {
                motive,
                zero_branch,
                one_branch,
                scrutinee,
            } => {
                stack.push((motive, wanted));
                stack.push((zero_branch, wanted));
                stack.push((one_branch, wanted));
                stack.push((scrutinee, wanted));
            }
            Term::Id { ty, left, right } => {
                stack.push((ty, wanted));
                stack.push((left, wanted));
                stack.push((right, wanted));
            }
            Term::Refl { ty, value } => {
                stack.push((ty, wanted));
                stack.push((value, wanted));
            }
            Term::IdEliminate {
                motive,
                base,
                endpoint,
                proof,
            } => {
                stack.push((motive, wanted));
                stack.push((base, wanted));
                stack.push((endpoint, wanted));
                stack.push((proof, wanted));
            }
            Term::EmptyEliminate { ty, scrutinee } => {
                stack.push((ty, wanted));
                stack.push((scrutinee, wanted));
            }
            Term::Squash { ty } | Term::Box { ty } => {
                stack.push((ty, wanted));
            }
            Term::SquashIntro { ty, value } | Term::BoxIntro { ty, value } => {
                stack.push((ty, wanted));
                stack.push((value, wanted));
            }
            Term::SquashEliminate {
                proposition,
                function,
                scrutinee,
            } => {
                stack.push((proposition, wanted));
                stack.push((function, wanted));
                stack.push((scrutinee, wanted));
            }
            Term::BoxEliminate {
                motive,
                body,
                scrutinee,
            } => {
                stack.push((motive, wanted));
                stack.push((body, wanted));
                stack.push((scrutinee, wanted));
            }
        }
    }
    false
}

impl<'syntax> Reader<'_, 'syntax> {
    fn generic_family(&mut self, symbol: SymbolId) -> Option<usize> {
        if let Some(existing) = self
            .generics
            .iter()
            .position(|family| family.symbol == symbol)
        {
            return Some(existing);
        }
        let context = self.context;
        let syntax = context.syntax;
        let Item::Data(data) = syntax.items.item(context.item_for_symbol(symbol.raw())?) else {
            return None;
        };
        if data.supply_mode != language_core::DataSupplyMode::CheckedShape
            || data.generic_instance.is_some()
            || !data.requires_facts.is_empty()
            || data.quotient.is_some()
            || data.access_policy.is_some()
            || !data.lifetime_parameters.is_empty()
            || data.properties != DataProperties::default()
        {
            return None;
        }
        let type_parameters = syntax.items.type_parameters(data.type_parameters);
        if !type_parameters.iter().all(|param| {
            matches!(param.kind, TypeParameterKind::Type)
                && param.bounds == DataProperties::default()
        }) {
            return None;
        }

        if type_parameters.is_empty() {
            let mut case_names = Vec::new();
            let mut case_fields = Vec::new();
            let mut case_kinds = Vec::new();
            for member in syntax.items.data_members(data.members) {
                let DataMember::Variant(variant) = member else {
                    return None;
                };
                if !variant.requires_facts.is_empty() {
                    return None;
                }
                let payload = syntax.items.data_payload_fields(variant.payload);
                let mut field_names = Vec::with_capacity(payload.len());
                let mut field_kinds = Vec::with_capacity(payload.len());
                for field in payload {
                    let is_recursive = matches!(
                        syntax.type_references.type_reference(field.type_reference),
                        TypeReferenceNode::Named(_)
                    ) && context
                        .resolved
                        .type_symbol(context.dense_index, field.type_reference)
                        == Some(symbol);
                    let kind = if is_recursive {
                        PlainField::Recursive
                    } else {
                        PlainField::Payload(self.reference_ty(&[], field.type_reference)?)
                    };
                    field_names.push(field.name.as_str(syntax));
                    field_kinds.push(kind);
                }
                case_names.push(variant.name.as_str(syntax));
                case_fields.push(field_names);
                case_kinds.push(field_kinds);
            }
            let shape = PlainData::new(case_kinds)?;
            let decl_handle = SymbolHandle::from_parts(symbol.raw(), 1);
            let (first, shape) = if let Some((pos, existing_shape)) = self
                .signature
                .entries
                .iter()
                .enumerate()
                .find_map(|(pos, entry)| match &entry.kind {
                    SignatureEntryKind::Data {
                        declaration, shape, ..
                    } if *declaration == decl_handle => Some((pos, shape.clone())),
                    _ => None,
                }) {
                (u32::try_from(pos).ok()?, existing_shape)
            } else {
                let first = u32::try_from(self.signature.declarations.len()).ok()?;
                let declarations = shape.declarations(&mut self.signature.arena, first);
                let data_name = data.name.as_str(syntax);
                for declaration in declarations {
                    let position = self.signature.declarations.len() as u32;
                    let (kind, label) = if position == first {
                        (
                            SignatureEntryKind::Data {
                                declaration: decl_handle,
                                shape: shape.clone(),
                                type_identity: Box::from(data_name),
                            },
                            Box::from(data_name),
                        )
                    } else if let Some(case) = (0..case_names.len())
                        .find(|&case| shape.constructor_entry(first, case) == position)
                    {
                        (
                            SignatureEntryKind::Constructor {
                                data: first,
                                case: case as u32,
                            },
                            format!("{data_name}::{}", case_names[case]).into_boxed_str(),
                        )
                    } else {
                        (
                            SignatureEntryKind::Encoding { data: first },
                            format!("{data_name} induction").into_boxed_str(),
                        )
                    };
                    self.signature
                        .entries
                        .push(SignatureEntry { kind, name: label });
                    self.signature.declarations.push(declaration);
                }
                (first, shape)
            };
            let index = self.generics.len();
            self.generics.push(GenericFamily {
                symbol,
                first,
                shape: FamilyShape::Plain(shape),
                case_fields,
            });
            return Some(index);
        }

        let param_symbols: Vec<Option<SymbolId>> = type_parameters
            .iter()
            .map(|param| context.resolved.parameter_symbol(param.name.source_span()))
            .collect();
        let param_names: Vec<&str> = type_parameters
            .iter()
            .map(|param| param.name.as_str(syntax))
            .collect();
        let match_type_param = |type_ref: TypeReferenceHandle| -> Option<u32> {
            let TypeReferenceNode::Named(ident) = syntax.type_references.type_reference(type_ref)
            else {
                return None;
            };
            let resolved_sym = context.resolved.type_symbol(context.dense_index, type_ref);
            let spelling = ident.as_str(syntax);
            let position = param_symbols.iter().zip(param_names.iter()).position(
                |(&param_sym, &param_name)| {
                    (param_sym.is_some() && param_sym == resolved_sym) || param_name == spelling
                },
            )?;
            u32::try_from(position).ok()
        };

        let mut case_names = Vec::new();
        let mut case_fields = Vec::new();
        let mut case_kinds = Vec::new();
        for member in syntax.items.data_members(data.members) {
            let DataMember::Variant(variant) = member else {
                return None;
            };
            if !variant.requires_facts.is_empty() {
                return None;
            }
            let payload = syntax.items.data_payload_fields(variant.payload);
            let mut field_names = Vec::with_capacity(payload.len());
            let mut field_kinds = Vec::with_capacity(payload.len());
            for field in payload {
                let kind = match syntax.type_references.type_reference(field.type_reference) {
                    TypeReferenceNode::Named(_) => {
                        GenericPlainField::Parameter(match_type_param(field.type_reference)?)
                    }
                    TypeReferenceNode::Generic {
                        arguments,
                        lifetime_arguments,
                        ..
                    } if lifetime_arguments.is_empty() => {
                        let base = context
                            .resolved
                            .type_symbol(context.dense_index, field.type_reference)?;
                        if base != symbol {
                            return None;
                        }
                        let arg_handles = syntax.type_references.type_reference_handles(*arguments);
                        if arg_handles.len() != type_parameters.len() {
                            return None;
                        }
                        for (expected_pos, &arg_ref) in arg_handles.iter().enumerate() {
                            if match_type_param(arg_ref)? != expected_pos as u32 {
                                return None;
                            }
                        }
                        GenericPlainField::Recursive
                    }
                    _ => return None,
                };
                field_names.push(field.name.as_str(syntax));
                field_kinds.push(kind);
            }
            case_names.push(variant.name.as_str(syntax));
            case_fields.push(field_names);
            case_kinds.push(field_kinds);
        }
        let parameter_count = u32::try_from(type_parameters.len()).ok()?;
        let shape = GenericPlainData::new(parameter_count, case_kinds)?;
        let first = u32::try_from(self.signature.declarations.len()).ok()?;
        let declarations = shape.declarations(&mut self.signature.arena, first);
        let data_name = data.name.as_str(syntax);
        for (offset, declaration) in declarations.into_iter().enumerate() {
            let (kind, label) = if offset == 0 {
                (
                    SignatureEntryKind::GenericData {
                        declaration: SymbolHandle::from_parts(symbol.raw(), 1),
                    },
                    Box::from(data_name),
                )
            } else if offset <= case_names.len() {
                (
                    SignatureEntryKind::Encoding { data: first },
                    format!("{data_name}::{}", case_names[offset - 1]).into_boxed_str(),
                )
            } else {
                (
                    SignatureEntryKind::Encoding { data: first },
                    format!("{data_name} induction").into_boxed_str(),
                )
            };
            self.signature
                .entries
                .push(SignatureEntry { kind, name: label });
            self.signature.declarations.push(declaration);
        }
        let index = self.generics.len();
        self.generics.push(GenericFamily {
            symbol,
            first,
            shape: FamilyShape::Generic(shape),
            case_fields,
        });
        Some(index)
    }

    pub(super) fn named_data_type(
        &mut self,
        binders: &[Binder<'syntax>],
        symbol: SymbolId,
        arguments: &[TermHandle],
    ) -> Option<TermHandle> {
        let family_index = self.generic_family(symbol)?;
        if self.generics[family_index].shape.parameters() as usize != arguments.len() {
            return None;
        }
        let mut levels = Vec::with_capacity(arguments.len());
        if !arguments.is_empty() {
            let kernel_context = self.kernel_context(binders)?;
            for &arg_ty in arguments {
                let Sort::Type(level) = mathematical_kernel::infer_sort(
                    &mut self.signature.arena,
                    &kernel_context,
                    arg_ty,
                    &mut Default::default(),
                )
                .ok()?
                else {
                    return None;
                };
                levels.push(level);
            }
        }
        let first = self.generics[family_index].first;
        let former = self.signature.arena.insert(Term::Constant {
            declaration: first,
            levels,
        });
        Some(self.signature.arena.apply_arguments(former, arguments))
    }

    fn applied_sum(&self, mut ty: TermHandle) -> Option<AppliedSum> {
        let mut arguments = Vec::new();
        while let Term::Apply { function, argument } = self.signature.arena.get(ty) {
            arguments.push(argument);
            ty = function;
        }
        arguments.reverse();
        let Term::Constant {
            declaration,
            levels,
        } = self.signature.arena.get(ty)
        else {
            return None;
        };
        let (family, info) = self
            .generics
            .iter()
            .enumerate()
            .find(|(_, generic)| generic.first == declaration)?;
        if levels.len() != arguments.len() || arguments.len() != info.shape.parameters() as usize {
            return None;
        }
        Some(AppliedSum {
            family,
            symbol: info.symbol,
            first: declaration,
            arguments,
            levels,
        })
    }

    fn plain_sum(&mut self, owner: SymbolId) -> Option<(TermHandle, AppliedSum)> {
        let family = self.generic_family(owner)?;
        if self.generics[family].shape.parameters() != 0 {
            return None;
        }
        let first = self.generics[family].first;
        let ty = self.signature.arena.insert(Term::Constant {
            declaration: first,
            levels: Vec::new(),
        });
        Some((
            ty,
            AppliedSum {
                family,
                symbol: owner,
                first,
                arguments: Vec::new(),
                levels: Vec::new(),
            },
        ))
    }

    fn payload_types(
        &self,
        sum: &AppliedSum,
        subject_ty: TermHandle,
        case: usize,
    ) -> Option<Vec<TermHandle>> {
        match &self.generics[sum.family].shape {
            FamilyShape::Plain(shape) => {
                if case >= shape.cases() {
                    return None;
                }
                Some(
                    shape
                        .fields(case)
                        .iter()
                        .map(|kind| match *kind {
                            PlainField::Recursive => subject_ty,
                            PlainField::Payload(ty) => ty,
                            PlainField::Member(_) | PlainField::Function { .. } => subject_ty,
                        })
                        .collect(),
                )
            }
            FamilyShape::Generic(shape) => {
                let fields = shape.fields(case)?;
                Some(
                    fields
                        .iter()
                        .map(|kind| match *kind {
                            GenericPlainField::Recursive => subject_ty,
                            GenericPlainField::Parameter(at) => sum.arguments[at as usize],
                            GenericPlainField::Closed(ty) => ty,
                        })
                        .collect(),
                )
            }
        }
    }

    pub(super) fn named_unit_constructor(
        &mut self,
        binders: &[Binder<'syntax>],
        expected: Option<TermHandle>,
        owner: SymbolId,
        case: usize,
    ) -> Checked<TermHandle> {
        let sum = if let Some(ty) = expected {
            let normalized = self.whnf_in_context(binders, ty).unwrap_or(ty);
            self.applied_sum(normalized).ok_or_else(|| {
                Unserved::Expression("sum needs its declared generic inductive family")
                    .at_machine(self.entry)
            })?
        } else {
            self.plain_sum(owner).map(|(_, sum)| sum).ok_or_else(|| {
                Unserved::Expression("constructor needs its expected mathematical type")
                    .at_machine(self.entry)
            })?
        };
        if owner != sum.symbol {
            return Err(
                Unserved::Expression("case belongs to a different inductive family")
                    .at_machine(self.entry),
            );
        }
        let field_count = self.generics[sum.family]
            .shape
            .field_count(case)
            .ok_or_else(|| {
                Unserved::Expression("sum has no such constructor").at_machine(self.entry)
            })?;
        if field_count != 0 {
            return Err(
                Unserved::Expression("case construction must supply each payload field")
                    .at_machine(self.entry),
            );
        }
        let constructor = self.signature.arena.insert(Term::Constant {
            declaration: sum.first + 1 + case as u32,
            levels: sum.levels,
        });
        Ok(self
            .signature
            .arena
            .apply_arguments(constructor, &sum.arguments))
    }

    pub(super) fn named_constructor(
        &mut self,
        binders: &[Binder<'syntax>],
        handle: ExpressionHandle,
        literal: &TableStructLiteral,
        expected: Option<TermHandle>,
    ) -> Checked<TermHandle> {
        let symbol = self
            .context
            .resolved
            .expression_symbol(self.context.dense_index, handle)
            .ok_or_else(|| {
                Unserved::Expression("a sum value needs a case").at_machine(self.entry)
            })?;
        let Some((owner, ordinal)) = self.context.resolved.variant_owner(symbol) else {
            return self.named_record_constructor(binders, symbol, literal, expected);
        };
        let (ty, sum) = if let Some(ty) = expected {
            let normalized = self.whnf_in_context(binders, ty).unwrap_or(ty);
            let sum = self.applied_sum(normalized).ok_or_else(|| {
                Unserved::Expression("sum needs its declared generic inductive family")
                    .at_machine(self.entry)
            })?;
            (normalized, sum)
        } else {
            self.plain_sum(owner).ok_or_else(|| {
                Unserved::Expression("constructor needs its expected mathematical type")
                    .at_machine(self.entry)
            })?
        };
        if owner != sum.symbol || literal.zero_omitted_fields || literal.application_type.is_valid()
        {
            return Err(Unserved::Expression(
                "case construction has mismatched family, explicit indices, or defaults",
            )
            .at_machine(self.entry));
        }
        let case = ordinal as usize;
        let declared_fields = self.generics[sum.family]
            .case_fields
            .get(case)
            .cloned()
            .ok_or_else(|| {
                Unserved::Expression("sum has no such constructor").at_machine(self.entry)
            })?;
        let supplied = self
            .context
            .syntax
            .expressions
            .struct_fields(literal.fields);
        if supplied.len() != declared_fields.len() {
            return Err(
                Unserved::Expression("case construction must supply each payload field")
                    .at_machine(self.entry),
            );
        }
        let domains = self.payload_types(&sum, ty, case).ok_or_else(|| {
            Unserved::Expression("sum has no such constructor").at_machine(self.entry)
        })?;
        let mut arguments = sum.arguments;
        for (field_name, domain) in declared_fields.into_iter().zip(domains) {
            let source = supplied
                .iter()
                .find(|given| {
                    given.qualifier.is_none()
                        && given.name.as_str(self.context.syntax) == field_name
                })
                .ok_or_else(|| {
                    Unserved::Expression("constructor needs its declared payload fields")
                        .at_machine(self.entry)
                })?;
            arguments.push(self.term(binders, source.value, Some(domain), None)?);
        }
        let constructor = self.signature.arena.insert(Term::Constant {
            declaration: sum.first + 1 + case as u32,
            levels: sum.levels,
        });
        Ok(self
            .signature
            .arena
            .apply_arguments(constructor, &arguments))
    }

    pub(super) fn open_strict_result(
        &mut self,
        ty: TermHandle,
        boxed: TermHandle,
        scrutinee: TermHandle,
    ) -> TermHandle {
        let motive_body = shift(&mut self.signature.arena, ty, 0, 1);
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: boxed,
            body: motive_body,
        });
        let value = self.signature.arena.insert(Term::Variable(0));
        let body = self.signature.arena.insert(Term::Lambda {
            domain: ty,
            body: value,
        });
        self.signature.arena.insert(Term::BoxEliminate {
            motive,
            body,
            scrutinee,
        })
    }

    pub(super) fn checked_kernel_signature(&mut self) -> Option<mathematical_kernel::Signature> {
        match mathematical_kernel::check_signature_with_attribution(
            &mut self.signature.arena,
            &self.signature.declarations,
            &mut Default::default(),
        ) {
            Ok(signature) => Some(signature),
            Err(first_error) => {
                // Keep Stage 05's helper signature usable when an earlier unrelated
                // `let` definition in the same file has a body type error, so Stage 06
                // still checks the unmodified `self.signature.declarations` and reports
                // the exact kernel diagnostic (`TypeMismatch`, `SquashTargetNotStrict`).
                let mut probe = self.signature.declarations.clone();
                let mut failure_index = first_error.declaration;
                for _ in 0..probe.len() {
                    let slot = probe.get_mut(failure_index)?;
                    match slot.kind {
                        mathematical_kernel::DeclarationKind::Ordinary if slot.body.is_some() => {
                            slot.body = None;
                        }
                        mathematical_kernel::DeclarationKind::Ordinary
                        | mathematical_kernel::DeclarationKind::Inductive { .. }
                        | mathematical_kernel::DeclarationKind::Constructor { .. }
                        | mathematical_kernel::DeclarationKind::Recursor { .. } => return None,
                    }
                    match mathematical_kernel::check_signature_with_attribution(
                        &mut self.signature.arena,
                        &probe,
                        &mut Default::default(),
                    ) {
                        Ok(signature) => return Some(signature),
                        Err(next_error) => {
                            if next_error.declaration == failure_index {
                                return None;
                            }
                            failure_index = next_error.declaration;
                        }
                    }
                }
                None
            }
        }
    }

    pub(super) fn checked_kernel_context(
        &mut self,
        binders: &[Binder<'syntax>],
    ) -> Option<mathematical_kernel::Context> {
        let level_arity = u32::try_from(self.levels.len()).ok()?;
        let checked_signature = self.checked_kernel_signature()?;
        let mut context = mathematical_kernel::Context::with_level_arity(level_arity)
            .with_signature(checked_signature);
        for binder in binders {
            context = context.extend(binder.ty);
        }
        Some(context)
    }

    #[allow(clippy::too_many_arguments)]
    fn build_match_application(
        &mut self,
        binders: &[Binder<'syntax>],
        matched: TableMatchExpression,
        subject_capture: arena::Handle<syntax_trees::expression::MatchSubjectCapture>,
        subject: TermHandle,
        subject_ty: TermHandle,
        sum: &AppliedSum,
        result: TermHandle,
        result_sort: Sort,
        strict: bool,
        motive_result: TermHandle,
        recursive_definition: Option<SymbolId>,
        dependent_subject_pos: Option<usize>,
        reverted_positions: &[usize],
    ) -> Checked<(TermHandle, bool)> {
        let syntax = self.context.syntax;
        let expressions = &syntax.expressions;
        let case_count = self.generics[sum.family].shape.cases();
        let dependent = dependent_subject_pos.is_some();
        let (unboxed_motive_body, motive_body, motive_sort, motive_strict) =
            if let Some(subject_pos) = dependent_subject_pos {
                let n = binders.len();
                let r = reverted_positions.len();
                let mut generalized = remap_free_vars(&mut self.signature.arena, result, 0, &|v| {
                    let orig_pos = n - 1 - v as usize;
                    if orig_pos == subject_pos {
                        r as u32
                    } else if let Some(j) = reverted_positions.iter().position(|&p| p == orig_pos) {
                        (r - 1 - j) as u32
                    } else {
                        (n - 1 - orig_pos + 1 + r) as u32
                    }
                });
                for (m, &pos) in reverted_positions.iter().enumerate().rev() {
                    let domain =
                        remap_free_vars(&mut self.signature.arena, binders[pos].ty, 0, &|v| {
                            let orig_pos = pos - 1 - v as usize;
                            if orig_pos == subject_pos {
                                m as u32
                            } else if let Some(j) =
                                reverted_positions[..m].iter().position(|&p| p == orig_pos)
                            {
                                (m - 1 - j) as u32
                            } else {
                                (n - 1 - orig_pos + 1 + m) as u32
                            }
                        });
                    generalized = self.signature.arena.insert(Term::Pi {
                        domain,
                        codomain: generalized,
                    });
                }
                let (motive_sort, motive_strict) = if reverted_positions.is_empty() {
                    (result_sort.clone(), strict)
                } else {
                    let mut extended = self.kernel_context(binders).ok_or_else(|| {
                        Unserved::Expression("mathematical match context").at_machine(self.entry)
                    })?;
                    extended = extended.extend(subject_ty);
                    let inferred = mathematical_kernel::infer_sort(
                        &mut self.signature.arena,
                        &extended,
                        generalized,
                        &mut Default::default(),
                    )
                    .map_err(|_| {
                        Unserved::Expression("mathematical match needs a well-formed result type")
                            .at_machine(self.entry)
                    })?;
                    let is_strict = matches!(inferred, Sort::Strict(_));
                    (inferred, is_strict)
                };
                let body = if motive_strict {
                    self.signature.arena.insert(Term::Box { ty: generalized })
                } else {
                    generalized
                };
                (generalized, body, motive_sort, motive_strict)
            } else {
                (
                    shift(&mut self.signature.arena, result, 0, 1),
                    shift(&mut self.signature.arena, motive_result, 0, 1),
                    result_sort,
                    strict,
                )
            };
        let mut branches = vec![None; case_count];
        let mut any_arm_mentions_scrutinee = false;
        for arm in expressions.match_arms(matched.arms) {
            let [pattern] = expressions.match_patterns(arm.patterns) else {
                return Err(Unserved::Expression(
                    "mathematical match needs one constructor pattern per arm",
                )
                .at_machine(self.entry));
            };
            if arm.guard.is_valid() {
                return Err(Unserved::Expression(
                    "mathematical match needs unguarded constructor arms",
                )
                .at_machine(self.entry));
            }
            let (pattern_head, listed, has_rest) = match pattern {
                MatchPattern::Value(head) => (*head, &[][..], false),
                MatchPattern::Destructure(destructure)
                    if !destructure.application_type.is_valid()
                        && !destructure.guard.is_valid()
                        && !destructure.subject_binding.is_valid()
                        && expressions
                            .match_fields(destructure.fields)
                            .iter()
                            .all(|field| {
                                matches!(
                                    field.action,
                                    MatchFieldAction::Bind(_) | MatchFieldAction::Waive
                                )
                            }) =>
                {
                    (
                        destructure.head,
                        expressions.match_fields(destructure.fields),
                        destructure.has_rest,
                    )
                }
                _ => {
                    return Err(Unserved::Expression(
                        "mathematical match needs unguarded constructor arms",
                    )
                    .at_machine(self.entry));
                }
            };
            let case_symbol = self
                .context
                .resolved
                .expression_symbol(self.context.dense_index, pattern_head)
                .ok_or_else(|| {
                    Unserved::Expression("match pattern has no declared constructor")
                        .at_machine(self.entry)
                })?;
            let (owner, ordinal) = self
                .context
                .resolved
                .variant_owner(case_symbol)
                .ok_or_else(|| {
                    Unserved::Expression("match pattern has no declared constructor")
                        .at_machine(self.entry)
                })?;
            if owner != sum.symbol {
                return Err(
                    Unserved::Expression("case belongs to a different inductive family")
                        .at_machine(self.entry),
                );
            }
            let case = ordinal as usize;
            if case >= case_count {
                return Err(
                    Unserved::Expression("sum has no such constructor").at_machine(self.entry)
                );
            }
            if branches[case].is_some() {
                return Err(
                    Unserved::Expression("mathematical match repeats a constructor arm")
                        .at_machine(self.entry),
                );
            }
            let declared_fields = self.generics[sum.family].case_fields[case].clone();
            if listed.iter().enumerate().any(|(pos, given)| {
                let member_name = given.member.as_str(syntax);
                if member_name.is_empty() {
                    pos >= declared_fields.len()
                } else {
                    !declared_fields.contains(&member_name)
                }
            }) {
                return Err(Unserved::Expression(
                    "match binds a field outside the constructor payload",
                )
                .at_machine(self.entry));
            }
            let domains = self.payload_types(sum, subject_ty, case).ok_or_else(|| {
                Unserved::Expression("sum has no such constructor").at_machine(self.entry)
            })?;
            let saved_scope = self.scope;
            let mut under_case = binders.to_vec();
            for (field_index, (field_name, domain)) in
                declared_fields.iter().zip(domains).enumerate()
            {
                let mut selected = listed.iter().enumerate().filter(|(pos, given)| {
                    let member_name = given.member.as_str(syntax);
                    if member_name.is_empty() {
                        *pos == field_index
                    } else {
                        member_name == *field_name
                    }
                });
                let pattern_name = match (selected.next().map(|(_, g)| &g.action), selected.next())
                {
                    (Some(MatchFieldAction::Bind(ident)), None) => {
                        let text = ident.as_str(syntax);
                        (text != "_").then_some(text)
                    }
                    (Some(MatchFieldAction::Waive), None) => None,
                    (None, None) if has_rest => None,
                    _ => {
                        self.scope = saved_scope;
                        return Err(Unserved::Expression(
                            "mathematical match needs each payload field once",
                        )
                        .at_machine(self.entry));
                    }
                };
                let shifted_domain = shift(
                    &mut self.signature.arena,
                    domain,
                    0,
                    u32::try_from(field_index).map_err(|_| {
                        Unserved::Expression("mathematical match field index")
                            .at_machine(self.entry)
                    })?,
                );
                let kind = if pattern_name.is_some() {
                    BinderKind::Field {
                        capture: subject_capture,
                        pattern_head,
                        field_index: u32::try_from(field_index).map_err(|_| {
                            Unserved::Expression("mathematical match field index")
                                .at_machine(self.entry)
                        })?,
                        field_name,
                    }
                } else {
                    BinderKind::Parameter
                };
                under_case.push(Binder {
                    symbol: None,
                    pattern_name,
                    ty: shifted_domain,
                    kind,
                });
                self.bind_name(shifted_domain, pattern_name);
            }
            let recursive_fields = self.generics[sum.family].shape.recursive_fields(case);
            for field_index in recursive_fields {
                let kind = match (recursive_definition, self.signature.arena.get(subject)) {
                    (Some(definition), Term::Variable(subject_debruijn)) => {
                        BinderKind::RecursiveResult {
                            definition,
                            subject: binders.len() - 1 - subject_debruijn as usize,
                            field: binders.len() + field_index,
                            parameters: binders.len(),
                            strict: motive_strict,
                            reverted: reverted_positions.to_vec(),
                        }
                    }
                    _ => BinderKind::Parameter,
                };
                let shift_amount =
                    u32::try_from(under_case.len() - binders.len()).map_err(|_| {
                        Unserved::Expression("mathematical match hypothesis shift")
                            .at_machine(self.entry)
                    })?;
                let ih_ty = if dependent {
                    let field_index_u32 = u32::try_from(field_index).map_err(|_| {
                        Unserved::Expression("mathematical match field index")
                            .at_machine(self.entry)
                    })?;
                    let field_var = self
                        .signature
                        .arena
                        .insert(Term::Variable(shift_amount - 1 - field_index_u32));
                    let shifted_motive =
                        shift(&mut self.signature.arena, motive_body, 1, shift_amount);
                    mathematical_kernel::substitute(
                        &mut self.signature.arena,
                        shifted_motive,
                        field_var,
                    )
                } else {
                    shift(&mut self.signature.arena, motive_result, 0, shift_amount)
                };
                under_case.push(Binder {
                    symbol: None,
                    pattern_name: None,
                    ty: ih_ty,
                    kind,
                });
                self.bind_name(ih_ty, None);
            }
            let fields_and_ih_len = under_case.len() - binders.len();
            let fields_and_ih_count = u32::try_from(fields_and_ih_len).map_err(|_| {
                Unserved::Expression("mathematical match binder count").at_machine(self.entry)
            })?;
            let (spec_pi_type, arm_type) = if dependent {
                let mut ctor_args = Vec::with_capacity(sum.arguments.len() + declared_fields.len());
                for &arg in &sum.arguments {
                    ctor_args.push(shift(
                        &mut self.signature.arena,
                        arg,
                        0,
                        fields_and_ih_count,
                    ));
                }
                for field_index in 0..declared_fields.len() {
                    let field_index_u32 = u32::try_from(field_index).map_err(|_| {
                        Unserved::Expression("mathematical match field index")
                            .at_machine(self.entry)
                    })?;
                    ctor_args.push(
                        self.signature
                            .arena
                            .insert(Term::Variable(fields_and_ih_count - 1 - field_index_u32)),
                    );
                }
                let ctor_head = self.signature.arena.insert(Term::Constant {
                    declaration: sum.first + 1 + case as u32,
                    levels: sum.levels.clone(),
                });
                let ctor_term = self.signature.arena.apply_arguments(ctor_head, &ctor_args);
                let shifted_unboxed = shift(
                    &mut self.signature.arena,
                    unboxed_motive_body,
                    1,
                    fields_and_ih_count,
                );
                let spec_pi = mathematical_kernel::substitute(
                    &mut self.signature.arena,
                    shifted_unboxed,
                    ctor_term,
                );
                let mut cursor = spec_pi;
                for &orig_pos in reverted_positions {
                    let Term::Pi { domain, codomain } = self.signature.arena.get(cursor) else {
                        self.scope = saved_scope;
                        return Err(Unserved::Expression(
                            "mathematical match reverted binder mismatch",
                        )
                        .at_machine(self.entry));
                    };
                    let orig = &binders[orig_pos];
                    under_case.push(Binder {
                        symbol: orig.symbol,
                        pattern_name: orig.pattern_name,
                        ty: domain,
                        kind: BinderKind::Parameter,
                    });
                    self.bind_name(domain, orig.pattern_name);
                    cursor = codomain;
                }
                (spec_pi, cursor)
            } else {
                let shifted = shift(&mut self.signature.arena, result, 0, fields_and_ih_count);
                (shifted, shifted)
            };
            let body_result = self.term(&under_case, arm.value, Some(arm_type), None);
            self.scope = saved_scope;
            let mut body = body_result?;
            if let Some(subject_pos) = dependent_subject_pos {
                let scrutinee_idx =
                    u32::try_from(under_case.len() - 1 - subject_pos).map_err(|_| {
                        Unserved::Expression("mathematical match binder count")
                            .at_machine(self.entry)
                    })?;
                if term_mentions_var(&self.signature.arena, body, scrutinee_idx) {
                    any_arm_mentions_scrutinee = true;
                }
            }
            let reverted_start = binders.len() + fields_and_ih_len;
            for binder in under_case[reverted_start..].iter().rev() {
                body = self.signature.arena.insert(Term::Lambda {
                    domain: binder.ty,
                    body,
                });
            }
            if motive_strict {
                body = self.signature.arena.insert(Term::BoxIntro {
                    ty: spec_pi_type,
                    value: body,
                });
            }
            for binder in under_case[binders.len()..reverted_start].iter().rev() {
                body = self.signature.arena.insert(Term::Lambda {
                    domain: binder.ty,
                    body,
                });
            }
            branches[case] = Some(body);
        }
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: subject_ty,
            body: motive_body,
        });
        let mut arguments = sum.arguments.clone();
        arguments.push(motive);
        for branch in branches {
            arguments.push(branch.ok_or_else(|| {
                Unserved::Expression("mathematical match omits a constructor arm")
                    .at_machine(self.entry)
            })?);
        }
        arguments.push(subject);
        let mut eliminator_levels = sum.levels.clone();
        eliminator_levels.push(motive_sort.level());
        let eliminator = self.signature.arena.insert(Term::Constant {
            declaration: sum.first + 1 + case_count as u32,
            levels: eliminator_levels,
        });
        let application = self.signature.arena.apply_arguments(eliminator, &arguments);
        let mut lowered = if motive_strict {
            let unboxed_at_subject = if dependent {
                mathematical_kernel::substitute(
                    &mut self.signature.arena,
                    unboxed_motive_body,
                    subject,
                )
            } else {
                result
            };
            let boxed_at_subject = self.signature.arena.insert(Term::Box {
                ty: unboxed_at_subject,
            });
            self.open_strict_result(unboxed_at_subject, boxed_at_subject, application)
        } else {
            application
        };
        if !reverted_positions.is_empty() {
            let mut reverted_args = Vec::with_capacity(reverted_positions.len());
            for &orig_pos in reverted_positions {
                let db = u32::try_from(binders.len() - 1 - orig_pos).map_err(|_| {
                    Unserved::Expression("mathematical match binder count").at_machine(self.entry)
                })?;
                reverted_args.push(self.signature.arena.insert(Term::Variable(db)));
            }
            lowered = self
                .signature
                .arena
                .apply_arguments(lowered, &reverted_args);
        }
        Ok((lowered, any_arm_mentions_scrutinee))
    }

    pub(super) fn named_match(
        &mut self,
        binders: &[Binder<'syntax>],
        matched: TableMatchExpression,
        expected: Option<TermHandle>,
        recursive_definition: Option<SymbolId>,
    ) -> Checked<TermHandle> {
        let result = expected.ok_or_else(|| {
            Unserved::Expression("mathematical match needs its result type").at_machine(self.entry)
        })?;
        let syntax = self.context.syntax;
        let expressions = &syntax.expressions;
        let [subject_capture] = expressions.match_captures(matched) else {
            return Err(
                Unserved::Expression("mathematical match needs one inductive subject")
                    .at_machine(self.entry),
            );
        };
        let subject_expr = expressions.match_subject(*subject_capture).subject;
        let subject = self.term(binders, subject_expr, None, None)?;
        let kernel_context = self.kernel_context(binders).ok_or_else(|| {
            Unserved::Expression("mathematical match context").at_machine(self.entry)
        })?;
        let subject_ty = mathematical_kernel::infer_type(
            &mut self.signature.arena,
            &kernel_context,
            subject,
            &mut Default::default(),
        )
        .map_err(|_| {
            Unserved::Expression("mathematical match needs the type of its subject")
                .at_machine(self.entry)
        })?;
        let subject_ty = mathematical_kernel::weak_head_normalize(
            &mut self.signature.arena,
            kernel_context.signature(),
            subject_ty,
            &mut Default::default(),
        )
        .map_err(|_| {
            Unserved::Expression("mathematical match needs the type of its subject")
                .at_machine(self.entry)
        })?;
        let result_sort = mathematical_kernel::infer_sort(
            &mut self.signature.arena,
            &kernel_context,
            result,
            &mut Default::default(),
        )
        .map_err(|_| {
            Unserved::Expression("mathematical match needs a well-formed result type")
                .at_machine(self.entry)
        })?;
        // Data recursors return Type. Box a strict result at its own level
        // while computing the branches, then open the result for the caller.
        let strict = matches!(result_sort, Sort::Strict(_));
        let motive_result = if strict {
            self.signature.arena.insert(Term::Box { ty: result })
        } else {
            result
        };
        let sum = self.applied_sum(subject_ty).ok_or_else(|| {
            Unserved::Expression("sum needs its declared generic inductive family")
                .at_machine(self.entry)
        })?;

        let subject_var = match self.signature.arena.get(subject) {
            Term::Variable(index) => Some(index),
            _ => None,
        };
        let subject_pos = subject_var.map(|index| binders.len() - 1 - index as usize);
        let mut reverted_positions = Vec::new();
        if let Some(pos) = subject_pos {
            for (candidate, binder) in binders.iter().enumerate().skip(pos + 1) {
                let candidate_ty = binder.ty;
                let depends_on_subject = term_mentions_var(
                    &self.signature.arena,
                    candidate_ty,
                    (candidate - 1 - pos) as u32,
                );
                let depends_on_reverted = reverted_positions.iter().any(|&prev| {
                    term_mentions_var(
                        &self.signature.arena,
                        candidate_ty,
                        (candidate - 1 - prev) as u32,
                    )
                });
                if depends_on_subject || depends_on_reverted {
                    reverted_positions.push(candidate);
                }
            }
        }
        let result_depends_on_subject = subject_var
            .is_some_and(|index| term_mentions_var(&self.signature.arena, result, index));

        if let Some(pos) = subject_pos
            && (result_depends_on_subject || !reverted_positions.is_empty())
        {
            let sites_start = self.signature.argument_sources.sites.len();
            let binders_start = self.signature.argument_sources.binders.len();
            let (dependent_term, any_arm_mentions_scrutinee) = self.build_match_application(
                binders,
                matched,
                *subject_capture,
                subject,
                subject_ty,
                &sum,
                result,
                result_sort.clone(),
                strict,
                motive_result,
                recursive_definition,
                Some(pos),
                &reverted_positions,
            )?;
            if reverted_positions.is_empty()
                && any_arm_mentions_scrutinee
                && let Some(checked_context) = self.checked_kernel_context(binders)
                && mathematical_kernel::check_type(
                    &mut self.signature.arena,
                    &checked_context,
                    dependent_term,
                    result,
                    &mut Default::default(),
                )
                .is_err()
            {
                let saved_sites = self.signature.argument_sources.sites[sites_start..].to_vec();
                let saved_binders =
                    self.signature.argument_sources.binders[binders_start..].to_vec();
                self.signature.argument_sources.sites.truncate(sites_start);
                self.signature
                    .argument_sources
                    .binders
                    .truncate(binders_start);
                let (constant_term, _) = self.build_match_application(
                    binders,
                    matched,
                    *subject_capture,
                    subject,
                    subject_ty,
                    &sum,
                    result,
                    result_sort,
                    strict,
                    motive_result,
                    recursive_definition,
                    None,
                    &[],
                )?;
                if mathematical_kernel::check_type(
                    &mut self.signature.arena,
                    &checked_context,
                    constant_term,
                    result,
                    &mut Default::default(),
                )
                .is_ok()
                {
                    return Ok(constant_term);
                }
                self.signature.argument_sources.sites.truncate(sites_start);
                self.signature
                    .argument_sources
                    .binders
                    .truncate(binders_start);
                self.signature
                    .argument_sources
                    .sites
                    .extend_from_slice(&saved_sites);
                self.signature
                    .argument_sources
                    .binders
                    .extend_from_slice(&saved_binders);
            }
            return Ok(dependent_term);
        }

        let (constant_term, _) = self.build_match_application(
            binders,
            matched,
            *subject_capture,
            subject,
            subject_ty,
            &sum,
            result,
            result_sort,
            strict,
            motive_result,
            recursive_definition,
            None,
            &[],
        )?;
        Ok(constant_term)
    }

    pub(super) fn named_recursive_call(
        &mut self,
        binders: &[Binder<'syntax>],
        call: &TableCallExpression,
    ) -> Checked<TermHandle> {
        let layout_range = self.current_layout.clone();
        let (universes, mut arguments) = self
            .instantiate_layout(binders, layout_range, &call.machine_arguments)
            .ok_or_else(|| {
                Unserved::Expression("recursive mathematical call needs its static arguments")
                    .at_machine(self.entry)
            })?;
        if universes.len() != self.levels.len()
            || !universes
                .iter()
                .enumerate()
                .all(|(i, level)| *level == Level::Parameter(i as u32))
        {
            return Err(
                Unserved::Expression("recursive mathematical call changes its universes")
                    .at_machine(self.entry),
            );
        }
        for &arg in self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
        {
            arguments.push(self.term(binders, arg, None, None)?);
        }
        for (distance, binder) in binders.iter().rev().enumerate() {
            let BinderKind::RecursiveResult {
                definition,
                subject,
                field,
                parameters,
                strict,
                ref reverted,
            } = binder.kind
            else {
                continue;
            };
            if definition == self.current_definition
                && arguments.len() == parameters
                && arguments.iter().enumerate().all(|(i, argument)| {
                    if reverted.contains(&i) {
                        return true;
                    }
                    let expected_pos = if i == subject { field } else { i };
                    matches!(
                        self.signature.arena.get(*argument),
                        Term::Variable(v) if v as usize == binders.len() - 1 - expected_pos
                    )
                })
            {
                let value =
                    self.signature
                        .arena
                        .insert(Term::Variable(u32::try_from(distance).map_err(|_| {
                            Unserved::Expression("recursive mathematical call distance")
                                .at_machine(self.entry)
                        })?));
                let mut result_term = if strict {
                    let boxed = shift(
                        &mut self.signature.arena,
                        binder.ty,
                        0,
                        u32::try_from(distance + 1).map_err(|_| {
                            Unserved::Expression("recursive mathematical call shift")
                                .at_machine(self.entry)
                        })?,
                    );
                    let Term::Box { ty } = self.signature.arena.get(boxed) else {
                        return Err(Unserved::Expression(
                            "strict recursive result needs a boxed hypothesis",
                        )
                        .at_machine(self.entry));
                    };
                    self.open_strict_result(ty, boxed, value)
                } else {
                    value
                };
                if !reverted.is_empty() {
                    let extra_args: Vec<TermHandle> =
                        reverted.iter().map(|&pos| arguments[pos]).collect();
                    result_term = self
                        .signature
                        .arena
                        .apply_arguments(result_term, &extra_args);
                }
                return Ok(result_term);
            }
        }
        Err(Unserved::Expression(
            "recursive mathematical call must use a recursive field and its original parameters",
        )
        .at_machine(self.entry))
    }
}
