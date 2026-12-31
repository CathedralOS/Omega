// Checks and iota-reduces unified native inductive families, including mutually recursive blocks.
//
// One kernel mechanism handles plain recursive data, payloaded algebraic data
// types (including dependent payloads), value-indexed inductive families, and
// mutually recursive inductive blocks. A block of `M >= 1` mutual inductives
// with `K` total constructors at signature position `base` occupies `2*M + K`
// contiguous entries:
//   - `base + m` (`0 <= m < M`): inductive type former `I_m`
//   - `base + M + c` (`0 <= c < K`): constructor `C_c` (tagging its `I_m`)
//   - `base + M + K + m` (`0 <= m < M`): recursor `I_m.rec`
//
// `check_inductive_block` validates universe predicativity, uniform parameter
// consistency across all `M` formers and `K` constructors, mutual strict
// positivity of every constructor field, and structural equality with each
// kernel-computed recursor type. `reduce_recursor` performs 1-step iota
// reduction during weak-head normalization when a recursor's major premise
// reduces to a matching constructor application.
//
// Higher-level builders (`plain_data` and `indexed_data`) lower user-facing
// data shapes into these raw declaration blocks; this module only owns the
// kernel admission check, canonical recursor type synthesis, and iota rule.

use crate::KernelTerm;
use std::sync::Arc;

use super::conversion::{Budget, weak_head_normalize};
use super::signature::{Declaration, DeclarationKind, Signature, SignatureCheckError};
use super::substitution::{instantiate, instantiate_levels, shift};
use super::term::{Level, Sort, Term, TermArena, TermHandle, level_leq, levels_equal};
use super::typing::{Context, CoreError, convert_retaining, infer_sort};

#[derive(Clone, Debug)]
pub(crate) struct RecursiveFieldSpec {
    pub field_index: usize,
    /// Mutual inductive index `0 <= target_inductive < num_mutual` of `I_j`.
    pub target_inductive: usize,
    /// Binder domains `D_0, ..., D_{r-1}` for a recursive field
    /// `Π(x_0 : D_0)...Π(x_{r-1} : D_{r-1}). I_j params... idxs...`.
    /// Each `D_m` is in context `[params..., fields[0..field_index]..., x_0..x_{m-1}]`.
    pub arg_binders: Vec<TermHandle>,
    /// Index arguments `idx_0, ..., idx_{ni_j-1}` in context
    /// `[params..., fields[0..field_index]..., x_0..x_{r-1}]`.
    pub index_args: Vec<TermHandle>,
}

#[derive(Clone, Debug)]
pub(crate) struct RecursorRule {
    pub recursive_fields: Vec<RecursiveFieldSpec>,
}

#[derive(Clone, Debug)]
pub(crate) struct ConstructorInfo {
    pub inductive: u32,           // signature index of the target inductive `I_m`
    pub constructor_index: usize, // 0-based position `c` within the block's `K` constructors
    pub num_params: usize,        // uniform parameters shared by the entire block
    pub num_fields: usize,        // constructor arguments after `num_params`
}

#[derive(Clone, Debug)]
pub(crate) struct RecursorInfo {
    pub inductive: u32,    // signature index of `I_m` eliminated by this recursor
    pub block_base: u32,   // signature index of `I_0` for this mutual block
    pub num_mutual: usize, // `M`: number of mutual inductives (and motives) in the block
    pub inductive_level_arity: u32, // level parameters of `I_m`; recursor takes one extra motive level
    pub num_params: usize,          // uniform parameters preceding the motives
    pub num_indices: usize,         // indices of `I_m` preceding the major premise
    pub num_minors: usize,          // `K`: total constructors across the block
    pub rules: Arc<Vec<RecursorRule>>, // shared across all `M` recursors in the block; indexed by `constructor_index`
}

impl RecursorInfo {
    pub(crate) fn total_args(&self) -> usize {
        self.num_params + self.num_mutual + self.num_minors + self.num_indices + 1
    }
}

struct ParsedConstructor {
    target_inductive: usize,
    field_types: Vec<TermHandle>,
    recursive_fields: Vec<RecursiveFieldSpec>,
    output_indices: Vec<TermHandle>,
}

fn identity_levels(arity: u32) -> Vec<Level> {
    (0..arity).map(Level::Parameter).collect()
}

fn levels_match_identity(levels: &[Level], arity: u32) -> bool {
    levels.len() == arity as usize
        && levels
            .iter()
            .enumerate()
            .all(|(level_index, level)| levels_equal(level, &Level::Parameter(level_index as u32)))
}

fn contains_any_inductive(arena: &TermArena, root: TermHandle, base: u32, num_mutual: u32) -> bool {
    let end = base.saturating_add(num_mutual);
    let mut pending = vec![root];
    let mut seen = arena::HandleSet::new();
    while let Some(term) = pending.pop() {
        if !seen.insert(term) {
            continue;
        }
        let node = arena.node(term);
        if let KernelTerm::Constant { declaration, .. } = node {
            if declaration >= base && declaration < end {
                return true;
            }
        } else {
            pending.extend(node.subterms().iter().map(|(child, _)| child));
        }
    }
    false
}

fn unwind_app(arena: &TermArena, mut term: TermHandle) -> (TermHandle, Vec<TermHandle>) {
    let mut arguments = Vec::new();
    while let KernelTerm::Apply { function, argument } = arena.node(term) {
        arguments.push(argument.handle());
        term = function.handle();
    }
    arguments.reverse();
    (term, arguments)
}

fn check_inductive_head(
    arena: &mut TermArena,
    signature: &Signature,
    term: TermHandle,
    base: u32,
    num_mutual: u32,
    expected_target: Option<usize>,
    index_counts: &[usize],
    level_arity: u32,
    parameter_count: usize,
    depth_after_parameters: usize,
    budget: &mut Budget,
    wrong_head_error: CoreError,
) -> Result<(usize, Vec<TermHandle>), CoreError> {
    let (head, arguments) = unwind_app(arena, term);
    let KernelTerm::Constant {
        declaration,
        levels_start,
        levels_len,
    } = arena.node(head)
    else {
        return Err(wrong_head_error);
    };

    let end = base.saturating_add(num_mutual);
    if declaration < base
        || declaration >= end
        || !levels_match_identity(arena.constant_levels(levels_start, levels_len), level_arity)
    {
        return Err(wrong_head_error);
    }
    let matched_m = (declaration - base) as usize;
    if let Some(expected) = expected_target
        && matched_m != expected
    {
        return Err(wrong_head_error);
    }
    let num_indices = index_counts[matched_m];
    if arguments.len() != parameter_count + num_indices {
        return Err(wrong_head_error);
    }
    for (p, &arg) in arguments[..parameter_count].iter().enumerate() {
        let expected_var = (depth_after_parameters + (parameter_count - 1 - p)) as u32;
        let argument_whnf = weak_head_normalize(arena, signature, arg, budget)?;
        if !matches!(arena.node(argument_whnf), KernelTerm::Variable(v) if v == expected_var) {
            return Err(CoreError::InductiveParameterMismatch);
        }
    }
    let indices = arguments[parameter_count..].to_vec();
    for &index_term in &indices {
        if contains_any_inductive(arena, index_term, base, num_mutual) {
            return Err(CoreError::NonStrictlyPositiveOccurrence);
        }
    }
    Ok((matched_m, indices))
}

pub(crate) fn check_inductive_block(
    arena: &mut TermArena,
    signature: &mut Signature,
    declarations: &[Declaration],
    position: usize,
    num_mutual: u32,
    num_params: u32,
    num_constructors: u32,
    budget: &mut Budget,
) -> Result<usize, SignatureCheckError> {
    let nm = num_mutual as usize;
    let nc = num_constructors as usize;
    let Some(block_len) = nm.checked_mul(2).and_then(|two_nm| two_nm.checked_add(nc)) else {
        return Err(SignatureCheckError {
            declaration: position,
            error: CoreError::InvalidInductiveDeclaration,
        });
    };
    let Some(block_end) = position.checked_add(block_len) else {
        return Err(SignatureCheckError {
            declaration: position,
            error: CoreError::InvalidInductiveDeclaration,
        });
    };
    if nm == 0 || block_end > declarations.len() || u32::try_from(block_end).is_err() {
        return Err(SignatureCheckError {
            declaration: position,
            error: CoreError::InvalidInductiveDeclaration,
        });
    }
    let base = position as u32;
    let level_arity = declarations[position].level_arity;
    let rec_level_arity = level_arity.checked_add(1).ok_or(SignatureCheckError {
        declaration: position,
        error: CoreError::LevelOverflow,
    })?;
    let parameter_count = num_params as usize;

    // 1. Validate all `M` inductive type formers `I_0 .. I_{M-1}` in the preceding signature.
    let mut parameter_types: Vec<TermHandle> = Vec::new();
    let mut all_index_types: Vec<Vec<TermHandle>> = Vec::with_capacity(nm);
    let mut inductive_levels: Vec<Level> = Vec::with_capacity(nm);

    for mutual_index_usize in 0..nm {
        let ind_pos = position + mutual_index_usize;
        let inductive_declaration = &declarations[ind_pos];
        let expected_kind = DeclarationKind::Inductive {
            num_mutual,
            mutual_index: mutual_index_usize as u32,
            num_params,
            num_constructors,
        };
        if inductive_declaration.kind != expected_kind
            || inductive_declaration.body.is_some()
            || inductive_declaration.level_arity != level_arity
        {
            return Err(SignatureCheckError {
                declaration: ind_pos,
                error: CoreError::InvalidInductiveDeclaration,
            });
        }
        let (params_m, index_types_m, level_m) = (|| {
            let mut context =
                Context::with_level_arity(level_arity).with_signature(signature.clone());
            infer_sort(arena, &context, inductive_declaration.ty, budget)?;
            let mut binders = Vec::new();
            let mut current = inductive_declaration.ty;
            loop {
                let head = weak_head_normalize(arena, context.signature(), current, budget)?;
                match arena.node(head) {
                    KernelTerm::Pi { domain, codomain } => {
                        binders.push(domain.handle());
                        context = context.extend(domain.handle());
                        current = codomain.handle();
                    }
                    KernelTerm::Sort(
                        sort @ (crate::KernelSort::TypeConst(_)
                        | crate::KernelSort::TypeParam(_)
                        | crate::KernelSort::TypeComplex(_)),
                    ) => {
                        if binders.len() < parameter_count {
                            return Err(CoreError::InductiveParameterMismatch);
                        }
                        let level = arena.sort_of(sort).level();
                        let index_types = binders.split_off(parameter_count);
                        return Ok((binders, index_types, level));
                    }
                    KernelTerm::Sort(
                        crate::KernelSort::StrictConst(_)
                        | crate::KernelSort::StrictParam(_)
                        | crate::KernelSort::StrictComplex(_),
                    )
                    | KernelTerm::Dummy
                    | KernelTerm::Variable(_)
                    | KernelTerm::Lambda { .. }
                    | KernelTerm::Apply { .. }
                    | KernelTerm::Sigma { .. }
                    | KernelTerm::Pair { .. }
                    | KernelTerm::Fst { .. }
                    | KernelTerm::Snd { .. }
                    | KernelTerm::Two
                    | KernelTerm::TwoZero
                    | KernelTerm::TwoOne
                    | KernelTerm::CaseTwo { .. }
                    | KernelTerm::Id { .. }
                    | KernelTerm::Refl { .. }
                    | KernelTerm::IdEliminate { .. }
                    | KernelTerm::Empty
                    | KernelTerm::EmptyEliminate { .. }
                    | KernelTerm::Squash { .. }
                    | KernelTerm::SquashIntro { .. }
                    | KernelTerm::SquashEliminate { .. }
                    | KernelTerm::Box { .. }
                    | KernelTerm::BoxIntro { .. }
                    | KernelTerm::BoxEliminate { .. }
                    | KernelTerm::Constant { .. } => {
                        return Err(CoreError::InductiveSortNotRelevant);
                    }
                }
            }
        })()
        .map_err(|error| SignatureCheckError {
            declaration: ind_pos,
            error,
        })?;

        if mutual_index_usize == 0 {
            parameter_types = params_m;
        } else {
            // Verify uniform parameters match `I_0`'s parameter telescope.
            (|| {
                let mut context =
                    Context::with_level_arity(level_arity).with_signature(signature.clone());
                for (&expected_param, &actual_param) in parameter_types.iter().zip(params_m.iter())
                {
                    let parameter_sort = infer_sort(arena, &context, expected_param, budget)?;
                    let sort_term = arena.insert(Term::Sort(parameter_sort));
                    let same = convert_retaining(
                        arena,
                        &context,
                        actual_param,
                        expected_param,
                        sort_term,
                        budget,
                        &|_| false,
                    )?;
                    if !same {
                        return Err(CoreError::InductiveParameterMismatch);
                    }
                    context = context.extend(expected_param);
                }
                Ok::<_, CoreError>(())
            })()
            .map_err(|error| SignatureCheckError {
                declaration: ind_pos,
                error,
            })?;
        }
        all_index_types.push(index_types_m);
        inductive_levels.push(level_m);
    }

    let index_counts: Vec<usize> = all_index_types.iter().map(Vec::len).collect();

    // 2. Tentatively add all `M` inductives to `signature` so constructors can refer to all of them.
    for mutual_index_usize in 0..nm {
        signature.push(declarations[position + mutual_index_usize].clone());
    }

    // 3. Validate each constructor `C_0 .. C_{K-1}`.
    let mut parsed_ctors = Vec::with_capacity(nc);
    for ctor_index in 0..nc {
        let ctor_pos = position + nm + ctor_index;
        let ctor_declaration = &declarations[ctor_pos];
        let DeclarationKind::Constructor {
            inductive,
            constructor_index,
        } = ctor_declaration.kind
        else {
            return Err(SignatureCheckError {
                declaration: ctor_pos,
                error: CoreError::InvalidInductiveDeclaration,
            });
        };
        if constructor_index != ctor_index as u32
            || inductive < base
            || inductive >= base.saturating_add(num_mutual)
            || ctor_declaration.body.is_some()
            || ctor_declaration.level_arity != level_arity
        {
            return Err(SignatureCheckError {
                declaration: ctor_pos,
                error: CoreError::InvalidInductiveDeclaration,
            });
        }
        let target_m = (inductive - base) as usize;
        let target_level = &inductive_levels[target_m];

        let parsed = (|| {
            let mut context =
                Context::with_level_arity(level_arity).with_signature(signature.clone());
            infer_sort(arena, &context, ctor_declaration.ty, budget)?;

            // Check uniform parameters match `I_0`'s parameter telescope.
            let mut current = ctor_declaration.ty;
            for &expected_param in &parameter_types {
                let head = weak_head_normalize(arena, context.signature(), current, budget)?;
                let KernelTerm::Pi { domain, codomain } = arena.node(head) else {
                    return Err(CoreError::InductiveParameterMismatch);
                };
                let parameter_sort = infer_sort(arena, &context, expected_param, budget)?;
                let sort_term = arena.insert(Term::Sort(parameter_sort));
                let same = convert_retaining(
                    arena,
                    &context,
                    domain.handle(),
                    expected_param,
                    sort_term,
                    budget,
                    &|_| false,
                )?;
                if !same {
                    return Err(CoreError::InductiveParameterMismatch);
                }
                context = context.extend(expected_param);
                current = codomain.handle();
            }

            // Peel constructor fields, checking predicativity and mutual strict positivity.
            let mut field_types = Vec::new();
            let mut recursive_fields = Vec::new();
            loop {
                let head = weak_head_normalize(arena, context.signature(), current, budget)?;
                let KernelTerm::Pi { domain, codomain } = arena.node(head) else {
                    let (_, output_indices) = check_inductive_head(
                        arena,
                        context.signature(),
                        head,
                        base,
                        num_mutual,
                        Some(target_m),
                        &index_counts,
                        level_arity,
                        parameter_count,
                        field_types.len(),
                        budget,
                        CoreError::InvalidConstructorReturnType,
                    )?;
                    return Ok(ParsedConstructor {
                        target_inductive: target_m,
                        field_types,
                        recursive_fields,
                        output_indices,
                    });
                };

                // Universe predicativity check: field sort level must be <= level(I_{target_m}).
                let field_sort = infer_sort(arena, &context, domain.handle(), budget)?;
                if !level_leq(field_sort.level_ref(), target_level) {
                    return Err(CoreError::InductiveUniverseViolation);
                }

                // Mutual strict positivity check.
                let field_index = field_types.len();
                if contains_any_inductive(arena, domain.handle(), base, num_mutual) {
                    let mut arg_binders = Vec::new();
                    let mut field_ctx = context.clone();
                    let mut field_cur = domain;
                    loop {
                        let fh = weak_head_normalize(
                            arena,
                            field_ctx.signature(),
                            field_cur.handle(),
                            budget,
                        )?;
                        if let KernelTerm::Pi {
                            domain: arg_dom,
                            codomain: arg_cod,
                        } = arena.node(fh)
                        {
                            if contains_any_inductive(arena, arg_dom.handle(), base, num_mutual) {
                                return Err(CoreError::NonStrictlyPositiveOccurrence);
                            }
                            arg_binders.push(arg_dom.handle());
                            field_ctx = field_ctx.extend(arg_dom.handle());
                            field_cur = arg_cod;
                        } else {
                            let (rec_m, index_args) = check_inductive_head(
                                arena,
                                field_ctx.signature(),
                                fh,
                                base,
                                num_mutual,
                                None,
                                &index_counts,
                                level_arity,
                                parameter_count,
                                field_index + arg_binders.len(),
                                budget,
                                CoreError::NonStrictlyPositiveOccurrence,
                            )?;
                            if !level_leq(&inductive_levels[rec_m], target_level) {
                                return Err(CoreError::InductiveUniverseViolation);
                            }
                            recursive_fields.push(RecursiveFieldSpec {
                                field_index,
                                target_inductive: rec_m,
                                arg_binders,
                                index_args,
                            });
                            break;
                        }
                    }
                }

                field_types.push(domain.handle());
                context = context.extend(domain.handle());
                current = codomain.handle();
            }
        })()
        .map_err(|error| SignatureCheckError {
            declaration: ctor_pos,
            error,
        })?;
        parsed_ctors.push(parsed);
    }

    // 4. Compute canonical recursor types and verify all `M` recursor declarations.
    for mutual_index_usize in 0..nm {
        let rec_pos = position + nm + nc + mutual_index_usize;
        let rec_declaration = &declarations[rec_pos];
        if rec_declaration.kind
            != (DeclarationKind::Recursor {
                inductive: base + mutual_index_usize as u32,
            })
            || rec_declaration.body.is_some()
            || rec_declaration.level_arity != rec_level_arity
        {
            return Err(SignatureCheckError {
                declaration: rec_pos,
                error: CoreError::InvalidInductiveDeclaration,
            });
        }
        let expected_rec_type = build_recursor_type(
            arena,
            base,
            mutual_index_usize,
            level_arity,
            &parameter_types,
            &all_index_types,
            &parsed_ctors,
        );
        if !arena.structurally_equal(rec_declaration.ty, expected_rec_type) {
            return Err(SignatureCheckError {
                declaration: rec_pos,
                error: CoreError::InvalidRecursorType,
            });
        }
    }

    // 5. Register all `K` constructors and all `M` recursors into `signature`.
    let mut rules = Vec::with_capacity(nc);
    for (c, parsed) in parsed_ctors.into_iter().enumerate() {
        let ctor_index = base + num_mutual + c as u32;
        signature.push(declarations[position + nm + c].clone());
        signature.register_constructor(
            ctor_index,
            ConstructorInfo {
                inductive: base + parsed.target_inductive as u32,
                constructor_index: c,
                num_params: parameter_count,
                num_fields: parsed.field_types.len(),
            },
        );
        rules.push(RecursorRule {
            recursive_fields: parsed.recursive_fields,
        });
    }
    let shared_rules = Arc::new(rules);
    for (m, &ni) in index_counts.iter().enumerate() {
        let rec_index = base + num_mutual + num_constructors + m as u32;
        signature.push(declarations[position + nm + nc + m].clone());
        signature.register_recursor(
            rec_index,
            RecursorInfo {
                inductive: base + m as u32,
                block_base: base,
                num_mutual: nm,
                inductive_level_arity: level_arity,
                num_params: parameter_count,
                num_indices: ni,
                num_minors: nc,
                rules: Arc::clone(&shared_rules),
            },
        );
    }

    Ok(block_len)
}

fn build_recursor_type(
    arena: &mut TermArena,
    base: u32,
    target_m: usize,
    level_arity: u32,
    parameter_types: &[TermHandle],
    all_index_types: &[Vec<TermHandle>],
    ctors: &[ParsedConstructor],
) -> TermHandle {
    let nm = all_index_types.len();
    let parameter_count = parameter_types.len();
    let nc = ctors.len();
    let id_levels = identity_levels(level_arity);
    let motive_sort = arena.insert(Term::Sort(Sort::Type(Level::Parameter(level_arity))));

    // Build all `M` motive types `P_0 .. P_{M-1}`.
    // `P_m` sits under `[params..., P_0..P_{m-1}]`, so `m` extra binders sit between `params` and `P_m`'s indices.
    let mut motive_tys = Vec::with_capacity(nm);
    for (mutual_index_usize, index_types_m) in all_index_types.iter().enumerate() {
        let ni_m = index_types_m.len();
        let ind_const = arena.insert(Term::Constant {
            declaration: base + mutual_index_usize as u32,
            levels: id_levels.clone(),
        });
        let mut major_type = ind_const;
        for parameter_index in 0..parameter_count {
            let p_var = arena.insert(Term::Variable(
                (ni_m + mutual_index_usize + (parameter_count - 1 - parameter_index)) as u32,
            ));
            major_type = arena.insert(Term::Apply {
                function: major_type,
                argument: p_var,
            });
        }
        for index_position in 0..ni_m {
            let i_var = arena.insert(Term::Variable((ni_m - 1 - index_position) as u32));
            major_type = arena.insert(Term::Apply {
                function: major_type,
                argument: i_var,
            });
        }
        let mut type_term = arena.insert(Term::Pi {
            domain: major_type,
            codomain: motive_sort,
        });
        for (b, &idx_ty) in index_types_m.iter().enumerate().rev() {
            let shifted_index = shift(arena, idx_ty, b as u32, mutual_index_usize as u32);
            type_term = arena.insert(Term::Pi {
                domain: shifted_index,
                codomain: type_term,
            });
        }
        motive_tys.push(type_term);
    }

    // Build minor types `Minor_0 .. Minor_{K-1}`.
    let mut minor_tys = Vec::with_capacity(nc);
    for (c, ctor) in ctors.iter().enumerate() {
        let extra = (nm + c) as u32; // P_0..P_{M-1} + Minor_0..Minor_{c-1}
        let nf = ctor.field_types.len();
        let nr = ctor.recursive_fields.len();

        // Codomain of Minor_c: P_{target} out'_0..out'_{ni-1} (C_c p... f...)
        let motive_var = arena.insert(Term::Variable(
            (nr + nf + c + (nm - 1 - ctor.target_inductive)) as u32,
        ));
        let mut codomain = motive_var;
        for &out_idx in &ctor.output_indices {
            let shifted_p = shift(arena, out_idx, nf as u32, extra);
            let shifted_all = shift(arena, shifted_p, 0, nr as u32);
            codomain = arena.insert(Term::Apply {
                function: codomain,
                argument: shifted_all,
            });
        }
        let mut ctor_app = arena.insert(Term::Constant {
            declaration: base + (nm + c) as u32,
            levels: id_levels.clone(),
        });
        for parameter_index in 0..parameter_count {
            let p_var = arena.insert(Term::Variable(
                (nr + nf + extra as usize + (parameter_count - 1 - parameter_index)) as u32,
            ));
            ctor_app = arena.insert(Term::Apply {
                function: ctor_app,
                argument: p_var,
            });
        }
        for field_index_usize in 0..nf {
            let f_var = arena.insert(Term::Variable((nr + (nf - 1 - field_index_usize)) as u32));
            ctor_app = arena.insert(Term::Apply {
                function: ctor_app,
                argument: f_var,
            });
        }
        codomain = arena.insert(Term::Apply {
            function: codomain,
            argument: ctor_app,
        });

        // Wrap IH binders from innermost `nr - 1` down to `0`.
        let mut minor = codomain;
        for (recursive_pos, rec) in ctor.recursive_fields.iter().enumerate().rev() {
            let field_index_usize = rec.field_index;
            let binder_count = rec.arg_binders.len();
            let after_j = ((nf - field_index_usize) + recursive_pos) as u32;

            // IH codomain: P_{rec_m} idx'_0..idx'_{ni-1} (f_j x_0..x_{r-1})
            let mut induction_hypothesis = arena.insert(Term::Variable(
                (binder_count + recursive_pos + nf + c + (nm - 1 - rec.target_inductive)) as u32,
            ));
            for &idx_arg in &rec.index_args {
                let shifted_term_1 = shift(
                    arena,
                    idx_arg,
                    (binder_count + field_index_usize) as u32,
                    extra,
                );
                let shifted_term_2 = shift(arena, shifted_term_1, binder_count as u32, after_j);
                induction_hypothesis = arena.insert(Term::Apply {
                    function: induction_hypothesis,
                    argument: shifted_term_2,
                });
            }
            let mut f_app = arena.insert(Term::Variable(
                (binder_count + recursive_pos + (nf - 1 - field_index_usize)) as u32,
            ));
            for argument_index in 0..binder_count {
                let x_var =
                    arena.insert(Term::Variable((binder_count - 1 - argument_index) as u32));
                f_app = arena.insert(Term::Apply {
                    function: f_app,
                    argument: x_var,
                });
            }
            induction_hypothesis = arena.insert(Term::Apply {
                function: induction_hypothesis,
                argument: f_app,
            });
            for (argument_index, &arg_dom) in rec.arg_binders.iter().enumerate().rev() {
                let shifted_term_1 = shift(
                    arena,
                    arg_dom,
                    (argument_index + field_index_usize) as u32,
                    extra,
                );
                let shifted_term_2 = shift(arena, shifted_term_1, argument_index as u32, after_j);
                induction_hypothesis = arena.insert(Term::Pi {
                    domain: shifted_term_2,
                    codomain: induction_hypothesis,
                });
            }
            minor = arena.insert(Term::Pi {
                domain: induction_hypothesis,
                codomain: minor,
            });
        }

        // Wrap field binders `f_{nf-1}` down to `f_0`.
        for (j, &field_ty) in ctor.field_types.iter().enumerate().rev() {
            let shifted_field = shift(arena, field_ty, j as u32, extra);
            minor = arena.insert(Term::Pi {
                domain: shifted_field,
                codomain: minor,
            });
        }
        minor_tys.push(minor);
    }

    // Build tail for `I_{target_m}`:
    // Π(i_0 : I'_0)...Π(i_{ni-1} : I'_{ni-1}). Π(major : I_{target_m} p... i...). P_{target_m} i... major
    let target_index_types = &all_index_types[target_m];
    let ni = target_index_types.len();
    let m_and_minors = (nm + nc) as u32;
    let mut result = arena.insert(Term::Variable((1 + ni + nc + (nm - 1 - target_m)) as u32));
    for index_position in 0..ni {
        let i_var = arena.insert(Term::Variable((1 + (ni - 1 - index_position)) as u32));
        result = arena.insert(Term::Apply {
            function: result,
            argument: i_var,
        });
    }
    let major_var = arena.insert(Term::Variable(0));
    result = arena.insert(Term::Apply {
        function: result,
        argument: major_var,
    });

    let mut major_domain = arena.insert(Term::Constant {
        declaration: base + target_m as u32,
        levels: id_levels,
    });
    for parameter_index in 0..parameter_count {
        let p_var = arena.insert(Term::Variable(
            (ni + m_and_minors as usize + (parameter_count - 1 - parameter_index)) as u32,
        ));
        major_domain = arena.insert(Term::Apply {
            function: major_domain,
            argument: p_var,
        });
    }
    for index_position in 0..ni {
        let i_var = arena.insert(Term::Variable((ni - 1 - index_position) as u32));
        major_domain = arena.insert(Term::Apply {
            function: major_domain,
            argument: i_var,
        });
    }
    result = arena.insert(Term::Pi {
        domain: major_domain,
        codomain: result,
    });

    for (b, &idx_ty) in target_index_types.iter().enumerate().rev() {
        let shifted_index = shift(arena, idx_ty, b as u32, m_and_minors);
        result = arena.insert(Term::Pi {
            domain: shifted_index,
            codomain: result,
        });
    }

    for &minor_ty in minor_tys.iter().rev() {
        result = arena.insert(Term::Pi {
            domain: minor_ty,
            codomain: result,
        });
    }
    for &motive_ty in motive_tys.iter().rev() {
        result = arena.insert(Term::Pi {
            domain: motive_ty,
            codomain: result,
        });
    }
    for &param_ty in parameter_types.iter().rev() {
        result = arena.insert(Term::Pi {
            domain: param_ty,
            codomain: result,
        });
    }
    result
}

/// Match a weak-head normalized major premise against a constructor of `recursor.inductive`.
pub(crate) fn match_constructor(
    arena: &TermArena,
    signature: &Signature,
    recursor: &RecursorInfo,
    major_whnf: TermHandle,
) -> Option<(usize, Vec<TermHandle>)> {
    let mut head = major_whnf;
    let mut argument_count = 0usize;
    while let KernelTerm::Apply { function, .. } = arena.node(head) {
        argument_count += 1;
        head = function.handle();
    }
    let KernelTerm::Constant { declaration, .. } = arena.node(head) else {
        return None;
    };
    let cinfo = signature.get_constructor(declaration)?;
    if cinfo.inductive != recursor.inductive
        || argument_count != cinfo.num_params + cinfo.num_fields
    {
        return None;
    }
    if cinfo.num_fields == 0 {
        return Some((cinfo.constructor_index, Vec::new()));
    }
    let mut fields = Vec::with_capacity(cinfo.num_fields);
    let mut current = major_whnf;
    for _ in 0..cinfo.num_fields {
        let KernelTerm::Apply { function, argument } = arena.node(current) else {
            unreachable!("verified application spine length");
        };
        fields.push(argument.handle());
        current = function.handle();
    }
    fields.reverse();
    Some((cinfo.constructor_index, fields))
}

fn instantiate_under(
    arena: &mut TermArena,
    term: TermHandle,
    depth: usize,
    arguments: &[TermHandle],
) -> TermHandle {
    if arguments.is_empty() {
        return term;
    }
    if depth == 0 {
        return instantiate(arena, term, arguments);
    }
    let dummy = arena.insert(Term::Two);
    let mut wrapped = term;
    for _ in 0..depth {
        wrapped = arena.insert(Term::Lambda {
            domain: dummy,
            body: wrapped,
        });
    }
    let mut result = instantiate(arena, wrapped, arguments);
    for _ in 0..depth {
        let KernelTerm::Lambda { body, .. } = arena.node(result) else {
            unreachable!("instantiate preserves outer lambda binders");
        };
        result = body.handle();
    }
    result
}

/// Perform 1-step iota-reduction for
/// `I_m.rec[levels] params... motives... minors... indices... (C_k params... fields...)`.
pub(crate) fn reduce_recursor(
    arena: &mut TermArena,
    rec_levels: &[Level],
    recursor: &RecursorInfo,
    rec_prefix: Option<TermHandle>,
    rec_arguments: &[TermHandle],
    ctor_index: usize,
    ctor_fields: &[TermHandle],
) -> Result<TermHandle, CoreError> {
    let parameter_count = recursor.num_params;
    let nm = recursor.num_mutual;
    let nc = recursor.num_minors;
    let prefix_len = parameter_count + nm + nc;
    let parameters = &rec_arguments[..parameter_count];
    let minors = &rec_arguments[parameter_count + nm..prefix_len];
    let inductive_levels = &rec_levels[..recursor.inductive_level_arity as usize];
    let rule = &recursor.rules[ctor_index];

    let mut result = minors[ctor_index];
    for &field in ctor_fields {
        result = arena.insert(Term::Apply {
            function: result,
            argument: field,
        });
    }

    if rule.recursive_fields.is_empty() {
        return Ok(result);
    }

    const INLINE_MUTUAL: usize = 4;
    let mut inline_prefixes = [None; INLINE_MUTUAL];
    let mut spilled_prefixes = if nm > INLINE_MUTUAL {
        vec![None; nm]
    } else {
        Vec::new()
    };
    let target_prefixes: &mut [Option<TermHandle>] = if nm <= INLINE_MUTUAL {
        &mut inline_prefixes[..nm]
    } else {
        &mut spilled_prefixes
    };
    target_prefixes[(recursor.inductive - recursor.block_base) as usize] = rec_prefix;

    let mut subst_arguments: Vec<TermHandle> = Vec::new();
    for rec_field in &rule.recursive_fields {
        let field_index_usize = rec_field.field_index;
        let binder_count = rec_field.arg_binders.len();
        let field_val = ctor_fields[field_index_usize];
        let target_m = rec_field.target_inductive;
        let base_prefix = match target_prefixes[target_m] {
            Some(prefix) => prefix,
            None => {
                let target_rec_decl = recursor.block_base + (nm + nc + target_m) as u32;
                let mut prefix = arena.insert(Term::Constant {
                    declaration: target_rec_decl,
                    levels: rec_levels.to_vec(),
                });
                for &arg in &rec_arguments[..prefix_len] {
                    prefix = arena.insert(Term::Apply {
                        function: prefix,
                        argument: arg,
                    });
                }
                target_prefixes[target_m] = Some(prefix);
                prefix
            }
        };

        let needs_subst = !rec_field.index_args.is_empty() || !rec_field.arg_binders.is_empty();
        if needs_subst {
            subst_arguments.clear();
            subst_arguments.reserve(parameter_count + field_index_usize);
            subst_arguments.extend_from_slice(parameters);
            subst_arguments.extend_from_slice(&ctor_fields[..field_index_usize]);
        }

        let mut induction_hypothesis = if binder_count == 0 {
            base_prefix
        } else {
            shift(arena, base_prefix, 0, binder_count as u32)
        };
        for &idx_template in &rec_field.index_args {
            let leveled =
                instantiate_levels(arena, idx_template, inductive_levels).map_err(|index| {
                    CoreError::UnboundLevelParameter {
                        index,
                        arity: recursor.inductive_level_arity,
                    }
                })?;
            let instantiated_index_term =
                instantiate_under(arena, leveled, binder_count, &subst_arguments);
            induction_hypothesis = arena.insert(Term::Apply {
                function: induction_hypothesis,
                argument: instantiated_index_term,
            });
        }
        let mut child = if binder_count == 0 {
            field_val
        } else {
            shift(arena, field_val, 0, binder_count as u32)
        };
        for argument_index in 0..binder_count {
            let x_var = arena.insert(Term::Variable((binder_count - 1 - argument_index) as u32));
            child = arena.insert(Term::Apply {
                function: child,
                argument: x_var,
            });
        }
        induction_hypothesis = arena.insert(Term::Apply {
            function: induction_hypothesis,
            argument: child,
        });

        for (m, &arg_dom) in rec_field.arg_binders.iter().enumerate().rev() {
            let leveled =
                instantiate_levels(arena, arg_dom, inductive_levels).map_err(|index| {
                    CoreError::UnboundLevelParameter {
                        index,
                        arity: recursor.inductive_level_arity,
                    }
                })?;
            let dom = instantiate_under(arena, leveled, m, &subst_arguments);
            induction_hypothesis = arena.insert(Term::Lambda {
                domain: dom,
                body: induction_hypothesis,
            });
        }

        result = arena.insert(Term::Apply {
            function: result,
            argument: induction_hypothesis,
        });
    }

    Ok(result)
}

/// Build the `2 + constructor_tys.len()` signature declarations `[I, C_0, ..., C_{k-1}, I.rec]`
/// for a single inductive family placed at `base`.
pub fn declare_inductive_family(
    arena: &mut TermArena,
    base: u32,
    level_arity: u32,
    parameter_count: u32,
    inductive_type: TermHandle,
    constructor_tys: &[TermHandle],
) -> Vec<Declaration> {
    let ctors: Vec<(usize, TermHandle)> = constructor_tys.iter().map(|&ty| (0, ty)).collect();
    declare_mutual_inductive_family(
        arena,
        base,
        level_arity,
        parameter_count,
        &[inductive_type],
        &ctors,
    )
}

/// Build the `2*M + K` signature declarations
/// `[I_0, ..., I_{M-1}, C_0, ..., C_{K-1}, I_0.rec, ..., I_{M-1}.rec]`
/// for a mutually recursive inductive block placed at `base`.
/// Each entry in `constructors` is `(target_mutual_index, constructor_type)`.
/// `check_signature` still validates everything.
pub fn declare_mutual_inductive_family(
    arena: &mut TermArena,
    base: u32,
    level_arity: u32,
    num_params: u32,
    inductive_tys: &[TermHandle],
    constructors: &[(usize, TermHandle)],
) -> Vec<Declaration> {
    let nm = inductive_tys.len();
    let nc = constructors.len();
    let param_count = num_params as usize;

    let mut parameter_types = Vec::new();
    let mut all_index_types = Vec::with_capacity(nm);
    let mut split = param_count;
    for (m, &ind_ty) in inductive_tys.iter().enumerate() {
        let mut binders = Vec::new();
        let mut current = ind_ty;
        while let KernelTerm::Pi { domain, codomain } = arena.node(current) {
            binders.push(domain.handle());
            current = codomain.handle();
        }
        let split_count = param_count.min(binders.len());
        let index_types = binders.split_off(split_count);
        if m == 0 {
            split = split_count;
            parameter_types = binders;
        }
        all_index_types.push(index_types);
    }

    let mut parsed_ctors = Vec::with_capacity(nc);
    for &(target_inductive, ctor_ty) in constructors {
        let mut current = ctor_ty;
        for _ in 0..split {
            if let KernelTerm::Pi { codomain, .. } = arena.node(current) {
                current = codomain.handle();
            }
        }
        let mut field_types = Vec::new();
        let mut recursive_fields = Vec::new();
        while let KernelTerm::Pi { domain, codomain } = arena.node(current) {
            let field_index = field_types.len();
            if contains_any_inductive(arena, domain.handle(), base, nm as u32) {
                let mut arg_binders = Vec::new();
                let mut fcur = domain;
                while let KernelTerm::Pi {
                    domain: ad,
                    codomain: ac,
                } = arena.node(fcur.handle())
                {
                    arg_binders.push(ad.handle());
                    fcur = ac;
                }
                let (head, arguments) = unwind_app(arena, fcur.handle());
                let rec_m = if let KernelTerm::Constant { declaration, .. } = arena.node(head)
                    && declaration >= base
                    && declaration < base + nm as u32
                {
                    (declaration - base) as usize
                } else {
                    0
                };
                let index_args = if arguments.len() >= split {
                    arguments[split..].to_vec()
                } else {
                    Vec::new()
                };
                recursive_fields.push(RecursiveFieldSpec {
                    field_index,
                    target_inductive: rec_m,
                    arg_binders,
                    index_args,
                });
            }
            field_types.push(domain.handle());
            current = codomain.handle();
        }
        let (_, arguments) = unwind_app(arena, current);
        let output_indices = if arguments.len() >= split {
            arguments[split..].to_vec()
        } else {
            Vec::new()
        };
        parsed_ctors.push(ParsedConstructor {
            target_inductive,
            field_types,
            recursive_fields,
            output_indices,
        });
    }

    let mut declarations = Vec::with_capacity(2 * nm + nc);
    for (m, &ind_ty) in inductive_tys.iter().enumerate() {
        declarations.push(Declaration::mutual_inductive(
            level_arity,
            nm as u32,
            m as u32,
            num_params,
            nc as u32,
            ind_ty,
        ));
    }
    for (c, &(target_m, ctor_ty)) in constructors.iter().enumerate() {
        declarations.push(Declaration::constructor(
            level_arity,
            base + target_m as u32,
            c as u32,
            ctor_ty,
        ));
    }
    for mutual_index_usize in 0..nm {
        let rec_ty = build_recursor_type(
            arena,
            base,
            mutual_index_usize,
            level_arity,
            &parameter_types,
            &all_index_types,
            &parsed_ctors,
        );
        declarations.push(Declaration::recursor(
            level_arity + 1,
            base + mutual_index_usize as u32,
            rec_ty,
        ));
    }
    declarations
}
