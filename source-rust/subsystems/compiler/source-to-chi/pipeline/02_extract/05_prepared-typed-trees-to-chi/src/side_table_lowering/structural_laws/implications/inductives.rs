// Unified native inductive block declaration, constructor elaboration,
// dependent/indexed/mutual structural matches, and checked structural recursion
// for named mathematical definitions (`#30680`, `wiki/spec/proofs/mathematical_bindings.md`).

use super::*;
use mathematical_kernel::{
    TermArena, declare_mutual_inductive_family, instantiate_levels, substitute,
};
use syntax_trees::expression::{
    BinaryOperator, MatchFieldAction, MatchPattern, StaticMachineArgument, TableCallExpression,
    TableMatchExpression, TableStructLiteral,
};
use syntax_trees::item::{DataMember, DataProperties, ProofFact, TypeParameterKind};

/// One kernel binder of a constructor case, in exact kernel binder order.
#[derive(Clone)]
pub(super) enum KernelCaseField<'syntax> {
    /// An index parameter of the inductive family that is not pinned by a
    /// `self in D::Case && Identity(index, expr)` clause and therefore stays
    /// as a constructor argument (inferred from expected type at construction).
    UnpinnedIndex {
        index_pos: usize,
        ty_template: TermHandle,
    },
    /// An authored payload field of the variant, whose type may depend on
    /// uniform parameters, earlier unpinned indices, and earlier payload fields.
    Authored {
        name: &'syntax str,
        ty_template: TermHandle,
    },
    /// An extra strict proposition from `data.requires_facts` for this case.
    Constraint { ty_template: TermHandle },
}

impl<'syntax> KernelCaseField<'syntax> {
    fn ty_template(&self) -> TermHandle {
        match *self {
            Self::UnpinnedIndex { ty_template, .. }
            | Self::Authored { ty_template, .. }
            | Self::Constraint { ty_template } => ty_template,
        }
    }
}

/// One strictly positive recursive field of a constructor case.
#[derive(Clone)]
pub(super) struct CaseRecursiveField {
    /// Position in `InductiveCase::kernel_fields`.
    pub(super) kernel_field_index: usize,
    /// Target member index (`0..M`) in the owning `InductiveBlock`.
    pub(super) target_member: usize,
    /// Domain templates for higher-order strictly positive fields (`Π(x: A). I_m p... idx...`).
    /// Each `arg_binders[a]` lives under `[uniform_params..., kernel_fields[..kernel_field_index], arg_binders[..a]]`.
    pub(super) arg_binders: Vec<TermHandle>,
    /// Child index templates for `I_{target_member}`, each living under
    /// `[uniform_params..., kernel_fields[..kernel_field_index], arg_binders...]`.
    pub(super) child_indices: Vec<TermHandle>,
}

/// One constructor case of an inductive family member.
#[derive(Clone)]
pub(super) struct InductiveCase<'syntax> {
    pub(super) name: &'syntax str,
    /// Global constructor ordinal in `0..total_constructors`.
    pub(super) global_ctor_index: u32,
    pub(super) authored_fields: Vec<&'syntax str>,
    pub(super) kernel_fields: Vec<KernelCaseField<'syntax>>,
    /// Output index templates `out_0..out_{ni-1}`, each living under
    /// `[uniform_params..., kernel_fields...]`.
    pub(super) output_indices: Vec<TermHandle>,
    pub(super) recursive_fields: Vec<CaseRecursiveField>,
}

/// One member `I_m` of a unified native inductive block (`M >= 1`).
#[derive(Clone)]
pub(super) struct InductiveMember<'syntax> {
    pub(super) symbol: SymbolId,
    pub(super) decl_index: u32,
    pub(super) authored_layout: std::ops::Range<usize>,
    /// For each non-`Level` term binder produced by `authored_layout`, `true`
    /// if it is a uniform parameter of the block and `false` if it is an index.
    pub(super) authored_is_uniform: Vec<bool>,
    pub(super) num_indices: u32,
    /// Kernel index domain templates `i_0..i_{ni-1}`, each living under
    /// `[uniform_params..., i_0..i_{k-1}]`.
    pub(super) index_types: Vec<TermHandle>,
    pub(super) cases: Vec<InductiveCase<'syntax>>,
}

/// A unified native inductive block (`M >= 1` mutual members, `K` constructors, `M` recursors).
pub(super) struct InductiveBlock<'syntax> {
    pub(super) first: u32,
    pub(super) level_arity: u32,
    pub(super) uniform_param_count: u32,
    pub(super) total_constructors: u32,
    pub(super) members: Vec<InductiveMember<'syntax>>,
}

/// Tentative declaration indices registered while lowering a mutual block's constructors.
#[derive(Clone)]
pub(super) struct PendingInductiveMember {
    pub(super) symbol: SymbolId,
    pub(super) decl_index: u32,
    pub(super) authored_layout: std::ops::Range<usize>,
    pub(super) authored_is_uniform: Vec<bool>,
}

#[derive(Clone)]
pub(super) struct PendingInductiveBlock {
    pub(super) members: Vec<PendingInductiveMember>,
}

/// An active definition participating in a mutual structural recursion group.
#[derive(Clone)]
pub(super) struct ActiveMutualEntry {
    pub(super) symbol: SymbolId,
    pub(super) layout: std::ops::Range<usize>,
}

struct AppliedSum {
    block: usize,
    member: usize,
    symbol: SymbolId,
    decl_index: u32,
    uniform_args: Vec<TermHandle>,
    index_args: Vec<TermHandle>,
    levels: Vec<Level>,
}

fn level_at_most(left: &Level, right: &Level) -> bool {
    if left == right {
        return true;
    }
    match (left, right) {
        (Level::Constant(0), _) => true,
        (Level::Constant(a), Level::Constant(b)) => a <= b,
        (Level::Constant(a), Level::Successor(inner)) if *a > 0 => {
            level_at_most(&Level::Constant(a - 1), inner)
        }
        (_, Level::Successor(inner)) => level_at_most(left, inner),
        (Level::Maximum(a, b), _) => level_at_most(a, right) && level_at_most(b, right),
        (_, Level::Maximum(a, b)) => level_at_most(left, a) || level_at_most(left, b),
        _ => false,
    }
}

fn simplify_max_level(left: Level, right: Level) -> Level {
    if level_at_most(&left, &right) {
        right
    } else if level_at_most(&right, &left) {
        left
    } else {
        Level::Maximum(Box::new(left), Box::new(right))
    }
}

/// Instantiate a closed telescope template (with `levels.len()` level params and
/// `substitutions.len()` bound variables `[v_0, ..., v_{K-1}]` where `v_0` is
/// outermost de Bruijn `K-1` and `v_{K-1}` is innermost `0`) into the caller's
/// context where every entry of `substitutions` already lives.
fn instantiate_telescope(
    arena: &mut TermArena,
    template: TermHandle,
    levels: &[Level],
    substitutions: &[TermHandle],
) -> Option<TermHandle> {
    let mut current = if levels.is_empty() {
        template
    } else {
        instantiate_levels(arena, template, levels).ok()?
    };
    for (index, &value) in substitutions.iter().enumerate().rev() {
        let shifted = if index == 0 {
            value
        } else {
            shift(arena, value, 0, u32::try_from(index).ok()?)
        };
        current = substitute(arena, current, shifted);
    }
    Some(current)
}

/// Substitute `args = [a_0, ..., a_{N-1}]` (each living at `extra_len` binders
/// past the outer context) for the innermost `N` binders `[x_0, ..., x_{N-1}]`
/// of `template` (which lives under `[outer..., x_0, ..., x_{N-1}]`).
fn substitute_motive_args(
    arena: &mut TermArena,
    template: TermHandle,
    extra_len: u32,
    args: &[TermHandle],
) -> Option<TermHandle> {
    let arity = u32::try_from(args.len()).ok()?;
    let mut current = if extra_len == 0 {
        template
    } else {
        shift(arena, template, arity, extra_len)
    };
    for (index, &value) in args.iter().enumerate().rev() {
        let shifted = if index == 0 {
            value
        } else {
            shift(arena, value, 0, u32::try_from(index).ok()?)
        };
        current = substitute(arena, current, shifted);
    }
    Some(current)
}

fn remap_free_vars(
    arena: &mut TermArena,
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

const PENDING_DECL_BASE: u32 = u32::MAX - 0xFFFF;

fn remap_pending_declarations(
    arena: &mut TermArena,
    term: TermHandle,
    pending_base: u32,
    count: u32,
    actual_first: u32,
) -> TermHandle {
    match arena.get(term) {
        Term::Dummy
        | Term::Sort(_)
        | Term::Variable(_)
        | Term::Two
        | Term::TwoZero
        | Term::TwoOne
        | Term::Empty => term,
        Term::Constant {
            declaration,
            levels,
        } => {
            if declaration >= pending_base && declaration < pending_base + count {
                arena.insert(Term::Constant {
                    declaration: actual_first + (declaration - pending_base),
                    levels,
                })
            } else {
                term
            }
        }
        Term::Pi { domain, codomain } => {
            let domain =
                remap_pending_declarations(arena, domain, pending_base, count, actual_first);
            let codomain =
                remap_pending_declarations(arena, codomain, pending_base, count, actual_first);
            arena.insert(Term::Pi { domain, codomain })
        }
        Term::Lambda { domain, body } => {
            let domain =
                remap_pending_declarations(arena, domain, pending_base, count, actual_first);
            let body = remap_pending_declarations(arena, body, pending_base, count, actual_first);
            arena.insert(Term::Lambda { domain, body })
        }
        Term::Apply { function, argument } => {
            let function =
                remap_pending_declarations(arena, function, pending_base, count, actual_first);
            let argument =
                remap_pending_declarations(arena, argument, pending_base, count, actual_first);
            arena.insert(Term::Apply { function, argument })
        }
        Term::Sigma { domain, codomain } => {
            let domain =
                remap_pending_declarations(arena, domain, pending_base, count, actual_first);
            let codomain =
                remap_pending_declarations(arena, codomain, pending_base, count, actual_first);
            arena.insert(Term::Sigma { domain, codomain })
        }
        Term::Pair { first, second } => {
            let first = remap_pending_declarations(arena, first, pending_base, count, actual_first);
            let second =
                remap_pending_declarations(arena, second, pending_base, count, actual_first);
            arena.insert(Term::Pair { first, second })
        }
        Term::Fst { pair } => {
            let pair = remap_pending_declarations(arena, pair, pending_base, count, actual_first);
            arena.insert(Term::Fst { pair })
        }
        Term::Snd { pair } => {
            let pair = remap_pending_declarations(arena, pair, pending_base, count, actual_first);
            arena.insert(Term::Snd { pair })
        }
        Term::CaseTwo {
            motive,
            zero_branch,
            one_branch,
            scrutinee,
        } => {
            let motive =
                remap_pending_declarations(arena, motive, pending_base, count, actual_first);
            let zero_branch =
                remap_pending_declarations(arena, zero_branch, pending_base, count, actual_first);
            let one_branch =
                remap_pending_declarations(arena, one_branch, pending_base, count, actual_first);
            let scrutinee =
                remap_pending_declarations(arena, scrutinee, pending_base, count, actual_first);
            arena.insert(Term::CaseTwo {
                motive,
                zero_branch,
                one_branch,
                scrutinee,
            })
        }
        Term::Id { ty, left, right } => {
            let ty = remap_pending_declarations(arena, ty, pending_base, count, actual_first);
            let left = remap_pending_declarations(arena, left, pending_base, count, actual_first);
            let right = remap_pending_declarations(arena, right, pending_base, count, actual_first);
            arena.insert(Term::Id { ty, left, right })
        }
        Term::Refl { ty, value } => {
            let ty = remap_pending_declarations(arena, ty, pending_base, count, actual_first);
            let value = remap_pending_declarations(arena, value, pending_base, count, actual_first);
            arena.insert(Term::Refl { ty, value })
        }
        Term::IdEliminate {
            motive,
            base,
            endpoint,
            proof,
        } => {
            let motive =
                remap_pending_declarations(arena, motive, pending_base, count, actual_first);
            let base = remap_pending_declarations(arena, base, pending_base, count, actual_first);
            let endpoint =
                remap_pending_declarations(arena, endpoint, pending_base, count, actual_first);
            let proof = remap_pending_declarations(arena, proof, pending_base, count, actual_first);
            arena.insert(Term::IdEliminate {
                motive,
                base,
                endpoint,
                proof,
            })
        }
        Term::EmptyEliminate { ty, scrutinee } => {
            let ty = remap_pending_declarations(arena, ty, pending_base, count, actual_first);
            let scrutinee =
                remap_pending_declarations(arena, scrutinee, pending_base, count, actual_first);
            arena.insert(Term::EmptyEliminate { ty, scrutinee })
        }
        Term::Squash { ty } => {
            let ty = remap_pending_declarations(arena, ty, pending_base, count, actual_first);
            arena.insert(Term::Squash { ty })
        }
        Term::Box { ty } => {
            let ty = remap_pending_declarations(arena, ty, pending_base, count, actual_first);
            arena.insert(Term::Box { ty })
        }
        Term::SquashIntro { ty, value } => {
            let ty = remap_pending_declarations(arena, ty, pending_base, count, actual_first);
            let value = remap_pending_declarations(arena, value, pending_base, count, actual_first);
            arena.insert(Term::SquashIntro { ty, value })
        }
        Term::BoxIntro { ty, value } => {
            let ty = remap_pending_declarations(arena, ty, pending_base, count, actual_first);
            let value = remap_pending_declarations(arena, value, pending_base, count, actual_first);
            arena.insert(Term::BoxIntro { ty, value })
        }
        Term::SquashEliminate {
            proposition,
            function,
            scrutinee,
        } => {
            let proposition =
                remap_pending_declarations(arena, proposition, pending_base, count, actual_first);
            let function =
                remap_pending_declarations(arena, function, pending_base, count, actual_first);
            let scrutinee =
                remap_pending_declarations(arena, scrutinee, pending_base, count, actual_first);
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
            let motive =
                remap_pending_declarations(arena, motive, pending_base, count, actual_first);
            let body = remap_pending_declarations(arena, body, pending_base, count, actual_first);
            let scrutinee =
                remap_pending_declarations(arena, scrutinee, pending_base, count, actual_first);
            arena.insert(Term::BoxEliminate {
                motive,
                body,
                scrutinee,
            })
        }
    }
}

pub(super) fn term_mentions_var(arena: &TermArena, root: TermHandle, target: u32) -> bool {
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

fn term_mentions_decl_range(arena: &TermArena, root: TermHandle, first: u32, count: u32) -> bool {
    let end = first.saturating_add(count);
    let mut stack = vec![root];
    while let Some(handle) = stack.pop() {
        match arena.get(handle) {
            Term::Dummy
            | Term::Sort(_)
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::Empty
            | Term::Variable(_) => {}
            Term::Constant { declaration, .. } => {
                if declaration >= first && declaration < end {
                    return true;
                }
            }
            Term::Pi { domain, codomain }
            | Term::Sigma { domain, codomain }
            | Term::Lambda {
                domain,
                body: codomain,
            } => {
                stack.push(domain);
                stack.push(codomain);
            }
            Term::Apply { function, argument } => {
                stack.push(function);
                stack.push(argument);
            }
            Term::Pair { first, second } => {
                stack.push(first);
                stack.push(second);
            }
            Term::Fst { pair } | Term::Snd { pair } => stack.push(pair),
            Term::CaseTwo {
                motive,
                zero_branch,
                one_branch,
                scrutinee,
            } => {
                stack.push(motive);
                stack.push(zero_branch);
                stack.push(one_branch);
                stack.push(scrutinee);
            }
            Term::Id { ty, left, right } => {
                stack.push(ty);
                stack.push(left);
                stack.push(right);
            }
            Term::Refl { ty, value } => {
                stack.push(ty);
                stack.push(value);
            }
            Term::IdEliminate {
                motive,
                base,
                endpoint,
                proof,
            } => {
                stack.push(motive);
                stack.push(base);
                stack.push(endpoint);
                stack.push(proof);
            }
            Term::EmptyEliminate { ty, scrutinee } => {
                stack.push(ty);
                stack.push(scrutinee);
            }
            Term::Squash { ty } | Term::Box { ty } => stack.push(ty),
            Term::SquashIntro { ty, value } | Term::BoxIntro { ty, value } => {
                stack.push(ty);
                stack.push(value);
            }
            Term::SquashEliminate {
                proposition,
                function,
                scrutinee,
            } => {
                stack.push(proposition);
                stack.push(function);
                stack.push(scrutinee);
            }
            Term::BoxEliminate {
                motive,
                body,
                scrutinee,
            } => {
                stack.push(motive);
                stack.push(body);
                stack.push(scrutinee);
            }
        }
    }
    false
}

fn is_admissible_sum_data<'syntax>(
    context: &SideTableContext<'syntax>,
    symbol: SymbolId,
) -> Option<&'syntax syntax_trees::item::DataDefinition> {
    let syntax = context.syntax;
    let Item::Data(data) = syntax.items.item(context.item_for_symbol(symbol.raw())?) else {
        return None;
    };
    if data.supply_mode != language_core::DataSupplyMode::CheckedShape
        || data.generic_instance.is_some()
        || data.quotient.is_some()
        || data.access_policy.is_some()
        || !data.lifetime_parameters.is_empty()
        || data.properties.erased
    {
        return None;
    }
    let members = syntax.items.data_members(data.members);
    if members.is_empty()
        || members
            .iter()
            .any(|member| !matches!(member, DataMember::Variant(v) if v.requires_facts.is_empty()))
    {
        return None;
    }
    Some(data)
}

fn collect_sum_refs_from_type_ref(
    context: &SideTableContext<'_>,
    reference: TypeReferenceHandle,
    out: &mut Vec<SymbolId>,
) {
    if !reference.is_valid() {
        return;
    }
    let syntax = context.syntax;
    if let Some(sym) = context.resolved.type_symbol(context.dense_index, reference)
        && is_admissible_sum_data(context, sym).is_some()
        && !out.contains(&sym)
    {
        out.push(sym);
    }
    match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Generic { arguments, .. } => {
            for &arg in syntax.type_references.type_reference_handles(*arguments) {
                collect_sum_refs_from_type_ref(context, arg, out);
            }
        }
        TypeReferenceNode::StaticSelection(selection) => {
            if let Some(app) = &selection.application {
                for arg in app.arguments.iter() {
                    if arg.type_reference.is_valid() {
                        collect_sum_refs_from_type_ref(context, arg.type_reference, out);
                    }
                    if let Some(sym) = context
                        .resolved
                        .static_argument_symbol(context.dense_index, arg)
                        && is_admissible_sum_data(context, sym).is_some()
                        && !out.contains(&sym)
                    {
                        out.push(sym);
                    }
                }
            }
        }
        _ => {}
    }
}

fn collect_sum_refs_from_math_type(
    context: &SideTableContext<'_>,
    handle: MathematicalTypeHandle,
    out: &mut Vec<SymbolId>,
) {
    if !handle.is_valid() {
        return;
    }
    match context.syntax.items.mathematical_type(handle) {
        MathematicalTypeNode::Ordinary(reference) => {
            collect_sum_refs_from_type_ref(context, *reference, out);
        }
        MathematicalTypeNode::Arrow {
            domain, codomain, ..
        } => {
            collect_sum_refs_from_math_type(context, *domain, out);
            collect_sum_refs_from_math_type(context, *codomain, out);
        }
        MathematicalTypeNode::Application { callee, .. } => {
            collect_sum_refs_from_math_type(context, *callee, out);
        }
    }
}

fn direct_sum_payload_neighbors(context: &SideTableContext<'_>, symbol: SymbolId) -> Vec<SymbolId> {
    let Some(data) = is_admissible_sum_data(context, symbol) else {
        return Vec::new();
    };
    let syntax = context.syntax;
    let mut neighbors = Vec::new();
    for member in syntax.items.data_members(data.members) {
        let DataMember::Variant(variant) = member else {
            continue;
        };
        for field in syntax.items.data_payload_fields(variant.payload) {
            if let Some(math_ty) = field.mathematical_type {
                collect_sum_refs_from_math_type(context, math_ty, &mut neighbors);
            }
            if field.type_reference.is_valid() {
                collect_sum_refs_from_type_ref(context, field.type_reference, &mut neighbors);
            }
        }
    }
    neighbors
}

/// Discover the strongly connected component of mutually recursive sum `data`
/// declarations containing `root_symbol`, sorted deterministically by `SymbolId`.
fn discover_mutual_data_scc(
    context: &SideTableContext<'_>,
    root_symbol: SymbolId,
) -> Vec<SymbolId> {
    let mut reachable = vec![root_symbol];
    let mut stack = vec![root_symbol];
    while let Some(current) = stack.pop() {
        for next in direct_sum_payload_neighbors(context, current) {
            if !reachable.contains(&next) {
                reachable.push(next);
                stack.push(next);
            }
        }
    }
    // Keep only nodes that can reach `root_symbol` back.
    let mut scc = vec![root_symbol];
    for &candidate in &reachable {
        if candidate == root_symbol {
            continue;
        }
        let mut seen = vec![candidate];
        let mut dfs = vec![candidate];
        let mut reaches_root = false;
        while let Some(node) = dfs.pop() {
            for next in direct_sum_payload_neighbors(context, node) {
                if next == root_symbol {
                    reaches_root = true;
                    break;
                }
                if reachable.contains(&next) && !seen.contains(&next) {
                    seen.push(next);
                    dfs.push(next);
                }
            }
            if reaches_root {
                break;
            }
        }
        if reaches_root {
            scc.push(candidate);
        }
    }
    scc.sort_unstable();
    scc
}

fn unwrap_trivial_block(
    context: &SideTableContext<'_>,
    mut expr: ExpressionHandle,
) -> ExpressionHandle {
    let syntax = context.syntax;
    while expr.is_valid() {
        let ExpressionNode::Block(block) = syntax.expressions.expression(expr) else {
            break;
        };
        if syntax
            .statements
            .block_statements(block.statements)
            .is_empty()
            && block.tail.is_valid()
        {
            expr = block.tail;
        } else {
            break;
        }
    }
    expr
}

fn collect_disjuncts(
    context: &SideTableContext<'_>,
    expr: ExpressionHandle,
    out: &mut Vec<ExpressionHandle>,
) {
    let expr = unwrap_trivial_block(context, expr);
    if !expr.is_valid() {
        return;
    }
    if let ExpressionNode::Binary(binary) = context.syntax.expressions.expression(expr)
        && binary.operator == BinaryOperator::Or
    {
        collect_disjuncts(context, binary.left, out);
        collect_disjuncts(context, binary.right, out);
    } else {
        out.push(expr);
    }
}

fn collect_conjuncts(
    context: &SideTableContext<'_>,
    expr: ExpressionHandle,
    out: &mut Vec<ExpressionHandle>,
) {
    let expr = unwrap_trivial_block(context, expr);
    if !expr.is_valid() {
        return;
    }
    if let ExpressionNode::Binary(binary) = context.syntax.expressions.expression(expr)
        && binary.operator == BinaryOperator::And
    {
        collect_conjuncts(context, binary.left, out);
        collect_conjuncts(context, binary.right, out);
    } else {
        out.push(expr);
    }
}

/// Extract per-case conjunct lists from a sum `data`'s `requires_facts`.
/// Returns `Ok(None)` when `data.requires_facts` is empty, `Ok(Some(per_case))`
/// when every case has a unique `self in D::Case` disjunct, or `Err(())` when
/// malformed (failing closed).
fn parse_sum_requires(
    context: &SideTableContext<'_>,
    data: &syntax_trees::item::DataDefinition,
    case_names: &[&str],
) -> Result<Option<Vec<Vec<ExpressionHandle>>>, ()> {
    let syntax = context.syntax;
    let facts = syntax.items.proof_facts(data.requires_facts);
    if facts.is_empty() {
        return Ok(None);
    }
    let data_name = data.name.as_str(syntax);
    let mut per_case: Vec<Option<Vec<ExpressionHandle>>> = vec![None; case_names.len()];
    let mut saw_any = false;
    for fact in facts {
        let ProofFact::Expression(root_expr) = fact else {
            return Err(());
        };
        let mut disjuncts = Vec::new();
        collect_disjuncts(context, *root_expr, &mut disjuncts);
        for disjunct in disjuncts {
            saw_any = true;
            let mut conjuncts = Vec::new();
            collect_conjuncts(context, disjunct, &mut conjuncts);
            let mut matched_case: Option<usize> = None;
            let mut remaining = Vec::new();
            for conjunct in conjuncts {
                let conjunct = unwrap_trivial_block(context, conjunct);
                if let ExpressionNode::Membership(membership_handle) =
                    syntax.expressions.expression(conjunct)
                {
                    let membership = syntax.expressions.membership(*membership_handle);
                    let value_expr = unwrap_trivial_block(context, membership.value);
                    let is_self = matches!(
                        syntax.expressions.expression(value_expr),
                        ExpressionNode::Name { members, application: None }
                            if syntax
                                .expressions
                                .identifier_path_members(*members)
                                .last()
                                .is_some_and(|ident| ident.as_str(syntax) == "self")
                    );
                    if !is_self {
                        return Err(());
                    }
                    let path = syntax
                        .expressions
                        .identifier_path_members(membership.domain);
                    let Some(case_ident) = path.last() else {
                        return Err(());
                    };
                    if path.len() >= 2 && path[path.len() - 2].as_str(syntax) != data_name {
                        return Err(());
                    }
                    let case_name = case_ident.as_str(syntax);
                    let case_idx = case_names
                        .iter()
                        .position(|&candidate| candidate == case_name)
                        .ok_or(())?;
                    if matched_case.is_some() {
                        return Err(());
                    }
                    matched_case = Some(case_idx);
                } else {
                    remaining.push(conjunct);
                }
            }
            let case_idx = matched_case.ok_or(())?;
            if per_case[case_idx].is_some() {
                return Err(());
            }
            per_case[case_idx] = Some(remaining);
        }
    }
    if !saw_any {
        return Ok(None);
    }
    let collected: Vec<Vec<ExpressionHandle>> =
        per_case.into_iter().collect::<Option<Vec<_>>>().ok_or(())?;
    Ok(Some(collected))
}

fn expression_mentions_symbol(
    context: &SideTableContext<'_>,
    expr: ExpressionHandle,
    target_symbol: SymbolId,
    target_name: &str,
) -> bool {
    if !expr.is_valid() {
        return false;
    }
    let syntax = context.syntax;
    let expressions = &syntax.expressions;
    if context
        .resolved
        .expression_symbol(context.dense_index, expr)
        == Some(target_symbol)
    {
        return true;
    }
    match expressions.expression(expr) {
        ExpressionNode::Name {
            members,
            application,
        } => {
            let path = expressions.identifier_path_members(*members);
            if path.len() == 1 && path[0].as_str(syntax) == target_name {
                return true;
            }
            if let Some(app) = application {
                for arg in app.arguments.iter() {
                    if arg.type_reference.is_valid()
                        && type_ref_mentions_symbol(
                            context,
                            arg.type_reference,
                            target_symbol,
                            target_name,
                        )
                    {
                        return true;
                    }
                    if context
                        .resolved
                        .static_argument_symbol(context.dense_index, arg)
                        == Some(target_symbol)
                    {
                        return true;
                    }
                }
            }
            false
        }
        ExpressionNode::Call(_) => {
            let call = expressions.call(expr);
            (call.callee.is_valid()
                && expression_mentions_symbol(context, call.callee, target_symbol, target_name))
                || expressions
                    .expression_handles(call.arguments)
                    .iter()
                    .any(|&arg| {
                        expression_mentions_symbol(context, arg, target_symbol, target_name)
                    })
        }
        ExpressionNode::Binary(binary) => {
            expression_mentions_symbol(context, binary.left, target_symbol, target_name)
                || expression_mentions_symbol(context, binary.right, target_symbol, target_name)
        }
        ExpressionNode::StructLiteral(lit_handle) => expressions
            .struct_fields(expressions.struct_literal(*lit_handle).fields)
            .iter()
            .any(|field| {
                expression_mentions_symbol(context, field.value, target_symbol, target_name)
            }),
        ExpressionNode::Member(member_handle) => expression_mentions_symbol(
            context,
            expressions.member(*member_handle).receiver,
            target_symbol,
            target_name,
        ),
        ExpressionNode::Block(block) => {
            block.tail.is_valid()
                && expression_mentions_symbol(context, block.tail, target_symbol, target_name)
        }
        ExpressionNode::Cast(cast_handle) => {
            let cast = expressions.cast(*cast_handle);
            expression_mentions_symbol(context, cast.value, target_symbol, target_name)
        }
        ExpressionNode::TypeExpression(type_ref) => {
            type_ref_mentions_symbol(context, *type_ref, target_symbol, target_name)
        }
        _ => false,
    }
}

fn type_ref_mentions_symbol(
    context: &SideTableContext<'_>,
    reference: TypeReferenceHandle,
    target_symbol: SymbolId,
    target_name: &str,
) -> bool {
    if !reference.is_valid() {
        return false;
    }
    let syntax = context.syntax;
    if context.resolved.type_symbol(context.dense_index, reference) == Some(target_symbol) {
        return true;
    }
    match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Named(ident) => ident.as_str(syntax) == target_name,
        TypeReferenceNode::ConstExpression(expr) => {
            expression_mentions_symbol(context, *expr, target_symbol, target_name)
        }
        TypeReferenceNode::Generic { arguments, .. } => syntax
            .type_references
            .type_reference_handles(*arguments)
            .iter()
            .any(|&arg| type_ref_mentions_symbol(context, arg, target_symbol, target_name)),
        TypeReferenceNode::StaticSelection(selection) => {
            selection.application.as_ref().is_some_and(|app| {
                app.arguments.iter().any(|arg| {
                    (arg.type_reference.is_valid()
                        && type_ref_mentions_symbol(
                            context,
                            arg.type_reference,
                            target_symbol,
                            target_name,
                        ))
                        || context
                            .resolved
                            .static_argument_symbol(context.dense_index, arg)
                            == Some(target_symbol)
                })
            })
        }
        _ => false,
    }
}

fn expression_is_param(
    context: &SideTableContext<'_>,
    expr: ExpressionHandle,
    param_symbol: SymbolId,
    param_name: &str,
) -> bool {
    let expr = unwrap_trivial_block(context, expr);
    let syntax = context.syntax;
    let ExpressionNode::Name {
        members,
        application: None,
    } = syntax.expressions.expression(expr)
    else {
        return false;
    };
    let [ident] = syntax.expressions.identifier_path_members(*members) else {
        return false;
    };
    context
        .resolved
        .expression_symbol(context.dense_index, expr)
        == Some(param_symbol)
        || ident.as_str(syntax) == param_name
}

/// Recognize `|proof|::Identity::<Carrier>(lhs, rhs)` and return `(lhs, rhs)` if it pins one of `indices`.
fn extract_identity_endpoints(
    context: &SideTableContext<'_>,
    expr: ExpressionHandle,
) -> Option<(ExpressionHandle, ExpressionHandle)> {
    let expr = unwrap_trivial_block(context, expr);
    let expressions = &context.syntax.expressions;
    let ExpressionNode::Call(_) = expressions.expression(expr) else {
        return None;
    };
    let call = expressions.call(expr);
    if !call.callee.is_valid() || call.receiver.is_valid() || call.is_runtime_invoke {
        return None;
    }
    let callee_sym = context
        .resolved
        .expression_symbol(context.dense_index, call.callee)?;
    if context.resolved.intrinsic(callee_sym.raw()) != Some(IntrinsicDeclaration::Identity) {
        return None;
    }
    let [lhs, rhs] = expressions.expression_handles(call.arguments) else {
        return None;
    };
    Some((*lhs, *rhs))
}

fn check_recursive_param_uniformity_in_type_ref(
    context: &SideTableContext<'_>,
    reference: TypeReferenceHandle,
    block_symbols: &[SymbolId],
    param_symbols: &[SymbolId],
    param_names: &[&str],
    is_non_uniform: &mut [bool],
) {
    if !reference.is_valid() {
        return;
    }
    let syntax = context.syntax;
    match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Generic { arguments, .. } => {
            let arg_handles = syntax.type_references.type_reference_handles(*arguments);
            if let Some(sym) = context.resolved.type_symbol(context.dense_index, reference)
                && block_symbols.contains(&sym)
            {
                // Skip leading omitted level parameters if fewer arguments were written.
                let offset = param_symbols.len().saturating_sub(arg_handles.len());
                for (arg_idx, &arg_ref) in arg_handles.iter().enumerate() {
                    let param_idx = offset + arg_idx;
                    if param_idx >= is_non_uniform.len() {
                        break;
                    }
                    let same_param = matches!(
                        syntax.type_references.type_reference(arg_ref),
                        TypeReferenceNode::Named(ident)
                            if context
                                .resolved
                                .type_symbol(context.dense_index, arg_ref)
                                == Some(param_symbols[param_idx])
                                || ident.as_str(syntax) == param_names[param_idx]
                    );
                    if !same_param {
                        is_non_uniform[param_idx] = true;
                    }
                }
            }
            for &arg in arg_handles {
                check_recursive_param_uniformity_in_type_ref(
                    context,
                    arg,
                    block_symbols,
                    param_symbols,
                    param_names,
                    is_non_uniform,
                );
            }
        }
        TypeReferenceNode::StaticSelection(selection) => {
            if let Some(app) = &selection.application {
                if let Some(sym) = context.resolved.type_symbol(context.dense_index, reference)
                    && block_symbols.contains(&sym)
                {
                    let offset = param_symbols.len().saturating_sub(app.arguments.len());
                    for (arg_idx, arg) in app.arguments.iter().enumerate() {
                        let param_idx = offset + arg_idx;
                        if param_idx >= is_non_uniform.len() {
                            break;
                        }
                        let same_param = if arg.type_reference.is_valid() {
                            matches!(
                                syntax.type_references.type_reference(arg.type_reference),
                                TypeReferenceNode::Named(ident)
                                    if context
                                        .resolved
                                        .type_symbol(context.dense_index, arg.type_reference)
                                        == Some(param_symbols[param_idx])
                                        || ident.as_str(syntax) == param_names[param_idx]
                            )
                        } else {
                            context
                                .resolved
                                .static_argument_symbol(context.dense_index, arg)
                                == Some(param_symbols[param_idx])
                                || (arg.path.len() == 1
                                    && arg.path[0].as_str(syntax) == param_names[param_idx])
                        };
                        if !same_param {
                            is_non_uniform[param_idx] = true;
                        }
                    }
                }
                for arg in app.arguments.iter() {
                    if arg.type_reference.is_valid() {
                        check_recursive_param_uniformity_in_type_ref(
                            context,
                            arg.type_reference,
                            block_symbols,
                            param_symbols,
                            param_names,
                            is_non_uniform,
                        );
                    }
                }
            }
        }
        _ => {}
    }
}

fn check_recursive_param_uniformity_in_math_type(
    context: &SideTableContext<'_>,
    handle: MathematicalTypeHandle,
    block_symbols: &[SymbolId],
    param_symbols: &[SymbolId],
    param_names: &[&str],
    is_non_uniform: &mut [bool],
) {
    if !handle.is_valid() {
        return;
    }
    match context.syntax.items.mathematical_type(handle) {
        MathematicalTypeNode::Ordinary(reference) => {
            check_recursive_param_uniformity_in_type_ref(
                context,
                *reference,
                block_symbols,
                param_symbols,
                param_names,
                is_non_uniform,
            );
        }
        MathematicalTypeNode::Arrow {
            domain, codomain, ..
        } => {
            check_recursive_param_uniformity_in_math_type(
                context,
                *domain,
                block_symbols,
                param_symbols,
                param_names,
                is_non_uniform,
            );
            check_recursive_param_uniformity_in_math_type(
                context,
                *codomain,
                block_symbols,
                param_symbols,
                param_names,
                is_non_uniform,
            );
        }
        MathematicalTypeNode::Application { callee, .. } => {
            check_recursive_param_uniformity_in_math_type(
                context,
                *callee,
                block_symbols,
                param_symbols,
                param_names,
                is_non_uniform,
            );
        }
    }
}

/// Partition authored term arguments into `(uniform_args, index_args)` according
/// to `authored_is_uniform` so kernel formers receive uniform parameters first
/// and indices second regardless of source header order.
fn partition_uniform_and_index_args(
    authored_is_uniform: &[bool],
    term_args: &[TermHandle],
) -> Option<(Vec<TermHandle>, Vec<TermHandle>)> {
    if authored_is_uniform.len() != term_args.len() {
        return None;
    }
    let mut uniform = Vec::new();
    let mut indices = Vec::new();
    for (&is_uniform, &arg) in authored_is_uniform.iter().zip(term_args) {
        if is_uniform {
            uniform.push(arg);
        } else {
            indices.push(arg);
        }
    }
    Some((uniform, indices))
}

impl<'syntax> Reader<'_, 'syntax> {
    fn find_block_member(&self, symbol: SymbolId) -> Option<(usize, usize)> {
        for (block_idx, block) in self.blocks.iter().enumerate() {
            if let Some(member_idx) = block.members.iter().position(|m| m.symbol == symbol) {
                return Some((block_idx, member_idx));
            }
        }
        None
    }

    fn ensure_inductive_block(&mut self, symbol: SymbolId) -> Option<(usize, usize)> {
        if let Some(found) = self.find_block_member(symbol) {
            return Some(found);
        }
        let _ = is_admissible_sum_data(self.context, symbol)?;

        // Save the enclosing mathematical definition's level/binder context while
        // lowering the inductive block's own closed telescope.
        let saved_levels = std::mem::take(self.levels);
        let saved_sort_binders = std::mem::take(self.sort_binders);
        let saved_scope = self.scope.take();
        let saved_pending = self.pending_block.take();
        let saved_layouts_len = self.layouts.len();
        let saved_decls_len = self.signature.declarations.len();
        let saved_entries_len = self.signature.entries.len();

        let result = self.build_inductive_block(symbol);

        *self.levels = saved_levels;
        *self.sort_binders = saved_sort_binders;
        self.scope = saved_scope;
        *self.pending_block = saved_pending;
        if result.is_none() {
            self.layouts.truncate(saved_layouts_len);
            self.signature.declarations.truncate(saved_decls_len);
            self.signature.entries.truncate(saved_entries_len);
        }
        result
    }

    fn build_inductive_block(&mut self, root_symbol: SymbolId) -> Option<(usize, usize)> {
        let context = self.context;
        let syntax = context.syntax;
        let scc = discover_mutual_data_scc(context, root_symbol);
        let num_mutual = scc.len();
        if num_mutual == 0 {
            return None;
        }

        // Fast-path reuse if a 0-parameter single/mutual Data entry was already
        // declared in `self.signature.entries` (e.g. by a prior proof-machine pass).
        if let Some((existing_pos, existing_shape)) =
            self.find_existing_plain_data_entry(root_symbol)
            && num_mutual == existing_shape.members() as usize
        {
            let first = existing_pos.checked_sub(existing_shape.member())?;
            let mut members = Vec::with_capacity(num_mutual);
            let mut global_ctor: u32 = 0;
            for member_idx in 0..num_mutual {
                let member_decl = first + member_idx as u32;
                let member_sym = match &self.signature.entries.get(member_decl as usize)?.kind {
                    SignatureEntryKind::Data { declaration, .. } => {
                        SymbolId::new(declaration.arena_index())?
                    }
                    _ => return None,
                };
                let data = is_admissible_sum_data(context, member_sym)?;
                let member_shape = existing_shape.at_member(member_idx as u32)?;
                let mut cases = Vec::with_capacity(member_shape.cases());
                for (case_idx, member) in syntax.items.data_members(data.members).iter().enumerate()
                {
                    let DataMember::Variant(variant) = member else {
                        return None;
                    };
                    let payload = syntax.items.data_payload_fields(variant.payload);
                    let field_types =
                        member_shape.field_types(&mut self.signature.arena, member_decl, case_idx);
                    let mut authored_fields = Vec::with_capacity(payload.len());
                    let mut kernel_fields = Vec::with_capacity(payload.len());
                    let mut recursive_fields = Vec::new();
                    for (field_idx, (field, &field_ty)) in
                        payload.iter().zip(field_types.iter()).enumerate()
                    {
                        let name = field.name.as_str(syntax);
                        authored_fields.push(name);
                        kernel_fields.push(KernelCaseField::Authored {
                            name,
                            ty_template: field_ty,
                        });
                        match member_shape.fields(case_idx)[field_idx] {
                            PlainField::Recursive => {
                                recursive_fields.push(CaseRecursiveField {
                                    kernel_field_index: field_idx,
                                    target_member: member_idx,
                                    arg_binders: Vec::new(),
                                    child_indices: Vec::new(),
                                });
                            }
                            PlainField::Member(target) => {
                                recursive_fields.push(CaseRecursiveField {
                                    kernel_field_index: field_idx,
                                    target_member: target as usize,
                                    arg_binders: Vec::new(),
                                    child_indices: Vec::new(),
                                });
                            }
                            PlainField::Function { argument, member } => {
                                recursive_fields.push(CaseRecursiveField {
                                    kernel_field_index: field_idx,
                                    target_member: member as usize,
                                    arg_binders: vec![argument],
                                    child_indices: Vec::new(),
                                });
                            }
                            PlainField::Payload(_) => {}
                        }
                    }
                    cases.push(InductiveCase {
                        name: variant.name.as_str(syntax),
                        global_ctor_index: global_ctor,
                        authored_fields,
                        kernel_fields,
                        output_indices: Vec::new(),
                        recursive_fields,
                    });
                    global_ctor += 1;
                }
                let empty_layout = self.layouts.len()..self.layouts.len();
                members.push(InductiveMember {
                    symbol: member_sym,
                    decl_index: member_decl,
                    authored_layout: empty_layout,
                    authored_is_uniform: Vec::new(),
                    num_indices: 0,
                    index_types: Vec::new(),
                    cases,
                });
            }
            let block_idx = self.blocks.len();
            self.blocks.push(InductiveBlock {
                first,
                level_arity: 0,
                uniform_param_count: 0,
                total_constructors: global_ctor,
                members,
            });
            let member_pos = self.blocks[block_idx]
                .members
                .iter()
                .position(|m| m.symbol == root_symbol)?;
            return Some((block_idx, member_pos));
        }

        // Gather all `DataDefinition`s in the SCC.
        let mut scc_defs: Vec<(SymbolId, &'syntax syntax_trees::item::DataDefinition)> =
            Vec::with_capacity(num_mutual);
        for &sym in &scc {
            let data = is_admissible_sum_data(context, sym)?;
            scc_defs.push((sym, data));
        }

        // Step 1: Lower each member's authored parameters, classifying uniform parameters
        // vs indices. Uniform parameters are shared across the entire block and precede
        // per-member indices in the kernel signature.
        struct PreparedParam<'syntax> {
            symbol: SymbolId,
            name: &'syntax str,
            domain: TermHandle,
            is_uniform: bool,
        }
        struct PreparedMember<'syntax> {
            symbol: SymbolId,
            data: &'syntax syntax_trees::item::DataDefinition,
            authored_layout: std::ops::Range<usize>,
            authored_is_uniform: Vec<bool>,
            uniform_params: Vec<PreparedParam<'syntax>>,
            index_params: Vec<PreparedParam<'syntax>>,
            index_sort_levels: Vec<Level>,
            case_names: Vec<&'syntax str>,
            case_requires: Option<Vec<Vec<ExpressionHandle>>>,
        }

        let mut prepared_members: Vec<PreparedMember<'syntax>> = Vec::with_capacity(num_mutual);
        let mut block_level_arity: Option<u32> = None;
        let mut shared_uniform_params: Vec<PreparedParam<'syntax>> = Vec::new();

        for (member_idx, &(member_sym, data)) in scc_defs.iter().enumerate() {
            let type_parameters = syntax.items.type_parameters(data.type_parameters);
            let mut param_symbols: Vec<SymbolId> = Vec::with_capacity(type_parameters.len());
            let mut param_names: Vec<&'syntax str> = Vec::with_capacity(type_parameters.len());
            for parameter in type_parameters {
                if parameter.bounds != DataProperties::default() {
                    return None;
                }
                let sym = context
                    .resolved
                    .parameter_symbol(parameter.name.source_span())?;
                param_symbols.push(sym);
                param_names.push(parameter.name.as_str(syntax));
            }

            // Detect which parameters are varied in recursive occurrences or mentioned in `requires_facts`.
            let mut is_non_uniform = vec![false; type_parameters.len()];
            for member in syntax.items.data_members(data.members) {
                let DataMember::Variant(variant) = member else {
                    return None;
                };
                for field in syntax.items.data_payload_fields(variant.payload) {
                    if let Some(math_ty) = field.mathematical_type {
                        check_recursive_param_uniformity_in_math_type(
                            context,
                            math_ty,
                            &scc,
                            &param_symbols,
                            &param_names,
                            &mut is_non_uniform,
                        );
                    }
                    if field.type_reference.is_valid() {
                        check_recursive_param_uniformity_in_type_ref(
                            context,
                            field.type_reference,
                            &scc,
                            &param_symbols,
                            &param_names,
                            &mut is_non_uniform,
                        );
                    }
                }
            }
            for fact in syntax.items.proof_facts(data.requires_facts) {
                if let ProofFact::Expression(expr) = fact {
                    for (p_idx, (&p_sym, &p_name)) in
                        param_symbols.iter().zip(param_names.iter()).enumerate()
                    {
                        if expression_mentions_symbol(context, *expr, p_sym, p_name) {
                            is_non_uniform[p_idx] = true;
                        }
                    }
                }
            }

            // For non-first mutual members, reuse the block's level parameters (do not duplicate `self.levels`).
            let saved_levels_for_member = if member_idx > 0 {
                let prev = self.levels.clone();
                self.levels.clear();
                self.sort_binders.clear();
                Some(prev)
            } else {
                None
            };

            let layout_start = self.layouts.len();
            let mut raw_binders: Vec<Binder<'syntax>> = Vec::new();
            let mut raw_term_params: Vec<(SymbolId, &'syntax str, TermHandle, bool)> = Vec::new();

            for (p_idx, parameter) in type_parameters.iter().enumerate() {
                let param_sym = param_symbols[p_idx];
                let param_name = param_names[p_idx];
                match &parameter.kind {
                    TypeParameterKind::Type => {
                        let level_index = u32::try_from(self.levels.len()).ok()?;
                        self.levels.push(param_sym);
                        let sort = Sort::Type(Level::Parameter(level_index));
                        self.sort_binders.push((param_sym, sort.level()));
                        let sort_term = self.signature.arena.insert(Term::Sort(sort));
                        raw_binders.push(Binder {
                            symbol: Some(param_sym),
                            pattern_name: Some(param_name),
                            ty: sort_term,
                            kind: BinderKind::Parameter,
                        });
                        self.layouts.push(Parameter::ImplicitTypeLevel);
                        raw_term_params.push((
                            param_sym,
                            param_name,
                            sort_term,
                            !is_non_uniform[p_idx],
                        ));
                    }
                    TypeParameterKind::Value { type_reference } => {
                        let domain_sym = context
                            .resolved
                            .type_symbol(context.dense_index, *type_reference);
                        match domain_sym.and_then(|sym| context.resolved.intrinsic(sym.raw())) {
                            Some(IntrinsicDeclaration::UniverseLevel) => {
                                self.levels.push(param_sym);
                                self.layouts.push(Parameter::Level);
                            }
                            Some(
                                intrinsic @ (IntrinsicDeclaration::TypeWitness
                                | IntrinsicDeclaration::Strict),
                            ) => {
                                let sort = self.sort(*type_reference, intrinsic)?;
                                let level_index = match sort.level_ref() {
                                    Level::Parameter(index) => Some(*index),
                                    _ => None,
                                };
                                self.sort_binders.push((param_sym, sort.level()));
                                let sort_term = self.signature.arena.insert(Term::Sort(sort));
                                raw_binders.push(Binder {
                                    symbol: Some(param_sym),
                                    pattern_name: Some(param_name),
                                    ty: sort_term,
                                    kind: BinderKind::Parameter,
                                });
                                self.layouts.push(Parameter::SortBinder(level_index));
                                raw_term_params.push((
                                    param_sym,
                                    param_name,
                                    sort_term,
                                    !is_non_uniform[p_idx],
                                ));
                            }
                            _ => {
                                let ty = self.reference_ty(&raw_binders, *type_reference)?;
                                raw_binders.push(Binder {
                                    symbol: Some(param_sym),
                                    pattern_name: Some(param_name),
                                    ty,
                                    kind: BinderKind::Parameter,
                                });
                                self.layouts.push(Parameter::TermBinder);
                                // A value parameter whose domain depends on an earlier non-uniform
                                // parameter must itself be an index.
                                let depends_on_index = raw_term_params.iter().enumerate().any(
                                    |(prev_i, (_, _, _, prev_uniform))| {
                                        !prev_uniform
                                            && term_mentions_var(
                                                &self.signature.arena,
                                                ty,
                                                (raw_term_params.len() - 1 - prev_i) as u32,
                                            )
                                    },
                                );
                                let is_uniform = !is_non_uniform[p_idx] && !depends_on_index;
                                raw_term_params.push((param_sym, param_name, ty, is_uniform));
                            }
                        }
                    }
                    TypeParameterKind::Proposition {
                        contract: Some(prop_sig),
                    } => {
                        let prop_ty = self.proposition_signature_ty(&mut raw_binders, prop_sig)?;
                        raw_binders.push(Binder {
                            symbol: Some(param_sym),
                            pattern_name: Some(param_name),
                            ty: prop_ty,
                            kind: BinderKind::Parameter,
                        });
                        self.layouts.push(Parameter::TermBinder);
                        let depends_on_index = raw_term_params.iter().enumerate().any(
                            |(prev_i, (_, _, _, prev_uniform))| {
                                !prev_uniform
                                    && term_mentions_var(
                                        &self.signature.arena,
                                        prop_ty,
                                        (raw_term_params.len() - 1 - prev_i) as u32,
                                    )
                            },
                        );
                        let is_uniform = !is_non_uniform[p_idx] && !depends_on_index;
                        raw_term_params.push((param_sym, param_name, prop_ty, is_uniform));
                    }
                    TypeParameterKind::Implementation
                    | TypeParameterKind::Const { .. }
                    | TypeParameterKind::Proof { .. }
                    | TypeParameterKind::Machine { .. }
                    | TypeParameterKind::Proposition { contract: None }
                    | TypeParameterKind::SomeType => return None,
                }
            }

            let member_level_arity = u32::try_from(self.levels.len()).ok()?;
            if let Some(expected_la) = block_level_arity {
                if member_level_arity != expected_la {
                    return None;
                }
            } else {
                block_level_arity = Some(member_level_arity);
            }

            // Reorder term parameters so uniform parameters precede indices, remapping
            // de Bruijn variables in each parameter domain accordingly.
            let authored_layout = layout_start..self.layouts.len();
            let authored_is_uniform: Vec<bool> = raw_term_params.iter().map(|p| p.3).collect();
            let mut old_to_new: Vec<usize> = vec![0; raw_term_params.len()];
            let mut uniform_order = Vec::new();
            let mut index_order = Vec::new();
            for (old_pos, &is_u) in authored_is_uniform.iter().enumerate() {
                if is_u {
                    uniform_order.push(old_pos);
                } else {
                    index_order.push(old_pos);
                }
            }
            for (new_pos, &old_pos) in uniform_order.iter().chain(index_order.iter()).enumerate() {
                old_to_new[old_pos] = new_pos;
            }

            let mut uniform_params = Vec::with_capacity(uniform_order.len());
            let mut index_params = Vec::with_capacity(index_order.len());
            let mut ordered_binders: Vec<Binder<'syntax>> =
                Vec::with_capacity(raw_term_params.len());
            let mut index_sort_levels = Vec::with_capacity(index_order.len());

            for (new_pos, &old_pos) in uniform_order.iter().chain(index_order.iter()).enumerate() {
                let (p_sym, p_name, old_domain, is_u) = raw_term_params[old_pos];
                let remapped_domain = if new_pos == old_pos && uniform_order.len() == old_pos {
                    old_domain
                } else {
                    remap_free_vars(&mut self.signature.arena, old_domain, 0, &|v| {
                        let ref_old = old_pos - 1 - v as usize;
                        let ref_new = old_to_new[ref_old];
                        (new_pos - 1 - ref_new) as u32
                    })
                };
                if !is_u {
                    let kernel_ctx = self.checked_kernel_context(&ordered_binders)?;
                    let idx_sort = mathematical_kernel::infer_sort(
                        &mut self.signature.arena,
                        &kernel_ctx,
                        remapped_domain,
                        &mut Default::default(),
                    )
                    .ok()?;
                    index_sort_levels.push(idx_sort.level());
                }
                ordered_binders.push(Binder {
                    symbol: Some(p_sym),
                    pattern_name: Some(p_name),
                    ty: remapped_domain,
                    kind: BinderKind::Parameter,
                });
                let prepared = PreparedParam {
                    symbol: p_sym,
                    name: p_name,
                    domain: remapped_domain,
                    is_uniform: is_u,
                };
                if is_u {
                    uniform_params.push(prepared);
                } else {
                    index_params.push(prepared);
                }
            }

            if member_idx == 0 {
                for up in &uniform_params {
                    shared_uniform_params.push(PreparedParam {
                        symbol: up.symbol,
                        name: up.name,
                        domain: up.domain,
                        is_uniform: up.is_uniform,
                    });
                }
            } else if uniform_params.len() != shared_uniform_params.len() {
                return None;
            }

            let mut case_names = Vec::new();
            for member in syntax.items.data_members(data.members) {
                let DataMember::Variant(variant) = member else {
                    return None;
                };
                case_names.push(variant.name.as_str(syntax));
            }
            let case_requires = parse_sum_requires(context, data, &case_names).ok()?;

            if let Some(prev_levels) = saved_levels_for_member {
                *self.levels = prev_levels;
            }

            prepared_members.push(PreparedMember {
                symbol: member_sym,
                data,
                authored_layout,
                authored_is_uniform,
                uniform_params,
                index_params,
                index_sort_levels,
                case_names,
                case_requires,
            });
        }

        let level_arity = block_level_arity.unwrap_or(0);
        let uniform_param_count = u32::try_from(shared_uniform_params.len()).ok()?;
        let pending_base = PENDING_DECL_BASE;
        let id_levels: Vec<Level> = (0..level_arity).map(Level::Parameter).collect();

        // Install tentative block metadata with placeholder declaration indices so
        // nested dependencies (like `|nat|::Nat`) declared during Step 2 can append
        // to `self.signature.declarations` without colliding with this block's indices.
        let pending_members: Vec<PendingInductiveMember> = prepared_members
            .iter()
            .enumerate()
            .map(|(m, pm)| PendingInductiveMember {
                symbol: pm.symbol,
                decl_index: pending_base + m as u32,
                authored_layout: pm.authored_layout.clone(),
                authored_is_uniform: pm.authored_is_uniform.clone(),
            })
            .collect();
        *self.pending_block = Some(PendingInductiveBlock {
            members: pending_members,
        });

        // Step 2: Lower every constructor of every member.
        let mut member_levels: Vec<Level> = prepared_members
            .iter()
            .map(|pm| {
                pm.index_sort_levels
                    .iter()
                    .cloned()
                    .reduce(simplify_max_level)
                    .unwrap_or(Level::Constant(0))
            })
            .collect();
        let mut all_ctor_decls: Vec<(usize, TermHandle)> = Vec::new();
        let mut member_cases: Vec<Vec<InductiveCase<'syntax>>> = Vec::with_capacity(num_mutual);
        let mut global_ctor: u32 = 0;

        for (member_idx, pm) in prepared_members.iter().enumerate() {
            // Rebind `self.levels` and `self.sort_binders` to this member's level symbols
            // so `self.reference_ty` resolves this member's level parameters.
            self.levels.clear();
            self.sort_binders.clear();
            let type_parameters = syntax.items.type_parameters(pm.data.type_parameters);
            for parameter in type_parameters {
                let sym = context
                    .resolved
                    .parameter_symbol(parameter.name.source_span())?;
                match &parameter.kind {
                    TypeParameterKind::Type => {
                        let lvl = u32::try_from(self.levels.len()).ok()?;
                        self.levels.push(sym);
                        self.sort_binders.push((sym, Level::Parameter(lvl)));
                    }
                    TypeParameterKind::Value { type_reference } => {
                        let domain_sym = context
                            .resolved
                            .type_symbol(context.dense_index, *type_reference);
                        match domain_sym.and_then(|s| context.resolved.intrinsic(s.raw())) {
                            Some(IntrinsicDeclaration::UniverseLevel) => {
                                self.levels.push(sym);
                            }
                            Some(
                                intrinsic @ (IntrinsicDeclaration::TypeWitness
                                | IntrinsicDeclaration::Strict),
                            ) => {
                                let sort = self.sort(*type_reference, intrinsic)?;
                                self.sort_binders.push((sym, sort.level()));
                            }
                            _ => {}
                        }
                    }
                    _ => {}
                }
            }

            let mut cases = Vec::with_capacity(pm.case_names.len());
            for (case_idx, member) in syntax
                .items
                .data_members(pm.data.members)
                .iter()
                .enumerate()
            {
                let DataMember::Variant(variant) = member else {
                    return None;
                };
                let case_name = variant.name.as_str(syntax);
                let payload = syntax.items.data_payload_fields(variant.payload);

                // Analyze `requires` conjuncts for this case: separate index-pinning
                // `Identity(index, expr)` equations from extra strict constraints.
                let mut pinned_exprs: Vec<Option<ExpressionHandle>> =
                    vec![None; pm.index_params.len()];
                let mut extra_constraint_exprs: Vec<ExpressionHandle> = Vec::new();
                if let Some(ref all_case_reqs) = pm.case_requires {
                    for &conjunct in &all_case_reqs[case_idx] {
                        let mut pinned = false;
                        if let Some((lhs, rhs)) = extract_identity_endpoints(context, conjunct) {
                            for (idx_pos, idx_param) in pm.index_params.iter().enumerate() {
                                if pinned_exprs[idx_pos].is_some() {
                                    continue;
                                }
                                if expression_is_param(
                                    context,
                                    lhs,
                                    idx_param.symbol,
                                    idx_param.name,
                                ) && !expression_mentions_symbol(
                                    context,
                                    rhs,
                                    idx_param.symbol,
                                    idx_param.name,
                                ) {
                                    pinned_exprs[idx_pos] = Some(rhs);
                                    pinned = true;
                                    break;
                                }
                                if expression_is_param(
                                    context,
                                    rhs,
                                    idx_param.symbol,
                                    idx_param.name,
                                ) && !expression_mentions_symbol(
                                    context,
                                    lhs,
                                    idx_param.symbol,
                                    idx_param.name,
                                ) {
                                    pinned_exprs[idx_pos] = Some(lhs);
                                    pinned = true;
                                    break;
                                }
                            }
                        }
                        if !pinned {
                            extra_constraint_exprs.push(conjunct);
                        }
                    }
                }

                // Start `ctor_binders` with this member's uniform parameters.
                let mut ctor_binders: Vec<Binder<'syntax>> = Vec::with_capacity(
                    pm.uniform_params.len() + pm.index_params.len() + payload.len(),
                );
                for up in &pm.uniform_params {
                    ctor_binders.push(Binder {
                        symbol: Some(up.symbol),
                        pattern_name: Some(up.name),
                        ty: up.domain,
                        kind: BinderKind::Parameter,
                    });
                }

                let mut kernel_fields: Vec<KernelCaseField<'syntax>> = Vec::new();
                let mut unpinned_index_binder_pos: Vec<Option<usize>> =
                    vec![None; pm.index_params.len()];

                // Push unpinned indices as leading constructor binders (so payload fields
                // and later indices can reference them).
                for (idx_pos, idx_param) in pm.index_params.iter().enumerate() {
                    if pinned_exprs[idx_pos].is_some() {
                        continue;
                    }
                    // Remap `idx_param.domain` (which lived under `[uniform..., idx_0..idx_{idx_pos-1}]`)
                    // into `[uniform..., unpinned_indices_so_far...]`.
                    let unpinned_count = kernel_fields.len();
                    let remapped_domain =
                        remap_free_vars(&mut self.signature.arena, idx_param.domain, 0, &|v| {
                            let orig_pos = pm.uniform_params.len() + idx_pos - 1 - v as usize;
                            if orig_pos < pm.uniform_params.len() {
                                (pm.uniform_params.len() + unpinned_count - 1 - orig_pos) as u32
                            } else {
                                let prev_idx = orig_pos - pm.uniform_params.len();
                                let prev_binder = unpinned_index_binder_pos[prev_idx]
                                    .unwrap_or(pm.uniform_params.len());
                                (pm.uniform_params.len() + unpinned_count - 1 - prev_binder) as u32
                            }
                        });
                    let binder_pos = ctor_binders.len();
                    unpinned_index_binder_pos[idx_pos] = Some(binder_pos);
                    ctor_binders.push(Binder {
                        symbol: Some(idx_param.symbol),
                        pattern_name: Some(idx_param.name),
                        ty: remapped_domain,
                        kind: BinderKind::Parameter,
                    });
                    kernel_fields.push(KernelCaseField::UnpinnedIndex {
                        index_pos: idx_pos,
                        ty_template: remapped_domain,
                    });
                }

                // Lower authored payload fields sequentially (supporting dependent fields!).
                let mut authored_fields = Vec::with_capacity(payload.len());
                let mut recursive_fields = Vec::new();
                for field in payload {
                    let field_ty = if let Some(math_ty) = field.mathematical_type {
                        self.ty(&mut ctor_binders, math_ty)?
                    } else {
                        self.reference_ty(&ctor_binders, field.type_reference)?
                    };
                    let kernel_field_index = kernel_fields.len();
                    // Check if this field mentions any inductive in the current block.
                    if term_mentions_decl_range(
                        &self.signature.arena,
                        field_ty,
                        pending_base,
                        num_mutual as u32,
                    ) {
                        // Peel outer Pi binders to detect strictly positive recursive fields
                        // and collect arg_binder sort levels + child indices.
                        let mut arg_binders = Vec::new();
                        let mut field_ctx = ctor_binders.clone();
                        let mut cursor = field_ty;
                        while let Term::Pi { domain, codomain } = self.signature.arena.get(cursor) {
                            if !term_mentions_decl_range(
                                &self.signature.arena,
                                domain,
                                pending_base,
                                num_mutual as u32,
                            ) {
                                let kctx = self.checked_kernel_context(&field_ctx)?;
                                let arg_sort = mathematical_kernel::infer_sort(
                                    &mut self.signature.arena,
                                    &kctx,
                                    domain,
                                    &mut Default::default(),
                                )
                                .ok()?;
                                member_levels[member_idx] = simplify_max_level(
                                    member_levels[member_idx].clone(),
                                    arg_sort.level(),
                                );
                            }
                            arg_binders.push(domain);
                            field_ctx.push(Binder {
                                symbol: None,
                                pattern_name: None,
                                ty: domain,
                                kind: BinderKind::Parameter,
                            });
                            cursor = codomain;
                        }
                        // Unwind application spine of `cursor`.
                        let mut spine_args = Vec::new();
                        let mut head = cursor;
                        while let Term::Apply { function, argument } =
                            self.signature.arena.get(head)
                        {
                            spine_args.push(argument);
                            head = function;
                        }
                        spine_args.reverse();
                        if let Term::Constant { declaration, .. } = self.signature.arena.get(head)
                            && declaration >= pending_base
                            && declaration < pending_base + num_mutual as u32
                            && spine_args.len() >= uniform_param_count as usize
                        {
                            let target_member = (declaration - pending_base) as usize;
                            let child_indices = spine_args[uniform_param_count as usize..].to_vec();
                            recursive_fields.push(CaseRecursiveField {
                                kernel_field_index,
                                target_member,
                                arg_binders,
                                child_indices,
                            });
                        }
                        // Note: if the occurrence was negative (e.g. `Bad -> Nat`), we still emit
                        // the constructor into the kernel block so `check_inductive_block` fails
                        // closed with `CoreError::NonStrictlyPositiveOccurrence`!
                    } else {
                        let kctx = self.checked_kernel_context(&ctor_binders)?;
                        let field_sort = mathematical_kernel::infer_sort(
                            &mut self.signature.arena,
                            &kctx,
                            field_ty,
                            &mut Default::default(),
                        )
                        .ok()?;
                        member_levels[member_idx] = simplify_max_level(
                            member_levels[member_idx].clone(),
                            field_sort.level(),
                        );
                    }

                    let field_name = field.name.as_str(syntax);
                    let field_sym = context.resolved.parameter_symbol(field.name.source_span());
                    ctor_binders.push(Binder {
                        symbol: field_sym,
                        pattern_name: Some(field_name),
                        ty: field_ty,
                        kind: BinderKind::Parameter,
                    });
                    authored_fields.push(field_name);
                    kernel_fields.push(KernelCaseField::Authored {
                        name: field_name,
                        ty_template: field_ty,
                    });
                }

                // Lower extra non-pinning strict constraints with `self.<field>` enabled.
                let saved_self_lookup = self.allow_self_field_lookup;
                self.allow_self_field_lookup = true;
                for constraint_expr in extra_constraint_exprs {
                    let req_ty = match self.term(&ctor_binders, constraint_expr, None, None) {
                        Ok(ty) => ty,
                        Err(_) => {
                            self.allow_self_field_lookup = saved_self_lookup;
                            return None;
                        }
                    };
                    let kctx = match self.checked_kernel_context(&ctor_binders) {
                        Some(ctx) => ctx,
                        None => {
                            self.allow_self_field_lookup = saved_self_lookup;
                            return None;
                        }
                    };
                    let req_sort = match mathematical_kernel::infer_sort(
                        &mut self.signature.arena,
                        &kctx,
                        req_ty,
                        &mut Default::default(),
                    ) {
                        Ok(sort) => sort,
                        Err(_) => {
                            self.allow_self_field_lookup = saved_self_lookup;
                            return None;
                        }
                    };
                    if !matches!(req_sort, Sort::Strict(_)) {
                        self.allow_self_field_lookup = saved_self_lookup;
                        return None;
                    }
                    member_levels[member_idx] =
                        simplify_max_level(member_levels[member_idx].clone(), req_sort.level());
                    ctor_binders.push(Binder {
                        symbol: None,
                        pattern_name: None,
                        ty: req_ty,
                        kind: BinderKind::Parameter,
                    });
                    kernel_fields.push(KernelCaseField::Constraint {
                        ty_template: req_ty,
                    });
                }

                // Lower constructor output indices `out_0..out_{ni-1}` under `[uniform..., kernel_fields...]`.
                let mut output_indices = Vec::with_capacity(pm.index_params.len());
                for (idx_pos, pinned) in pinned_exprs.iter().enumerate() {
                    if let Some(expr) = pinned {
                        let lowered = match self.term(&ctor_binders, *expr, None, None) {
                            Ok(term) => term,
                            Err(_) => {
                                self.allow_self_field_lookup = saved_self_lookup;
                                return None;
                            }
                        };
                        output_indices.push(lowered);
                    } else {
                        let binder_pos = unpinned_index_binder_pos[idx_pos]?;
                        let db = u32::try_from(ctor_binders.len() - 1 - binder_pos).ok()?;
                        output_indices.push(self.signature.arena.insert(Term::Variable(db)));
                    }
                }
                self.allow_self_field_lookup = saved_self_lookup;

                // Build constructor kernel type:
                // `Π(uniform...). Π(kernel_fields...). I_m[id_levels] uniform... output_indices...`
                let total_fields = kernel_fields.len();
                let mut ctor_ty = self.signature.arena.insert(Term::Constant {
                    declaration: pending_base + member_idx as u32,
                    levels: id_levels.clone(),
                });
                for p in 0..pm.uniform_params.len() {
                    let var_idx =
                        u32::try_from(total_fields + (pm.uniform_params.len() - 1 - p)).ok()?;
                    let arg = self.signature.arena.insert(Term::Variable(var_idx));
                    ctor_ty = self.signature.arena.insert(Term::Apply {
                        function: ctor_ty,
                        argument: arg,
                    });
                }
                for &out_idx in &output_indices {
                    ctor_ty = self.signature.arena.insert(Term::Apply {
                        function: ctor_ty,
                        argument: out_idx,
                    });
                }
                for kf in kernel_fields.iter().rev() {
                    ctor_ty = self.signature.arena.insert(Term::Pi {
                        domain: kf.ty_template(),
                        codomain: ctor_ty,
                    });
                }
                for up in pm.uniform_params.iter().rev() {
                    ctor_ty = self.signature.arena.insert(Term::Pi {
                        domain: up.domain,
                        codomain: ctor_ty,
                    });
                }
                all_ctor_decls.push((member_idx, ctor_ty));
                cases.push(InductiveCase {
                    name: case_name,
                    global_ctor_index: global_ctor,
                    authored_fields,
                    kernel_fields,
                    output_indices,
                    recursive_fields,
                });
                global_ctor += 1;
            }
            member_cases.push(cases);
        }

        // All nested dependency declarations have now been emitted into `self.signature`.
        // Bind the actual starting declaration index and rewrite every pending reference.
        *self.pending_block = None;
        let first = u32::try_from(self.signature.declarations.len()).ok()?;
        let mutual_u32 = u32::try_from(num_mutual).ok()?;
        for (_, ctor_ty) in &mut all_ctor_decls {
            *ctor_ty = remap_pending_declarations(
                &mut self.signature.arena,
                *ctor_ty,
                pending_base,
                mutual_u32,
                first,
            );
        }
        for cases in &mut member_cases {
            for case in cases {
                for kf in &mut case.kernel_fields {
                    match kf {
                        KernelCaseField::UnpinnedIndex { ty_template, .. }
                        | KernelCaseField::Authored { ty_template, .. }
                        | KernelCaseField::Constraint { ty_template } => {
                            *ty_template = remap_pending_declarations(
                                &mut self.signature.arena,
                                *ty_template,
                                pending_base,
                                mutual_u32,
                                first,
                            );
                        }
                    }
                }
                for out_idx in &mut case.output_indices {
                    *out_idx = remap_pending_declarations(
                        &mut self.signature.arena,
                        *out_idx,
                        pending_base,
                        mutual_u32,
                        first,
                    );
                }
                for rec in &mut case.recursive_fields {
                    for arg_ty in &mut rec.arg_binders {
                        *arg_ty = remap_pending_declarations(
                            &mut self.signature.arena,
                            *arg_ty,
                            pending_base,
                            mutual_u32,
                            first,
                        );
                    }
                    for child_idx in &mut rec.child_indices {
                        *child_idx = remap_pending_declarations(
                            &mut self.signature.arena,
                            *child_idx,
                            pending_base,
                            mutual_u32,
                            first,
                        );
                    }
                }
            }
        }

        // Propagate predicative universe levels across mutual recursive edges to fixed point.
        for _ in 0..num_mutual {
            for (member_idx, cases) in member_cases.iter().enumerate() {
                for case in cases {
                    for rec in &case.recursive_fields {
                        let target_level = member_levels[rec.target_member].clone();
                        member_levels[member_idx] =
                            simplify_max_level(member_levels[member_idx].clone(), target_level);
                    }
                }
            }
        }

        // Build inductive type formers `I_0..I_{M-1}`.
        let mut formers = Vec::with_capacity(num_mutual);
        for (member_idx, pm) in prepared_members.iter().enumerate() {
            let mut former = self
                .signature
                .arena
                .insert(Term::Sort(Sort::Type(member_levels[member_idx].clone())));
            for idx_param in pm.index_params.iter().rev() {
                former = self.signature.arena.insert(Term::Pi {
                    domain: idx_param.domain,
                    codomain: former,
                });
            }
            for up in pm.uniform_params.iter().rev() {
                former = self.signature.arena.insert(Term::Pi {
                    domain: up.domain,
                    codomain: former,
                });
            }
            formers.push(former);
        }

        // Emit the unified native inductive block into `self.signature`.
        let declarations = declare_mutual_inductive_family(
            &mut self.signature.arena,
            first,
            level_arity,
            uniform_param_count,
            &formers,
            &all_ctor_decls,
        );

        // If this block is a 0-level, 0-parameter, 0-index plain (or mutual plain) sum,
        // build `PlainData` so proof machines (`structural_laws.rs`, `quotient_induct.rs`,
        // Stage 06 `proving.rs`) share the exact same `SignatureEntryKind::Data` identity!
        let plain_shapes: Option<Vec<PlainData>> = if level_arity == 0
            && uniform_param_count == 0
            && prepared_members.iter().all(|pm| pm.index_params.is_empty())
        {
            let mut block_fields: Vec<Vec<Vec<PlainField>>> = Vec::with_capacity(num_mutual);
            let mut all_plain = true;
            for (member_idx, cases) in member_cases.iter().enumerate() {
                let mut m_cases = Vec::with_capacity(cases.len());
                for case in cases {
                    let mut c_fields = Vec::with_capacity(case.kernel_fields.len());
                    for (kf_idx, kf) in case.kernel_fields.iter().enumerate() {
                        let KernelCaseField::Authored { ty_template, .. } = *kf else {
                            all_plain = false;
                            break;
                        };
                        if let Some(rec) = case
                            .recursive_fields
                            .iter()
                            .find(|r| r.kernel_field_index == kf_idx)
                        {
                            if rec.arg_binders.is_empty() {
                                if rec.target_member == member_idx {
                                    c_fields.push(PlainField::Recursive);
                                } else {
                                    c_fields.push(PlainField::Member(rec.target_member as u32));
                                }
                            } else if rec.arg_binders.len() == 1
                                && !term_mentions_var(&self.signature.arena, rec.arg_binders[0], 0)
                            {
                                c_fields.push(PlainField::Function {
                                    argument: rec.arg_binders[0],
                                    member: rec.target_member as u32,
                                });
                            } else {
                                all_plain = false;
                                break;
                            }
                        } else {
                            // Check whether `ty_template` is closed (no dependence on earlier fields).
                            let depends_on_earlier = (0..kf_idx).any(|prev| {
                                term_mentions_var(&self.signature.arena, ty_template, prev as u32)
                            });
                            if depends_on_earlier
                                || term_mentions_decl_range(
                                    &self.signature.arena,
                                    ty_template,
                                    first,
                                    num_mutual as u32,
                                )
                            {
                                all_plain = false;
                                break;
                            }
                            c_fields.push(PlainField::Payload(ty_template));
                        }
                    }
                    if !all_plain {
                        break;
                    }
                    m_cases.push(c_fields);
                }
                if !all_plain {
                    break;
                }
                block_fields.push(m_cases);
            }
            if all_plain {
                PlainData::block(block_fields)
            } else {
                None
            }
        } else {
            None
        };

        let total_constructors = all_ctor_decls.len() as u32;
        for (offset, declaration) in declarations.into_iter().enumerate() {
            let (kind, label) = if offset < num_mutual {
                let pm = &prepared_members[offset];
                let data_name = pm.data.name.as_str(syntax);
                let decl_handle = SymbolHandle::from_parts(pm.symbol.raw(), 1);
                if let Some(ref shapes) = plain_shapes {
                    (
                        SignatureEntryKind::Data {
                            declaration: decl_handle,
                            shape: shapes[offset].clone(),
                            type_identity: Box::from(data_name),
                        },
                        Box::from(data_name),
                    )
                } else {
                    (
                        SignatureEntryKind::GenericData {
                            declaration: decl_handle,
                        },
                        Box::from(data_name),
                    )
                }
            } else if offset < num_mutual + total_constructors as usize {
                let ctor_idx = offset - num_mutual;
                let owner_m = all_ctor_decls[ctor_idx].0;
                let owner_decl = first + owner_m as u32;
                let owner_name = prepared_members[owner_m].data.name.as_str(syntax);
                let local_case = member_cases[owner_m]
                    .iter()
                    .position(|c| c.global_ctor_index == ctor_idx as u32)?;
                let case_name = member_cases[owner_m][local_case].name;
                if plain_shapes.is_some() {
                    (
                        SignatureEntryKind::Constructor {
                            data: owner_decl,
                            case: local_case as u32,
                        },
                        format!("{owner_name}::{case_name}").into_boxed_str(),
                    )
                } else {
                    (
                        SignatureEntryKind::Encoding { data: owner_decl },
                        format!("{owner_name}::{case_name}").into_boxed_str(),
                    )
                }
            } else {
                let rec_m = offset - num_mutual - total_constructors as usize;
                let owner_decl = first + rec_m as u32;
                let owner_name = prepared_members[rec_m].data.name.as_str(syntax);
                (
                    SignatureEntryKind::Encoding { data: owner_decl },
                    format!("{owner_name} induction").into_boxed_str(),
                )
            };
            self.signature
                .entries
                .push(SignatureEntry { kind, name: label });
            self.signature.declarations.push(declaration);
        }

        // Verify the emitted native inductive block immediately with the kernel
        // (enforcing strict positivity, predicativity, parameter uniformity, and
        // index well-typedness).
        self.checked_kernel_signature()?;

        let members: Vec<InductiveMember<'syntax>> = prepared_members
            .into_iter()
            .zip(member_cases)
            .enumerate()
            .map(|(m, (pm, cases))| InductiveMember {
                symbol: pm.symbol,
                decl_index: first + m as u32,
                authored_layout: pm.authored_layout,
                authored_is_uniform: pm.authored_is_uniform,
                num_indices: pm.index_params.len() as u32,
                index_types: pm.index_params.into_iter().map(|p| p.domain).collect(),
                cases,
            })
            .collect();

        let block_idx = self.blocks.len();
        self.blocks.push(InductiveBlock {
            first,
            level_arity,
            uniform_param_count,
            total_constructors,
            members,
        });
        let member_pos = self.blocks[block_idx]
            .members
            .iter()
            .position(|m| m.symbol == root_symbol)?;
        Some((block_idx, member_pos))
    }

    fn find_existing_plain_data_entry(&self, symbol: SymbolId) -> Option<(u32, PlainData)> {
        let decl_handle = SymbolHandle::from_parts(symbol.raw(), 1);
        self.signature
            .entries
            .iter()
            .enumerate()
            .find_map(|(pos, entry)| match &entry.kind {
                SignatureEntryKind::Data {
                    declaration, shape, ..
                } if *declaration == decl_handle => Some((u32::try_from(pos).ok()?, shape.clone())),
                _ => None,
            })
    }

    fn lookup_pending_member(&self, symbol: SymbolId) -> Option<PendingInductiveMember> {
        let pending = self.pending_block.as_ref()?;
        pending.members.iter().find(|m| m.symbol == symbol).cloned()
    }

    pub(super) fn named_zero_arg_inductive(&mut self, symbol: SymbolId) -> Option<TermHandle> {
        if let Some(pending) = self.lookup_pending_member(symbol) {
            if !pending.authored_layout.is_empty() {
                return None;
            }
            return Some(self.signature.arena.insert(Term::Constant {
                declaration: pending.decl_index,
                levels: Vec::new(),
            }));
        }
        let (block_idx, member_idx) = self.ensure_inductive_block(symbol)?;
        let member = &self.blocks[block_idx].members[member_idx];
        if !member.authored_layout.is_empty() {
            return None;
        }
        Some(self.signature.arena.insert(Term::Constant {
            declaration: member.decl_index,
            levels: Vec::new(),
        }))
    }

    pub(super) fn instantiate_inductive_static(
        &mut self,
        binders: &[Binder<'syntax>],
        symbol: SymbolId,
        arguments: &[StaticMachineArgument],
    ) -> Option<TermHandle> {
        let (decl_index, layout_range, authored_is_uniform) =
            if let Some(pending) = self.lookup_pending_member(symbol) {
                (
                    pending.decl_index,
                    pending.authored_layout,
                    pending.authored_is_uniform,
                )
            } else {
                let (block_idx, member_idx) = self.ensure_inductive_block(symbol)?;
                let member = &self.blocks[block_idx].members[member_idx];
                (
                    member.decl_index,
                    member.authored_layout.clone(),
                    member.authored_is_uniform.clone(),
                )
            };
        let (levels, term_args) = self.instantiate_layout(binders, layout_range, arguments)?;
        let (uniform_args, index_args) =
            partition_uniform_and_index_args(&authored_is_uniform, &term_args)?;
        let former = self.signature.arena.insert(Term::Constant {
            declaration: decl_index,
            levels,
        });
        let applied = self.signature.arena.apply_arguments(former, &uniform_args);
        Some(self.signature.arena.apply_arguments(applied, &index_args))
    }

    pub(super) fn instantiate_inductive_type_references(
        &mut self,
        binders: &[Binder<'syntax>],
        symbol: SymbolId,
        arguments: &[TypeReferenceHandle],
    ) -> Option<TermHandle> {
        let (decl_index, layout_range, authored_is_uniform) =
            if let Some(pending) = self.lookup_pending_member(symbol) {
                (
                    pending.decl_index,
                    pending.authored_layout,
                    pending.authored_is_uniform,
                )
            } else {
                let (block_idx, member_idx) = self.ensure_inductive_block(symbol)?;
                let member = &self.blocks[block_idx].members[member_idx];
                (
                    member.decl_index,
                    member.authored_layout.clone(),
                    member.authored_is_uniform.clone(),
                )
            };
        let (levels, term_args) =
            self.instantiate_layout_type_references(binders, layout_range, arguments)?;
        let (uniform_args, index_args) =
            partition_uniform_and_index_args(&authored_is_uniform, &term_args)?;
        let former = self.signature.arena.insert(Term::Constant {
            declaration: decl_index,
            levels,
        });
        let applied = self.signature.arena.apply_arguments(former, &uniform_args);
        Some(self.signature.arena.apply_arguments(applied, &index_args))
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
        let (block_idx, block) = self.blocks.iter().enumerate().find(|(_, block)| {
            declaration >= block.first && declaration < block.first + block.members.len() as u32
        })?;
        let member_idx = (declaration - block.first) as usize;
        let member = &block.members[member_idx];
        let p_count = block.uniform_param_count as usize;
        let i_count = member.num_indices as usize;
        if levels.len() != block.level_arity as usize || arguments.len() != p_count + i_count {
            return None;
        }
        let index_args = arguments.split_off(p_count);
        Some(AppliedSum {
            block: block_idx,
            member: member_idx,
            symbol: member.symbol,
            decl_index: declaration,
            uniform_args: arguments,
            index_args,
            levels,
        })
    }

    // Use the same resolved operations as integer contract lowering. Build closed
    // kernel functions so the recursor branches cannot capture caller binders.
    pub(super) fn natural_function(
        &mut self,
        symbol: SymbolId,
        operation: crate::side_table_lowering::contracts::CoreNatBinaryOp,
    ) -> Option<TermHandle> {
        use crate::side_table_lowering::contracts::CoreNatBinaryOp;
        let item = self.context.item_for_symbol(symbol.raw())?;
        let Item::Machine(machine) = self.context.syntax.items.item(item) else {
            return None;
        };
        let owner = SymbolId::new(super::super::recursive_result(self.context, machine)?)?;
        let (domain, sum) = self.plain_sum(owner)?;
        let block = &self.blocks[sum.block];
        let [member] = block.members.as_slice() else {
            return None;
        };
        let [zero, successor] = member.cases.as_slice() else {
            return None;
        };
        if !zero.kernel_fields.is_empty()
            || successor.kernel_fields.len() != 1
            || successor.recursive_fields.len() != 1
        {
            return None;
        }
        let arena = &mut self.signature.arena;
        let successor = arena.insert(Term::Constant {
            declaration: block.first + 1 + successor.global_ctor_index,
            levels: Vec::new(),
        });
        let recursor = arena.insert(Term::Constant {
            declaration: block.first + 1 + block.total_constructors,
            levels: vec![Level::Constant(0)],
        });
        let motive = arena.insert(Term::Lambda {
            domain,
            body: domain,
        });
        let left = arena.insert(Term::Variable(1));
        let right = arena.insert(Term::Variable(0));
        // Under the predecessor and recursive result, variable 0 is the result.
        let next = arena.apply_arguments(successor, &[right]);
        let step = arena.insert(Term::Lambda { domain, body: next });
        let step = arena.insert(Term::Lambda { domain, body: step });
        let body = match operation {
            CoreNatBinaryOp::Add => arena.apply_arguments(recursor, &[motive, right, step, left]),
            CoreNatBinaryOp::Multiply => {
                let zero = arena.insert(Term::Constant {
                    declaration: block.first + 1 + zero.global_ctor_index,
                    levels: Vec::new(),
                });
                // mul(Succ(prev), b) = add(b, mul(prev, b)).
                let factor = arena.insert(Term::Variable(2));
                let sum = arena.apply_arguments(recursor, &[motive, right, step, factor]);
                let branch = arena.insert(Term::Lambda { domain, body: sum });
                let branch = arena.insert(Term::Lambda {
                    domain,
                    body: branch,
                });
                arena.apply_arguments(recursor, &[motive, zero, branch, left])
            }
        };
        let body = arena.insert(Term::Lambda { domain, body });
        Some(arena.insert(Term::Lambda { domain, body }))
    }

    fn plain_sum(&mut self, owner: SymbolId) -> Option<(TermHandle, AppliedSum)> {
        let (block_idx, member_idx) = self.ensure_inductive_block(owner)?;
        let block = &self.blocks[block_idx];
        let member = &block.members[member_idx];
        if block.level_arity != 0 || block.uniform_param_count != 0 || member.num_indices != 0 {
            return None;
        }
        let decl_index = member.decl_index;
        let ty = self.signature.arena.insert(Term::Constant {
            declaration: decl_index,
            levels: Vec::new(),
        });
        Some((
            ty,
            AppliedSum {
                block: block_idx,
                member: member_idx,
                symbol: owner,
                decl_index,
                uniform_args: Vec::new(),
                index_args: Vec::new(),
                levels: Vec::new(),
            },
        ))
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
                Unserved::Expression("sum needs its declared inductive family")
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
        let block = &self.blocks[sum.block];
        let member = &block.members[sum.member];
        let case_info = member.cases.get(case).cloned().ok_or_else(|| {
            Unserved::Expression("sum has no such constructor").at_machine(self.entry)
        })?;
        if !case_info.authored_fields.is_empty() {
            return Err(
                Unserved::Expression("case construction must supply each payload field")
                    .at_machine(self.entry),
            );
        }
        let ctor_decl = block.first + block.members.len() as u32 + case_info.global_ctor_index;
        let mut kernel_args = sum.uniform_args.clone();
        for kf in &case_info.kernel_fields {
            match *kf {
                KernelCaseField::UnpinnedIndex { index_pos, .. } => {
                    let arg = *sum.index_args.get(index_pos).ok_or_else(|| {
                        Unserved::Expression("constructor missing expected index argument")
                            .at_machine(self.entry)
                    })?;
                    kernel_args.push(arg);
                }
                KernelCaseField::Authored { .. } | KernelCaseField::Constraint { .. } => {
                    return Err(Unserved::Expression(
                        "unit constructor cannot omit payload fields or constraints",
                    )
                    .at_machine(self.entry));
                }
            }
        }
        let constructor = self.signature.arena.insert(Term::Constant {
            declaration: ctor_decl,
            levels: sum.levels,
        });
        Ok(self
            .signature
            .arena
            .apply_arguments(constructor, &kernel_args))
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
        let sum = if let Some(ty) = expected {
            let normalized = self.whnf_in_context(binders, ty).unwrap_or(ty);
            self.applied_sum(normalized).ok_or_else(|| {
                Unserved::Expression("sum needs its declared inductive family")
                    .at_machine(self.entry)
            })?
        } else {
            self.plain_sum(owner).map(|(_, sum)| sum).ok_or_else(|| {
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
        let (ctor_decl, case_info) = {
            let block = &self.blocks[sum.block];
            let member = &block.members[sum.member];
            let info = member.cases.get(case).cloned().ok_or_else(|| {
                Unserved::Expression("sum has no such constructor").at_machine(self.entry)
            })?;
            let decl = block.first + block.members.len() as u32 + info.global_ctor_index;
            (decl, info)
        };
        let supplied = self
            .context
            .syntax
            .expressions
            .struct_fields(literal.fields);
        if supplied.len() != case_info.authored_fields.len() {
            return Err(
                Unserved::Expression("case construction must supply each payload field")
                    .at_machine(self.entry),
            );
        }
        let mut kernel_args = sum.uniform_args.clone();
        for kf in &case_info.kernel_fields {
            match kf {
                KernelCaseField::UnpinnedIndex { index_pos, .. } => {
                    let arg = *sum.index_args.get(*index_pos).ok_or_else(|| {
                        Unserved::Expression("constructor missing expected index argument")
                            .at_machine(self.entry)
                    })?;
                    kernel_args.push(arg);
                }
                KernelCaseField::Authored { name, ty_template } => {
                    let domain = instantiate_telescope(
                        &mut self.signature.arena,
                        *ty_template,
                        &sum.levels,
                        &kernel_args,
                    )
                    .ok_or_else(|| {
                        Unserved::Expression("constructor field type instantiation failed")
                            .at_machine(self.entry)
                    })?;
                    let source = supplied
                        .iter()
                        .find(|given| {
                            given.qualifier.is_none()
                                && given.name.as_str(self.context.syntax) == *name
                        })
                        .ok_or_else(|| {
                            Unserved::Expression("constructor needs its declared payload fields")
                                .at_machine(self.entry)
                        })?;
                    let value = self.term(binders, source.value, Some(domain), None)?;
                    kernel_args.push(value);
                }
                KernelCaseField::Constraint { .. } => {
                    return Err(Unserved::Expression(
                        "constructor requires an unproved strict constraint",
                    )
                    .at_machine(self.entry));
                }
            }
        }
        let constructor = self.signature.arena.insert(Term::Constant {
            declaration: ctor_decl,
            levels: sum.levels,
        });
        Ok(self
            .signature
            .arena
            .apply_arguments(constructor, &kernel_args))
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

    /// Build a dummy inhabited motive and value at `motive_level` (living in the
    /// outer context `outer_binders`) for an unmatched member of a mutual block.
    /// Uses `Two` / `TwoZero` at level 0 and `dummy_carrier -> dummy_carrier` / `λx. x`
    /// at any arbitrary universe level `L`.
    fn dummy_type_and_value(
        &mut self,
        motive_level: &Level,
        dummy_carrier: TermHandle,
    ) -> (TermHandle, TermHandle) {
        if *motive_level == Level::Constant(0) {
            let two = self.signature.arena.insert(Term::Two);
            let zero = self.signature.arena.insert(Term::TwoZero);
            (two, zero)
        } else {
            let shifted = shift(&mut self.signature.arena, dummy_carrier, 0, 1);
            let dummy_ty = self.signature.arena.insert(Term::Pi {
                domain: dummy_carrier,
                codomain: shifted,
            });
            let var0 = self.signature.arena.insert(Term::Variable(0));
            let dummy_val = self.signature.arena.insert(Term::Lambda {
                domain: dummy_carrier,
                body: var0,
            });
            (dummy_ty, dummy_val)
        }
    }

    /// Wrap a motive body (living under `[outer..., i_0..i_{ni-1}, major]`) in
    /// `λ(i_0: I_0)...λ(i_{ni-1}: I_{ni-1}). λ(major: I_m p... i...). body`.
    fn wrap_member_motive(
        &mut self,
        block_idx: usize,
        member_idx: usize,
        levels: &[Level],
        uniform_args: &[TermHandle],
        body: TermHandle,
    ) -> Option<TermHandle> {
        let member = self.blocks[block_idx].members[member_idx].clone();
        let ni = member.index_types.len();
        let mut idx_domains = Vec::with_capacity(ni);
        for (index_pos, &index_type) in member.index_types.iter().enumerate() {
            let mut subs = Vec::with_capacity(uniform_args.len() + index_pos);
            for &u in uniform_args {
                subs.push(shift(&mut self.signature.arena, u, 0, index_pos as u32));
            }
            for prev in 0..index_pos {
                subs.push(
                    self.signature
                        .arena
                        .insert(Term::Variable((index_pos - 1 - prev) as u32)),
                );
            }
            let dom = instantiate_telescope(&mut self.signature.arena, index_type, levels, &subs)?;
            idx_domains.push(dom);
        }
        let mut major_domain = self.signature.arena.insert(Term::Constant {
            declaration: member.decl_index,
            levels: levels.to_vec(),
        });
        for &u in uniform_args {
            let shifted_u = shift(&mut self.signature.arena, u, 0, ni as u32);
            major_domain = self.signature.arena.insert(Term::Apply {
                function: major_domain,
                argument: shifted_u,
            });
        }
        for k in 0..ni {
            let i_var = self
                .signature
                .arena
                .insert(Term::Variable((ni - 1 - k) as u32));
            major_domain = self.signature.arena.insert(Term::Apply {
                function: major_domain,
                argument: i_var,
            });
        }
        let mut motive = self.signature.arena.insert(Term::Lambda {
            domain: major_domain,
            body,
        });
        for dom in idx_domains.into_iter().rev() {
            motive = self.signature.arena.insert(Term::Lambda {
                domain: dom,
                body: motive,
            });
        }
        Some(motive)
    }

    /// Build a dummy constructor branch for an unmatched member of a mutual block,
    /// returning `dummy_val` under all field and IH lambdas.
    fn build_dummy_branch(
        &mut self,
        block_idx: usize,
        member_idx: usize,
        case_idx: usize,
        levels: &[Level],
        uniform_args: &[TermHandle],
        motive_bodies: &[TermHandle],
        dummy_val: TermHandle,
    ) -> Option<TermHandle> {
        let block_members_ni: Vec<usize> = self.blocks[block_idx]
            .members
            .iter()
            .map(|m| m.num_indices as usize)
            .collect();
        let case = self.blocks[block_idx].members[member_idx].cases[case_idx].clone();
        let nf = case.kernel_fields.len();
        let mut binder_domains = Vec::with_capacity(nf + case.recursive_fields.len());

        for (j, kf) in case.kernel_fields.iter().enumerate() {
            let mut subs = Vec::with_capacity(uniform_args.len() + j);
            for &u in uniform_args {
                subs.push(shift(&mut self.signature.arena, u, 0, j as u32));
            }
            for prev in 0..j {
                subs.push(
                    self.signature
                        .arena
                        .insert(Term::Variable((j - 1 - prev) as u32)),
                );
            }
            let dom =
                instantiate_telescope(&mut self.signature.arena, kf.ty_template(), levels, &subs)?;
            binder_domains.push(dom);
        }

        for (r, rec) in case.recursive_fields.iter().enumerate() {
            let extra_len = (nf + r) as u32;
            let b_len = rec.arg_binders.len();
            let mut arg_domains = Vec::with_capacity(b_len);
            for (a, &arg_dom_tpl) in rec.arg_binders.iter().enumerate() {
                let mut subs = Vec::with_capacity(uniform_args.len() + rec.kernel_field_index + a);
                for &u in uniform_args {
                    subs.push(shift(&mut self.signature.arena, u, 0, extra_len + a as u32));
                }
                for prev in 0..rec.kernel_field_index {
                    subs.push(
                        self.signature
                            .arena
                            .insert(Term::Variable((a + r + (nf - 1 - prev)) as u32)),
                    );
                }
                for prev_a in 0..a {
                    subs.push(
                        self.signature
                            .arena
                            .insert(Term::Variable((a - 1 - prev_a) as u32)),
                    );
                }
                arg_domains.push(instantiate_telescope(
                    &mut self.signature.arena,
                    arg_dom_tpl,
                    levels,
                    &subs,
                )?);
            }
            let mut subs = Vec::with_capacity(uniform_args.len() + rec.kernel_field_index + b_len);
            for &u in uniform_args {
                subs.push(shift(
                    &mut self.signature.arena,
                    u,
                    0,
                    extra_len + b_len as u32,
                ));
            }
            for prev in 0..rec.kernel_field_index {
                subs.push(
                    self.signature
                        .arena
                        .insert(Term::Variable((b_len + r + (nf - 1 - prev)) as u32)),
                );
            }
            for a in 0..b_len {
                subs.push(
                    self.signature
                        .arena
                        .insert(Term::Variable((b_len - 1 - a) as u32)),
                );
            }
            let target_ni = block_members_ni[rec.target_member];
            let mut motive_args = Vec::with_capacity(target_ni + 1);
            for &idx_tpl in &rec.child_indices {
                motive_args.push(instantiate_telescope(
                    &mut self.signature.arena,
                    idx_tpl,
                    levels,
                    &subs,
                )?);
            }
            let mut child_term = self.signature.arena.insert(Term::Variable(
                (b_len + r + (nf - 1 - rec.kernel_field_index)) as u32,
            ));
            for a in 0..b_len {
                let a_var = self
                    .signature
                    .arena
                    .insert(Term::Variable((b_len - 1 - a) as u32));
                child_term = self.signature.arena.insert(Term::Apply {
                    function: child_term,
                    argument: a_var,
                });
            }
            motive_args.push(child_term);
            let mut ih_ty = substitute_motive_args(
                &mut self.signature.arena,
                motive_bodies[rec.target_member],
                extra_len + b_len as u32,
                &motive_args,
            )?;
            for dom in arg_domains.into_iter().rev() {
                ih_ty = self.signature.arena.insert(Term::Pi {
                    domain: dom,
                    codomain: ih_ty,
                });
            }
            binder_domains.push(ih_ty);
        }

        let mut body = shift(
            &mut self.signature.arena,
            dummy_val,
            0,
            binder_domains.len() as u32,
        );
        for dom in binder_domains.into_iter().rev() {
            body = self
                .signature
                .arena
                .insert(Term::Lambda { domain: dom, body });
        }
        Some(body)
    }

    /// Lower all constructor arms of one matched member `sum.member` under
    /// `outer_binders`, given all `M` member motive bodies (`motive_bodies`)
    /// and per-member recursive target info (`member_targets`).
    #[allow(clippy::too_many_arguments)]
    fn lower_member_branches(
        &mut self,
        outer_binders: &[Binder<'syntax>],
        full_binders: &[Binder<'syntax>],
        matched: TableMatchExpression,
        subject_capture: arena::Handle<syntax_trees::expression::MatchSubjectCapture>,
        sum: &AppliedSum,
        unboxed_motive_body: TermHandle,
        motive_strict: bool,
        motive_bodies: &[TermHandle],
        member_targets: &[Option<RecursiveTargetInfo>],
        dependent_subject_pos: Option<usize>,
        reverted_positions: &[usize],
    ) -> Checked<(Vec<TermHandle>, bool)> {
        let syntax = self.context.syntax;
        let expressions = &syntax.expressions;
        let member_cases = self.blocks[sum.block].members[sum.member].cases.clone();
        let case_count = member_cases.len();
        let block_first = self.blocks[sum.block].first;
        let num_mutual = self.blocks[sum.block].members.len() as u32;
        let block_members_ni: Vec<usize> = self.blocks[sum.block]
            .members
            .iter()
            .map(|m| m.num_indices as usize)
            .collect();

        let mut branches = vec![None; case_count];
        let mut any_arm_mentions_scrutinee = false;
        let outer_len = outer_binders.len();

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
            let case_info = &member_cases[case];
            let declared_fields = &case_info.authored_fields;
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

            let saved_scope = self.scope;
            let mut under_case = outer_binders.to_vec();
            let nf = case_info.kernel_fields.len();
            let mut authored_pos = 0usize;

            for (kf_idx, kf) in case_info.kernel_fields.iter().enumerate() {
                let mut subs = Vec::with_capacity(sum.uniform_args.len() + kf_idx);
                for &u in &sum.uniform_args {
                    subs.push(shift(&mut self.signature.arena, u, 0, kf_idx as u32));
                }
                for prev in 0..kf_idx {
                    subs.push(
                        self.signature
                            .arena
                            .insert(Term::Variable((kf_idx - 1 - prev) as u32)),
                    );
                }
                let domain = instantiate_telescope(
                    &mut self.signature.arena,
                    kf.ty_template(),
                    &sum.levels,
                    &subs,
                )
                .ok_or_else(|| {
                    self.scope = saved_scope;
                    Unserved::Expression("mathematical match field instantiation")
                        .at_machine(self.entry)
                })?;

                match kf {
                    KernelCaseField::UnpinnedIndex { .. } | KernelCaseField::Constraint { .. } => {
                        under_case.push(Binder {
                            symbol: None,
                            pattern_name: None,
                            ty: domain,
                            kind: BinderKind::Parameter,
                        });
                        self.bind_name(domain, None);
                    }
                    KernelCaseField::Authored { name, .. } => {
                        let field_index = authored_pos;
                        authored_pos += 1;
                        let mut selected = listed.iter().enumerate().filter(|(pos, given)| {
                            let member_name = given.member.as_str(syntax);
                            if member_name.is_empty() {
                                *pos == field_index
                            } else {
                                member_name == *name
                            }
                        });
                        let pattern_name =
                            match (selected.next().map(|(_, g)| &g.action), selected.next()) {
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
                        let kind = if pattern_name.is_some() {
                            BinderKind::Field {
                                capture: subject_capture,
                                pattern_head,
                                field_index: u32::try_from(field_index).map_err(|_| {
                                    Unserved::Expression("mathematical match field index")
                                        .at_machine(self.entry)
                                })?,
                                field_name: name,
                            }
                        } else {
                            BinderKind::Parameter
                        };
                        under_case.push(Binder {
                            symbol: None,
                            pattern_name,
                            ty: domain,
                            kind,
                        });
                        self.bind_name(domain, pattern_name);
                    }
                }
            }

            // Push induction hypotheses for each recursive field of this constructor.
            let nr = case_info.recursive_fields.len();
            for (r, rec) in case_info.recursive_fields.iter().enumerate() {
                let extra_len = (nf + r) as u32;
                let b_len = rec.arg_binders.len();
                let mut arg_domains = Vec::with_capacity(b_len);
                for (a, &arg_dom_tpl) in rec.arg_binders.iter().enumerate() {
                    let mut subs =
                        Vec::with_capacity(sum.uniform_args.len() + rec.kernel_field_index + a);
                    for &u in &sum.uniform_args {
                        subs.push(shift(&mut self.signature.arena, u, 0, extra_len + a as u32));
                    }
                    for prev in 0..rec.kernel_field_index {
                        subs.push(
                            self.signature
                                .arena
                                .insert(Term::Variable((a + r + (nf - 1 - prev)) as u32)),
                        );
                    }
                    for prev_a in 0..a {
                        subs.push(
                            self.signature
                                .arena
                                .insert(Term::Variable((a - 1 - prev_a) as u32)),
                        );
                    }
                    arg_domains.push(
                        instantiate_telescope(
                            &mut self.signature.arena,
                            arg_dom_tpl,
                            &sum.levels,
                            &subs,
                        )
                        .ok_or_else(|| {
                            self.scope = saved_scope;
                            Unserved::Expression("mathematical match recursive argument binder")
                                .at_machine(self.entry)
                        })?,
                    );
                }

                let mut subs =
                    Vec::with_capacity(sum.uniform_args.len() + rec.kernel_field_index + b_len);
                for &u in &sum.uniform_args {
                    subs.push(shift(
                        &mut self.signature.arena,
                        u,
                        0,
                        extra_len + b_len as u32,
                    ));
                }
                for prev in 0..rec.kernel_field_index {
                    subs.push(
                        self.signature
                            .arena
                            .insert(Term::Variable((b_len + r + (nf - 1 - prev)) as u32)),
                    );
                }
                for a in 0..b_len {
                    subs.push(
                        self.signature
                            .arena
                            .insert(Term::Variable((b_len - 1 - a) as u32)),
                    );
                }
                let target_ni = block_members_ni[rec.target_member];
                let mut child_idx_terms = Vec::with_capacity(target_ni);
                for &idx_tpl in &rec.child_indices {
                    child_idx_terms.push(
                        instantiate_telescope(
                            &mut self.signature.arena,
                            idx_tpl,
                            &sum.levels,
                            &subs,
                        )
                        .ok_or_else(|| {
                            self.scope = saved_scope;
                            Unserved::Expression("mathematical match child index instantiation")
                                .at_machine(self.entry)
                        })?,
                    );
                }
                let mut child_term = self.signature.arena.insert(Term::Variable(
                    (b_len + r + (nf - 1 - rec.kernel_field_index)) as u32,
                ));
                for a in 0..b_len {
                    let a_var = self
                        .signature
                        .arena
                        .insert(Term::Variable((b_len - 1 - a) as u32));
                    child_term = self.signature.arena.insert(Term::Apply {
                        function: child_term,
                        argument: a_var,
                    });
                }
                let mut motive_args = child_idx_terms.clone();
                motive_args.push(child_term);
                let mut ih_ty = substitute_motive_args(
                    &mut self.signature.arena,
                    motive_bodies[rec.target_member],
                    extra_len + b_len as u32,
                    &motive_args,
                )
                .ok_or_else(|| {
                    self.scope = saved_scope;
                    Unserved::Expression("mathematical match hypothesis instantiation")
                        .at_machine(self.entry)
                })?;
                for dom in arg_domains.into_iter().rev() {
                    ih_ty = self.signature.arena.insert(Term::Pi {
                        domain: dom,
                        codomain: ih_ty,
                    });
                }

                // Only direct recursive fields (`b_len == 0`) with an active target
                // definition in scope provide a `RecursiveResult` call binder.
                let kind = if b_len == 0
                    && let Some(target_info) = member_targets[rec.target_member].as_ref()
                {
                    // Store `child_indices` shifted to `under_case.len() + 1` (the depth right
                    // after pushing this IH binder, so `named_recursive_call` shifts by `distance`).
                    let shifted_children: Vec<TermHandle> = child_idx_terms
                        .iter()
                        .map(|&idx| shift(&mut self.signature.arena, idx, 0, 1))
                        .collect();
                    BinderKind::RecursiveResult {
                        definition: target_info.definition,
                        subject: target_info.subject_pos,
                        index_positions: target_info.index_positions.clone(),
                        child_indices: shifted_children,
                        field: outer_len + rec.kernel_field_index,
                        parameters: target_info.total_params,
                        strict: target_info.motive_strict,
                        reverted: target_info.reverted_positions.clone(),
                    }
                } else {
                    BinderKind::Parameter
                };
                under_case.push(Binder {
                    symbol: None,
                    pattern_name: None,
                    ty: ih_ty,
                    kind,
                });
                self.bind_name(ih_ty, None);
            }

            // Compute expected arm type by specializing `unboxed_motive_body` at
            // `(output_indices..., C_c uniform... kernel_fields...)`.
            let fields_and_ih_len = nf + nr;
            let fields_and_ih_count = u32::try_from(fields_and_ih_len).map_err(|_| {
                Unserved::Expression("mathematical match binder count").at_machine(self.entry)
            })?;
            let mut subs_out = Vec::with_capacity(sum.uniform_args.len() + nf);
            for &u in &sum.uniform_args {
                subs_out.push(shift(&mut self.signature.arena, u, 0, fields_and_ih_count));
            }
            for k in 0..nf {
                subs_out.push(
                    self.signature
                        .arena
                        .insert(Term::Variable((nr + (nf - 1 - k)) as u32)),
                );
            }
            let mut spec_args = Vec::with_capacity(case_info.output_indices.len() + 1);
            for &out_tpl in &case_info.output_indices {
                spec_args.push(
                    instantiate_telescope(
                        &mut self.signature.arena,
                        out_tpl,
                        &sum.levels,
                        &subs_out,
                    )
                    .ok_or_else(|| {
                        self.scope = saved_scope;
                        Unserved::Expression("mathematical match output index instantiation")
                            .at_machine(self.entry)
                    })?,
                );
            }
            let ctor_head = self.signature.arena.insert(Term::Constant {
                declaration: block_first + num_mutual + case_info.global_ctor_index,
                levels: sum.levels.clone(),
            });
            let ctor_term = self.signature.arena.apply_arguments(ctor_head, &subs_out);
            spec_args.push(ctor_term);

            let spec_pi = substitute_motive_args(
                &mut self.signature.arena,
                unboxed_motive_body,
                fields_and_ih_count,
                &spec_args,
            )
            .ok_or_else(|| {
                self.scope = saved_scope;
                Unserved::Expression("mathematical match branch specialization")
                    .at_machine(self.entry)
            })?;

            let mut arm_type = spec_pi;
            for &orig_pos in reverted_positions {
                let Term::Pi { domain, codomain } = self.signature.arena.get(arm_type) else {
                    self.scope = saved_scope;
                    return Err(Unserved::Expression(
                        "mathematical match reverted binder mismatch",
                    )
                    .at_machine(self.entry));
                };
                let orig = &full_binders[orig_pos];
                under_case.push(Binder {
                    symbol: orig.symbol,
                    pattern_name: orig.pattern_name,
                    ty: domain,
                    kind: BinderKind::Parameter,
                });
                self.bind_name(domain, orig.pattern_name);
                arm_type = codomain;
            }

            let body_result = self.term(&under_case, arm.value, Some(arm_type), None);
            self.scope = saved_scope;
            let mut body = body_result?;
            if let Some(subject_pos) = dependent_subject_pos
                && subject_pos < outer_len
            {
                let scrutinee_idx =
                    u32::try_from(under_case.len() - 1 - subject_pos).map_err(|_| {
                        Unserved::Expression("mathematical match binder count")
                            .at_machine(self.entry)
                    })?;
                if term_mentions_var(&self.signature.arena, body, scrutinee_idx) {
                    any_arm_mentions_scrutinee = true;
                }
            }
            let reverted_start = outer_len + fields_and_ih_len;
            for binder in under_case[reverted_start..].iter().rev() {
                body = self.signature.arena.insert(Term::Lambda {
                    domain: binder.ty,
                    body,
                });
            }
            if motive_strict {
                body = self.signature.arena.insert(Term::BoxIntro {
                    ty: spec_pi,
                    value: body,
                });
            }
            for binder in under_case[outer_len..reverted_start].iter().rev() {
                body = self.signature.arena.insert(Term::Lambda {
                    domain: binder.ty,
                    body,
                });
            }
            branches[case] = Some(body);
        }

        let collected = branches
            .into_iter()
            .map(|branch| {
                branch.ok_or_else(|| {
                    Unserved::Expression("mathematical match omits a constructor arm")
                        .at_machine(self.entry)
                })
            })
            .collect::<Checked<Vec<_>>>()?;
        Ok((collected, any_arm_mentions_scrutinee))
    }

    /// Build the generalized motive body `(i_0..i_{ni-1}, major) |-> Π(reverted...). R'`
    /// living under `[outer_binders..., i_0..i_{ni-1}, major]`.
    #[allow(clippy::too_many_arguments)]
    fn build_motive_body(
        &mut self,
        outer_binders: &[Binder<'syntax>],
        full_binders: &[Binder<'syntax>],
        block_idx: usize,
        member_idx: usize,
        levels: &[Level],
        uniform_args: &[TermHandle],
        result: TermHandle,
        result_sort: Sort,
        dependent_subject_pos: Option<usize>,
        index_positions: &[Option<usize>],
        reverted_positions: &[usize],
    ) -> Checked<(TermHandle, TermHandle, Sort, bool)> {
        let ni = self.blocks[block_idx].members[member_idx].num_indices as usize;
        let outer_len = outer_binders.len();
        let full_len = full_binders.len();
        let strict = matches!(result_sort, Sort::Strict(_));
        let dependent =
            dependent_subject_pos.is_some() || index_positions.iter().any(Option::is_some);

        if !dependent {
            let shifted_unboxed = shift(&mut self.signature.arena, result, 0, (ni + 1) as u32);
            let body = if strict {
                self.signature.arena.insert(Term::Box {
                    ty: shifted_unboxed,
                })
            } else {
                shifted_unboxed
            };
            return Ok((shifted_unboxed, body, result_sort, strict));
        }

        let r = reverted_positions.len();
        let mut generalized = remap_free_vars(&mut self.signature.arena, result, 0, &|v| {
            let orig_pos = full_len - 1 - v as usize;
            if Some(orig_pos) == dependent_subject_pos {
                r as u32
            } else if let Some(k) = index_positions.iter().position(|&p| p == Some(orig_pos)) {
                (r + 1 + (ni - 1 - k)) as u32
            } else if let Some(j) = reverted_positions.iter().position(|&p| p == orig_pos) {
                (r - 1 - j) as u32
            } else {
                (outer_len - 1 - orig_pos + ni + 1 + r) as u32
            }
        });
        for (m, &pos) in reverted_positions.iter().enumerate().rev() {
            let domain =
                remap_free_vars(&mut self.signature.arena, full_binders[pos].ty, 0, &|v| {
                    let orig_pos = pos - 1 - v as usize;
                    if Some(orig_pos) == dependent_subject_pos {
                        m as u32
                    } else if let Some(k) =
                        index_positions.iter().position(|&p| p == Some(orig_pos))
                    {
                        (m + 1 + (ni - 1 - k)) as u32
                    } else if let Some(j) =
                        reverted_positions[..m].iter().position(|&p| p == orig_pos)
                    {
                        (m - 1 - j) as u32
                    } else {
                        (outer_len - 1 - orig_pos + ni + 1 + m) as u32
                    }
                });
            generalized = self.signature.arena.insert(Term::Pi {
                domain,
                codomain: generalized,
            });
        }

        let (motive_sort, motive_strict) = if reverted_positions.is_empty() && ni == 0 {
            (result_sort, strict)
        } else {
            let mut extended = self.kernel_context(outer_binders).ok_or_else(|| {
                Unserved::Expression("mathematical match context").at_machine(self.entry)
            })?;
            let member = self.blocks[block_idx].members[member_idx].clone();
            for (index_pos, &index_type) in member.index_types.iter().enumerate() {
                let mut subs = Vec::with_capacity(uniform_args.len() + index_pos);
                for &u in uniform_args {
                    subs.push(shift(&mut self.signature.arena, u, 0, index_pos as u32));
                }
                for prev in 0..index_pos {
                    subs.push(
                        self.signature
                            .arena
                            .insert(Term::Variable((index_pos - 1 - prev) as u32)),
                    );
                }
                let idx_dom =
                    instantiate_telescope(&mut self.signature.arena, index_type, levels, &subs)
                        .ok_or_else(|| {
                            Unserved::Expression("mathematical match index domain")
                                .at_machine(self.entry)
                        })?;
                extended = extended.extend(idx_dom);
            }
            let mut major_domain = self.signature.arena.insert(Term::Constant {
                declaration: member.decl_index,
                levels: levels.to_vec(),
            });
            for &u in uniform_args {
                let shifted_u = shift(&mut self.signature.arena, u, 0, ni as u32);
                major_domain = self.signature.arena.insert(Term::Apply {
                    function: major_domain,
                    argument: shifted_u,
                });
            }
            for k in 0..ni {
                let i_var = self
                    .signature
                    .arena
                    .insert(Term::Variable((ni - 1 - k) as u32));
                major_domain = self.signature.arena.insert(Term::Apply {
                    function: major_domain,
                    argument: i_var,
                });
            }
            extended = extended.extend(major_domain);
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
        Ok((generalized, body, motive_sort, motive_strict))
    }

    #[allow(clippy::too_many_arguments)]
    fn build_match_application(
        &mut self,
        binders: &[Binder<'syntax>],
        matched: TableMatchExpression,
        subject_capture: arena::Handle<syntax_trees::expression::MatchSubjectCapture>,
        subject: TermHandle,
        sum: &AppliedSum,
        result: TermHandle,
        result_sort: Sort,
        recursive_definition: Option<SymbolId>,
        dependent_subject_pos: Option<usize>,
        index_positions: &[Option<usize>],
        reverted_positions: &[usize],
    ) -> Checked<(TermHandle, bool)> {
        let block_idx = sum.block;
        let member_idx = sum.member;
        let num_mutual = self.blocks[block_idx].members.len();
        let total_constructors = self.blocks[block_idx].total_constructors;
        let block_first = self.blocks[block_idx].first;

        let (unboxed_motive_body, matched_motive_body, motive_sort, motive_strict) = self
            .build_motive_body(
                binders,
                binders,
                block_idx,
                member_idx,
                &sum.levels,
                &sum.uniform_args,
                result,
                result_sort,
                dependent_subject_pos,
                index_positions,
                reverted_positions,
            )?;

        // Compute `unboxed_at_subject` in `binders` (used both for strict opening
        // and as a carrier at `motive_sort.level()` for any unmatched mutual members).
        let mut subject_motive_args = sum.index_args.clone();
        subject_motive_args.push(subject);
        let unboxed_at_subject = substitute_motive_args(
            &mut self.signature.arena,
            unboxed_motive_body,
            0,
            &subject_motive_args,
        )
        .ok_or_else(|| {
            Unserved::Expression("mathematical match motive instantiation").at_machine(self.entry)
        })?;
        let dummy_carrier = if motive_strict {
            self.signature.arena.insert(Term::Box {
                ty: unboxed_at_subject,
            })
        } else {
            unboxed_at_subject
        };
        let motive_level = motive_sort.level();
        let (dummy_ty, dummy_val) = self.dummy_type_and_value(&motive_level, dummy_carrier);

        // Build motive bodies and wrapped motive lambdas for all `M` members.
        let mut motive_bodies = Vec::with_capacity(num_mutual);
        let mut motives = Vec::with_capacity(num_mutual);
        for m in 0..num_mutual {
            let body = if m == member_idx {
                matched_motive_body
            } else {
                let m_ni = self.blocks[block_idx].members[m].num_indices;
                shift(&mut self.signature.arena, dummy_ty, 0, m_ni + 1)
            };
            motive_bodies.push(body);
            let wrapped = self
                .wrap_member_motive(block_idx, m, &sum.levels, &sum.uniform_args, body)
                .ok_or_else(|| {
                    Unserved::Expression("mathematical match motive wrapping")
                        .at_machine(self.entry)
                })?;
            motives.push(wrapped);
        }

        // Only the matched member has an active recursive target in a single-definition match.
        let mut member_targets: Vec<Option<RecursiveTargetInfo>> = vec![None; num_mutual];
        if let (Some(definition), Term::Variable(subject_db)) =
            (recursive_definition, self.signature.arena.get(subject))
        {
            member_targets[member_idx] = Some(RecursiveTargetInfo {
                definition,
                subject_pos: binders.len() - 1 - subject_db as usize,
                index_positions: index_positions.to_vec(),
                total_params: binders.len(),
                motive_strict,
                reverted_positions: reverted_positions.to_vec(),
            });
        }

        let (matched_branches, any_arm_mentions_scrutinee) = self.lower_member_branches(
            binders,
            binders,
            matched,
            subject_capture,
            sum,
            unboxed_motive_body,
            motive_strict,
            &motive_bodies,
            &member_targets,
            dependent_subject_pos,
            reverted_positions,
        )?;

        // Assemble all `K` branches in global constructor order across `0..M`.
        let mut all_branches = vec![TermHandle::default(); total_constructors as usize];
        for m in 0..num_mutual {
            let case_count = self.blocks[block_idx].members[m].cases.len();
            if m == member_idx {
                for (c, &branch) in matched_branches.iter().enumerate() {
                    let global =
                        self.blocks[block_idx].members[m].cases[c].global_ctor_index as usize;
                    all_branches[global] = branch;
                }
            } else {
                for c in 0..case_count {
                    let global =
                        self.blocks[block_idx].members[m].cases[c].global_ctor_index as usize;
                    all_branches[global] = self
                        .build_dummy_branch(
                            block_idx,
                            m,
                            c,
                            &sum.levels,
                            &sum.uniform_args,
                            &motive_bodies,
                            dummy_val,
                        )
                        .ok_or_else(|| {
                            Unserved::Expression("mathematical match dummy mutual branch")
                                .at_machine(self.entry)
                        })?;
                }
            }
        }

        let mut arguments = sum.uniform_args.clone();
        arguments.extend(motives);
        arguments.extend(all_branches);
        arguments.extend_from_slice(&sum.index_args);
        arguments.push(subject);

        let mut eliminator_levels = sum.levels.clone();
        eliminator_levels.push(motive_level);
        let eliminator = self.signature.arena.insert(Term::Constant {
            declaration: block_first + num_mutual as u32 + total_constructors + member_idx as u32,
            levels: eliminator_levels,
        });
        let application = self.signature.arena.apply_arguments(eliminator, &arguments);
        let mut lowered = if motive_strict {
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
        if matches!(self.signature.arena.get(subject_ty), Term::Two) {
            // Boolean elimination returns Type. Box a strict result at its own level
            // while computing the branches, then open the result for the caller.
            let strict = matches!(result_sort, Sort::Strict(_));
            let motive_result = if strict {
                self.signature.arena.insert(Term::Box { ty: result })
            } else {
                result
            };
            return self.named_boolean_match(
                binders,
                matched,
                subject,
                subject_ty,
                result,
                result_sort,
                strict,
                motive_result,
            );
        }
        let sum = self.applied_sum(subject_ty).ok_or_else(|| {
            Unserved::Expression("sum needs its declared inductive family").at_machine(self.entry)
        })?;

        let subject_var = match self.signature.arena.get(subject) {
            Term::Variable(index) => Some(index),
            _ => None,
        };
        let subject_pos = subject_var.map(|index| binders.len() - 1 - index as usize);

        // Identify distinct binder variables corresponding to `sum.index_args`.
        let mut index_positions: Vec<Option<usize>> = Vec::with_capacity(sum.index_args.len());
        for &idx_arg in &sum.index_args {
            let pos = match self.signature.arena.get(idx_arg) {
                Term::Variable(idx_db) => {
                    let candidate = binders.len() - 1 - idx_db as usize;
                    if Some(candidate) != subject_pos && !index_positions.contains(&Some(candidate))
                    {
                        Some(candidate)
                    } else {
                        None
                    }
                }
                _ => None,
            };
            index_positions.push(pos);
        }

        // Revert any binder after the earliest abstracted binder (`subject_pos` or any
        // `index_positions`) whose type depends on `subject_pos`, an abstracted index,
        // or an earlier reverted binder (excluding `subject_pos` and `index_positions` themselves).
        let earliest_abstracted = subject_pos
            .into_iter()
            .chain(index_positions.iter().flatten().copied())
            .min();
        let mut reverted_positions = Vec::new();
        if let Some(first_abs) = earliest_abstracted {
            for (candidate, binder) in binders.iter().enumerate().skip(first_abs + 1) {
                if Some(candidate) == subject_pos || index_positions.contains(&Some(candidate)) {
                    continue;
                }
                let candidate_ty = binder.ty;
                let depends_on_subject = subject_pos.is_some_and(|sp| {
                    candidate > sp
                        && term_mentions_var(
                            &self.signature.arena,
                            candidate_ty,
                            (candidate - 1 - sp) as u32,
                        )
                });
                let depends_on_index = index_positions.iter().flatten().any(|&ip| {
                    candidate > ip
                        && term_mentions_var(
                            &self.signature.arena,
                            candidate_ty,
                            (candidate - 1 - ip) as u32,
                        )
                });
                let depends_on_reverted = reverted_positions.iter().any(|&prev| {
                    term_mentions_var(
                        &self.signature.arena,
                        candidate_ty,
                        (candidate - 1 - prev) as u32,
                    )
                });
                if depends_on_subject || depends_on_index || depends_on_reverted {
                    reverted_positions.push(candidate);
                }
            }
        }

        let result_depends_on_subject = subject_var
            .is_some_and(|index| term_mentions_var(&self.signature.arena, result, index));
        let result_depends_on_index = index_positions.iter().flatten().any(|&ip| {
            term_mentions_var(
                &self.signature.arena,
                result,
                (binders.len() - 1 - ip) as u32,
            )
        });
        let needs_dependent =
            result_depends_on_subject || result_depends_on_index || !reverted_positions.is_empty();

        if needs_dependent && (subject_pos.is_some() || index_positions.iter().any(Option::is_some))
        {
            let sites_start = self.signature.argument_sources.sites.len();
            let binders_start = self.signature.argument_sources.binders.len();
            let (dependent_term, any_arm_mentions_scrutinee) = self.build_match_application(
                binders,
                matched,
                *subject_capture,
                subject,
                &sum,
                result,
                result_sort.clone(),
                recursive_definition,
                subject_pos,
                &index_positions,
                &reverted_positions,
            )?;
            if reverted_positions.is_empty()
                && index_positions.iter().all(Option::is_none)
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
                let empty_indices = vec![None; sum.index_args.len()];
                let (constant_term, _) = self.build_match_application(
                    binders,
                    matched,
                    *subject_capture,
                    subject,
                    &sum,
                    result,
                    result_sort,
                    recursive_definition,
                    None,
                    &empty_indices,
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

        let empty_indices = vec![None; sum.index_args.len()];
        let (constant_term, _) = self.build_match_application(
            binders,
            matched,
            *subject_capture,
            subject,
            &sum,
            result,
            result_sort,
            recursive_definition,
            None,
            &empty_indices,
            &[],
        )?;
        Ok(constant_term)
    }

    /// Elaborate a strongly connected component of `S >= 2` mutually recursive
    /// mathematical `let` definitions simultaneously over a shared mutual
    /// inductive block via its native recursors `I_m.rec`.
    pub(super) fn elaborate_mutual_group(
        &mut self,
        group: &[(
            SymbolId,
            arena::Handle<syntax_trees::item::MathematicalDefinition>,
        )],
    ) -> Checked<()> {
        let syntax = self.context.syntax;
        let expressions = &syntax.expressions;

        struct PreparedMutualDef<'syntax> {
            symbol: SymbolId,
            name: &'syntax str,
            layout: std::ops::Range<usize>,
            level_arity: u32,
            levels_syms: Vec<SymbolId>,
            sort_binders_saved: Vec<(SymbolId, Level)>,
            domains: Vec<TermHandle>,
            binders: Vec<Binder<'syntax>>,
            result: TermHandle,
            result_sort: Sort,
            matched: TableMatchExpression,
            subject_capture: arena::Handle<syntax_trees::expression::MatchSubjectCapture>,
            subject_pos: usize,
            sum: AppliedSum,
            index_positions: Vec<Option<usize>>,
            reverted_positions: Vec<usize>,
        }

        let mut prepared: Vec<PreparedMutualDef<'syntax>> = Vec::with_capacity(group.len());
        let mut shared_block: Option<usize> = None;
        let mut shared_level_arity: Option<u32> = None;

        for &(symbol, handle) in group {
            let definition = syntax.root_mathematical_definition(handle);
            let MathematicalDefinitionBody::Definition(body) = definition.body else {
                return Err(Unserved::Expression(
                    "mutually recursive mathematical definitions must have match bodies",
                )
                .at_machine(self.entry));
            };
            let ExpressionNode::Match(matched) = expressions.expression(body) else {
                return Err(Unserved::Expression(
                    "mutually recursive mathematical definitions must structurally match a mutual inductive family",
                )
                .at_machine(self.entry));
            };
            let [subject_capture] = expressions.match_captures(*matched) else {
                return Err(
                    Unserved::Expression("mathematical match needs one inductive subject")
                        .at_machine(self.entry),
                );
            };
            let parameters = syntax.items.mathematical_parameters(definition.parameters);
            let generics_params = syntax.items.type_parameters(definition.type_parameters);
            let mut binders = Vec::with_capacity(parameters.len());
            self.levels.clear();
            self.sort_binders.clear();
            self.scope = None;
            let mut domains = Vec::new();
            let layout = self
                .parameters(&mut binders, &mut domains, generics_params)
                .ok_or_else(|| {
                    Unserved::Type("named implication static parameters").at_machine(self.entry)
                })?;
            let level_arity = u32::try_from(self.levels.len()).map_err(|_| {
                Unserved::Type("named implication level arity").at_machine(self.entry)
            })?;
            if let Some(expected_la) = shared_level_arity {
                if level_arity != expected_la {
                    return Err(Unserved::Expression(
                        "mutually recursive mathematical definitions must share universe parameters",
                    )
                    .at_machine(self.entry));
                }
            } else {
                shared_level_arity = Some(level_arity);
            }
            domains.extend(self.domains(&mut binders, parameters).ok_or_else(|| {
                Unserved::Type("named implication parameter domain").at_machine(self.entry)
            })?);
            let result = self
                .ty(&mut binders, definition.result)
                .ok_or_else(|| Unserved::Type("named implication result").at_machine(self.entry))?;

            let subject_expr = expressions.match_subject(*subject_capture).subject;
            let subject = self.term(&binders, subject_expr, None, None)?;
            let Term::Variable(subject_db) = self.signature.arena.get(subject) else {
                return Err(Unserved::Expression(
                    "mutually recursive mathematical match must scrutinize a parameter",
                )
                .at_machine(self.entry));
            };
            let subject_pos = binders.len() - 1 - subject_db as usize;
            let kernel_context = self.kernel_context(&binders).ok_or_else(|| {
                Unserved::Expression("mathematical match context").at_machine(self.entry)
            })?;
            let subject_ty = mathematical_kernel::infer_type(
                &mut self.signature.arena,
                &kernel_context,
                subject,
                &mut Default::default(),
            )
            .and_then(|ty| {
                mathematical_kernel::weak_head_normalize(
                    &mut self.signature.arena,
                    kernel_context.signature(),
                    ty,
                    &mut Default::default(),
                )
            })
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
            let sum = self.applied_sum(subject_ty).ok_or_else(|| {
                Unserved::Expression(
                    "mutually recursive mathematical match must scrutinize a mutual inductive family",
                )
                .at_machine(self.entry)
            })?;
            if let Some(existing_block) = shared_block {
                if sum.block != existing_block {
                    return Err(Unserved::Expression(
                        "mutually recursive mathematical definitions must match members of the same inductive block",
                    )
                    .at_machine(self.entry));
                }
            } else {
                shared_block = Some(sum.block);
            }
            if prepared.iter().any(|other| other.sum.member == sum.member) {
                return Err(Unserved::Expression(
                    "mutually recursive mathematical definitions cannot match the same inductive member twice",
                )
                .at_machine(self.entry));
            }
            let mut index_positions = Vec::with_capacity(sum.index_args.len());
            for &idx_arg in &sum.index_args {
                let pos = match self.signature.arena.get(idx_arg) {
                    Term::Variable(idx_db) => {
                        let candidate = binders.len() - 1 - idx_db as usize;
                        if candidate != subject_pos && !index_positions.contains(&Some(candidate)) {
                            Some(candidate)
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                index_positions.push(pos);
            }

            prepared.push(PreparedMutualDef {
                symbol,
                name: definition.name.as_str(syntax),
                layout,
                level_arity,
                levels_syms: self.levels.clone(),
                sort_binders_saved: self.sort_binders.clone(),
                domains,
                binders,
                result,
                result_sort,
                matched: *matched,
                subject_capture: *subject_capture,
                subject_pos,
                sum,
                index_positions,
                reverted_positions: Vec::new(),
            });
        }

        let block_idx = shared_block.ok_or_else(|| {
            Unserved::Expression("empty mutual definition group").at_machine(self.entry)
        })?;
        let num_mutual = self.blocks[block_idx].members.len();
        let total_constructors = self.blocks[block_idx].total_constructors;
        let block_first = self.blocks[block_idx].first;
        if num_mutual < 2 {
            return Err(Unserved::Expression(
                "mutually recursive mathematical definitions require a mutually recursive inductive family",
            )
            .at_machine(self.entry));
        }

        // Compute the shared prefix length across all definitions in the SCC:
        // every parameter before the earliest subject/index parameter across all members.
        let shared_len = prepared
            .iter()
            .map(|item| {
                item.index_positions
                    .iter()
                    .flatten()
                    .copied()
                    .chain(std::iter::once(item.subject_pos))
                    .min()
                    .unwrap_or(0)
            })
            .min()
            .unwrap_or(0);

        // Verify all members have identical shared prefix parameter types, levels, and uniform args.
        let shared_binders = prepared[0].binders[..shared_len].to_vec();
        let shared_uniform_levels = prepared[0].sum.levels.clone();
        // Shift `uniform_args` from `prepared[0].binders` back down to `shared_binders`.
        let extra_0 = (prepared[0].binders.len() - shared_len) as u32;
        let shared_uniform_args: Vec<TermHandle> = prepared[0]
            .sum
            .uniform_args
            .iter()
            .map(|&arg| {
                remap_free_vars(&mut self.signature.arena, arg, 0, &|v| {
                    v.saturating_sub(extra_0)
                })
            })
            .collect();

        for item in &mut prepared {
            if item.binders.len() < shared_len {
                return Err(Unserved::Expression(
                    "mutually recursive mathematical definitions must share their outer parameters",
                )
                .at_machine(self.entry));
            }
            for pos in 0..shared_len {
                if item.binders[pos].ty != shared_binders[pos].ty {
                    return Err(Unserved::Expression(
                        "mutually recursive mathematical definitions must share matching outer parameter types",
                    )
                    .at_machine(self.entry));
                }
            }
            if item.sum.levels != shared_uniform_levels {
                return Err(Unserved::Expression(
                    "mutually recursive mathematical definitions must share inductive universe levels",
                )
                .at_machine(self.entry));
            }
            // Any parameter at index >= shared_len other than subject and abstracted indices
            // is reverted into the motive.
            for pos in shared_len..item.binders.len() {
                if pos != item.subject_pos && !item.index_positions.contains(&Some(pos)) {
                    item.reverted_positions.push(pos);
                }
            }
        }

        // Build each covered member's motive in `shared_binders` and verify all share one motive level.
        let mut unboxed_motive_bodies: Vec<Option<TermHandle>> = vec![None; num_mutual];
        let mut matched_motive_bodies: Vec<Option<TermHandle>> = vec![None; num_mutual];
        let mut motive_strict_flags: Vec<bool> = vec![false; num_mutual];
        let mut shared_motive_level: Option<Level> = None;
        let mut first_carrier_for_dummy: Option<TermHandle> = None;

        for item in &prepared {
            *self.levels = item.levels_syms.clone();
            *self.sort_binders = item.sort_binders_saved.clone();
            let (unboxed_body, boxed_body, motive_sort, motive_strict) = self.build_motive_body(
                &shared_binders,
                &item.binders,
                block_idx,
                item.sum.member,
                &shared_uniform_levels,
                &shared_uniform_args,
                item.result,
                item.result_sort.clone(),
                Some(item.subject_pos),
                &item.index_positions,
                &item.reverted_positions,
            )?;
            let lvl = motive_sort.level();
            if let Some(ref existing) = shared_motive_level {
                if *existing != lvl {
                    return Err(Unserved::Expression(
                        "mutually recursive mathematical definitions must target the same motive universe level",
                    )
                    .at_machine(self.entry));
                }
            } else {
                shared_motive_level = Some(lvl);
            }
            if first_carrier_for_dummy.is_none() {
                let mut dummy_args = Vec::new();
                for &idx_arg in &item.sum.index_args {
                    let extra = (item.binders.len() - shared_len) as u32;
                    dummy_args.push(remap_free_vars(
                        &mut self.signature.arena,
                        idx_arg,
                        0,
                        &|v| v.saturating_sub(extra),
                    ));
                }
                first_carrier_for_dummy = Some(boxed_body);
            }
            unboxed_motive_bodies[item.sum.member] = Some(unboxed_body);
            matched_motive_bodies[item.sum.member] = Some(boxed_body);
            motive_strict_flags[item.sum.member] = motive_strict;
        }

        let motive_level = shared_motive_level.unwrap_or(Level::Constant(0));
        let dummy_carrier =
            first_carrier_for_dummy.unwrap_or_else(|| self.signature.arena.insert(Term::Two));
        let (dummy_ty, dummy_val) = self.dummy_type_and_value(&motive_level, dummy_carrier);

        let mut motive_bodies = Vec::with_capacity(num_mutual);
        let mut motives = Vec::with_capacity(num_mutual);
        for m in 0..num_mutual {
            let body = if let Some(b) = matched_motive_bodies[m] {
                b
            } else {
                let m_ni = self.blocks[block_idx].members[m].num_indices;
                shift(&mut self.signature.arena, dummy_ty, 0, m_ni + 1)
            };
            motive_bodies.push(body);
            let wrapped = self
                .wrap_member_motive(
                    block_idx,
                    m,
                    &shared_uniform_levels,
                    &shared_uniform_args,
                    body,
                )
                .ok_or_else(|| {
                    Unserved::Expression("mathematical match motive wrapping")
                        .at_machine(self.entry)
                })?;
            motives.push(wrapped);
        }

        // Build recursive target descriptors for every covered member so arms of ANY
        // definition in the SCC can call ANY partner definition in the SCC on its
        // matching recursive field!
        let mut member_targets: Vec<Option<RecursiveTargetInfo>> = vec![None; num_mutual];
        for item in &prepared {
            member_targets[item.sum.member] = Some(RecursiveTargetInfo {
                definition: item.symbol,
                subject_pos: item.subject_pos,
                index_positions: item.index_positions.clone(),
                total_params: item.binders.len(),
                motive_strict: motive_strict_flags[item.sum.member],
                reverted_positions: item.reverted_positions.clone(),
            });
        }

        self.active_mutual = prepared
            .iter()
            .map(|item| ActiveMutualEntry {
                symbol: item.symbol,
                layout: item.layout.clone(),
            })
            .collect();

        // Lower all `K` branches in `shared_binders`.
        let mut all_branches = vec![TermHandle::default(); total_constructors as usize];
        for m in 0..num_mutual {
            if let Some(item) = prepared.iter().find(|it| it.sum.member == m) {
                self.current_definition = item.symbol;
                self.current_layout = item.layout.clone();
                *self.levels = item.levels_syms.clone();
                *self.sort_binders = item.sort_binders_saved.clone();
                let shared_sum = AppliedSum {
                    block: block_idx,
                    member: m,
                    symbol: item.sum.symbol,
                    decl_index: item.sum.decl_index,
                    uniform_args: shared_uniform_args.clone(),
                    index_args: Vec::new(),
                    levels: shared_uniform_levels.clone(),
                };
                // Give each arm's outer binders this member's parameter symbols/names
                // for positions `0..shared_len` so references to shared parameters resolve!
                let member_shared_binders = item.binders[..shared_len].to_vec();
                let (member_branches, _) = self.lower_member_branches(
                    &member_shared_binders,
                    &item.binders,
                    item.matched,
                    item.subject_capture,
                    &shared_sum,
                    unboxed_motive_bodies[m].expect("covered member motive"),
                    motive_strict_flags[m],
                    &motive_bodies,
                    &member_targets,
                    Some(item.subject_pos),
                    &item.reverted_positions,
                )?;
                for (c, &branch) in member_branches.iter().enumerate() {
                    let global =
                        self.blocks[block_idx].members[m].cases[c].global_ctor_index as usize;
                    all_branches[global] = branch;
                }
            } else {
                let case_count = self.blocks[block_idx].members[m].cases.len();
                for c in 0..case_count {
                    let global =
                        self.blocks[block_idx].members[m].cases[c].global_ctor_index as usize;
                    all_branches[global] = self
                        .build_dummy_branch(
                            block_idx,
                            m,
                            c,
                            &shared_uniform_levels,
                            &shared_uniform_args,
                            &motive_bodies,
                            dummy_val,
                        )
                        .ok_or_else(|| {
                            Unserved::Expression("mathematical match dummy mutual branch")
                                .at_machine(self.entry)
                        })?;
                }
            }
        }
        self.active_mutual.clear();

        // Emit one kernel `Declaration::definition` per definition in the SCC,
        // each applying `I_{m}.rec` directly to the shared motives and branches!
        for item in prepared {
            let extra_binders = (item.binders.len() - shared_len) as u32;
            let mut arguments = Vec::with_capacity(
                shared_uniform_args.len()
                    + motives.len()
                    + all_branches.len()
                    + item.sum.index_args.len()
                    + 1,
            );
            for &u in &shared_uniform_args {
                arguments.push(shift(&mut self.signature.arena, u, 0, extra_binders));
            }
            for &mot in &motives {
                arguments.push(shift(&mut self.signature.arena, mot, 0, extra_binders));
            }
            for &br in &all_branches {
                arguments.push(shift(&mut self.signature.arena, br, 0, extra_binders));
            }
            arguments.extend_from_slice(&item.sum.index_args);
            let subject_var = self.signature.arena.insert(Term::Variable(
                u32::try_from(item.binders.len() - 1 - item.subject_pos).map_err(|_| {
                    Unserved::Expression("mathematical match subject variable")
                        .at_machine(self.entry)
                })?,
            ));
            arguments.push(subject_var);

            let mut eliminator_levels = shared_uniform_levels.clone();
            eliminator_levels.push(motive_level.clone());
            let eliminator = self.signature.arena.insert(Term::Constant {
                declaration: block_first
                    + num_mutual as u32
                    + total_constructors
                    + item.sum.member as u32,
                levels: eliminator_levels,
            });
            let application = self.signature.arena.apply_arguments(eliminator, &arguments);
            let mut body_term = if motive_strict_flags[item.sum.member] {
                let mut subject_motive_args = item.sum.index_args.clone();
                subject_motive_args.push(subject_var);
                let unboxed_at_subject = substitute_motive_args(
                    &mut self.signature.arena,
                    unboxed_motive_bodies[item.sum.member].expect("covered member motive"),
                    extra_binders,
                    &subject_motive_args,
                )
                .ok_or_else(|| {
                    Unserved::Expression("mathematical match strict opening").at_machine(self.entry)
                })?;
                let boxed_at_subject = self.signature.arena.insert(Term::Box {
                    ty: unboxed_at_subject,
                });
                self.open_strict_result(unboxed_at_subject, boxed_at_subject, application)
            } else {
                application
            };
            if !item.reverted_positions.is_empty() {
                let mut reverted_args = Vec::with_capacity(item.reverted_positions.len());
                for &orig_pos in &item.reverted_positions {
                    let db = u32::try_from(item.binders.len() - 1 - orig_pos).map_err(|_| {
                        Unserved::Expression("mathematical match binder count")
                            .at_machine(self.entry)
                    })?;
                    reverted_args.push(self.signature.arena.insert(Term::Variable(db)));
                }
                body_term = self
                    .signature
                    .arena
                    .apply_arguments(body_term, &reverted_args);
            }

            let mut result_ty = item.result;
            for domain in item.domains.into_iter().rev() {
                result_ty = self.signature.arena.insert(Term::Pi {
                    domain,
                    codomain: result_ty,
                });
                body_term = self.signature.arena.insert(Term::Lambda {
                    domain,
                    body: body_term,
                });
            }

            let declaration_position = self.signature.declarations.len();
            let index = u32::try_from(declaration_position).map_err(|_| {
                Unserved::Type("named implication declaration index").at_machine(self.entry)
            })?;
            let position = self
                .definitions
                .binary_search_by_key(&item.symbol, |row| row.0)
                .map_err(|_| Unserved::Type("named implication symbol").at_machine(self.entry))?;
            self.definitions[position].1 = Some(Definition {
                index,
                layout: item.layout,
            });
            self.signature.declarations.push(Declaration::definition(
                item.level_arity,
                result_ty,
                body_term,
            ));
            self.signature.entries.push(SignatureEntry {
                name: item.name.into(),
                kind: SignatureEntryKind::Function {
                    machine: SymbolHandle::from_parts(item.symbol.raw(), 1),
                    cases: None,
                },
            });
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn build_boolean_match(
        &mut self,
        binders: &[Binder<'syntax>],
        matched: TableMatchExpression,
        subject: TermHandle,
        subject_ty: TermHandle,
        result: TermHandle,
        result_sort: Sort,
        strict: bool,
        motive_result: TermHandle,
        dependent_subject_pos: Option<usize>,
        reverted_positions: &[usize],
    ) -> Checked<(TermHandle, bool)> {
        let syntax = self.context.syntax;
        let expressions = &syntax.expressions;
        let dependent = dependent_subject_pos.is_some();
        let (unboxed_motive_body, motive_body, _motive_sort, motive_strict) =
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

        let mut zero_arm: Option<ExpressionHandle> = None;
        let mut one_arm: Option<ExpressionHandle> = None;
        for arm in expressions.match_arms(matched.arms) {
            if arm.guard.is_valid() {
                return Err(Unserved::Expression(
                    "mathematical Boolean match needs unguarded arms",
                )
                .at_machine(self.entry));
            }
            let pattern = match expressions.match_patterns(arm.patterns) {
                [] => MatchPattern::Wildcard,
                [single] => *single,
                _ => {
                    return Err(Unserved::Expression(
                        "mathematical Boolean match needs one pattern per arm",
                    )
                    .at_machine(self.entry));
                }
            };
            match pattern {
                MatchPattern::Value(expr_handle) => match expressions.expression(expr_handle) {
                    ExpressionNode::Boolean(false) => {
                        if zero_arm.is_some() {
                            return Err(Unserved::Expression(
                                "mathematical Boolean match repeats the false arm",
                            )
                            .at_machine(self.entry));
                        }
                        zero_arm = Some(arm.value);
                    }
                    ExpressionNode::Boolean(true) => {
                        if one_arm.is_some() {
                            return Err(Unserved::Expression(
                                "mathematical Boolean match repeats the true arm",
                            )
                            .at_machine(self.entry));
                        }
                        one_arm = Some(arm.value);
                    }
                    _ => {
                        return Err(Unserved::Expression(
                            "mathematical Boolean match needs boolean literal or wildcard arms",
                        )
                        .at_machine(self.entry));
                    }
                },
                MatchPattern::Wildcard => {
                    if zero_arm.is_some() && one_arm.is_some() {
                        return Err(Unserved::Expression(
                            "mathematical Boolean match has a redundant wildcard arm",
                        )
                        .at_machine(self.entry));
                    }
                    if zero_arm.is_none() {
                        zero_arm = Some(arm.value);
                    }
                    if one_arm.is_none() {
                        one_arm = Some(arm.value);
                    }
                }
                MatchPattern::Destructure(_) => {
                    return Err(Unserved::Expression(
                        "mathematical Boolean match needs boolean literal or wildcard arms",
                    )
                    .at_machine(self.entry));
                }
            }
        }
        let zero_expr = zero_arm.ok_or_else(|| {
            Unserved::Expression("mathematical Boolean match omits the false arm")
                .at_machine(self.entry)
        })?;
        let one_expr = one_arm.ok_or_else(|| {
            Unserved::Expression("mathematical Boolean match omits the true arm")
                .at_machine(self.entry)
        })?;

        let mut any_arm_mentions_scrutinee = false;
        let mut lower_branch =
            |truth_value: bool, arm_expr: ExpressionHandle| -> Checked<TermHandle> {
                let saved_scope = self.scope;
                let mut under_case = binders.to_vec();
                let (spec_pi_type, arm_type) = if dependent {
                    let ctor_term = self.signature.arena.insert(if truth_value {
                        Term::TwoOne
                    } else {
                        Term::TwoZero
                    });
                    let spec_pi = mathematical_kernel::substitute(
                        &mut self.signature.arena,
                        unboxed_motive_body,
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
                    (result, result)
                };
                let body_result = self.term(&under_case, arm_expr, Some(arm_type), None);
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
                for binder in under_case[binders.len()..].iter().rev() {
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
                Ok(body)
            };

        let zero_branch = lower_branch(false, zero_expr)?;
        let one_branch = lower_branch(true, one_expr)?;
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: subject_ty,
            body: motive_body,
        });
        let application = self.signature.arena.insert(Term::CaseTwo {
            motive,
            zero_branch,
            one_branch,
            scrutinee: subject,
        });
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

    #[allow(clippy::too_many_arguments)]
    fn named_boolean_match(
        &mut self,
        binders: &[Binder<'syntax>],
        matched: TableMatchExpression,
        subject: TermHandle,
        subject_ty: TermHandle,
        result: TermHandle,
        result_sort: Sort,
        strict: bool,
        motive_result: TermHandle,
    ) -> Checked<TermHandle> {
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
            let (dependent_term, any_arm_mentions_scrutinee) = self.build_boolean_match(
                binders,
                matched,
                subject,
                subject_ty,
                result,
                result_sort.clone(),
                strict,
                motive_result,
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
                let (constant_term, _) = self.build_boolean_match(
                    binders,
                    matched,
                    subject,
                    subject_ty,
                    result,
                    result_sort,
                    strict,
                    motive_result,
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

        let (constant_term, _) = self.build_boolean_match(
            binders,
            matched,
            subject,
            subject_ty,
            result,
            result_sort,
            strict,
            motive_result,
            None,
            &[],
        )?;
        Ok(constant_term)
    }

    pub(super) fn named_recursive_call(
        &mut self,
        binders: &[Binder<'syntax>],
        callee_symbol: SymbolId,
        static_arguments: &[StaticMachineArgument],
        call: &TableCallExpression,
    ) -> Checked<TermHandle> {
        let layout_range = if callee_symbol == self.current_definition {
            self.current_layout.clone()
        } else {
            self.active_mutual
                .iter()
                .find(|entry| entry.symbol == callee_symbol)
                .map(|entry| entry.layout.clone())
                .ok_or_else(|| {
                    Unserved::Expression(
                        "recursive mathematical call targets an unguarded mutual definition",
                    )
                    .at_machine(self.entry)
                })?
        };
        let (universes, mut arguments) = self
            .instantiate_layout(binders, layout_range, static_arguments)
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
                ref index_positions,
                ref child_indices,
                field,
                parameters,
                strict,
                ref reverted,
            } = binder.kind
            else {
                continue;
            };
            if definition != callee_symbol || arguments.len() != parameters {
                continue;
            }
            let mut all_match = true;
            for (arg_pos, &argument) in arguments.iter().enumerate() {
                if reverted.contains(&arg_pos) {
                    continue;
                }
                if arg_pos == subject {
                    let expected_db = binders.len() - 1 - field;
                    if !matches!(
                        self.signature.arena.get(argument),
                        Term::Variable(v) if v as usize == expected_db
                    ) {
                        all_match = false;
                        break;
                    }
                    continue;
                }
                if let Some(idx_k) = index_positions.iter().position(|&p| p == Some(arg_pos)) {
                    let expected_child_idx = shift(
                        &mut self.signature.arena,
                        child_indices[idx_k],
                        0,
                        distance as u32,
                    );
                    if argument != expected_child_idx {
                        let equal = self.checked_kernel_context(binders).is_some_and(|ctx| {
                            let mut budget = Default::default();
                            mathematical_kernel::infer_type(
                                &mut self.signature.arena,
                                &ctx,
                                expected_child_idx,
                                &mut budget,
                            )
                            .and_then(|ty| {
                                mathematical_kernel::convertible(
                                    &mut self.signature.arena,
                                    &ctx,
                                    argument,
                                    expected_child_idx,
                                    ty,
                                    &mut budget,
                                )
                            })
                            .unwrap_or(false)
                        });
                        if !equal {
                            all_match = false;
                            break;
                        }
                    }
                    continue;
                }
                let expected_db = binders.len() - 1 - arg_pos;
                if !matches!(
                    self.signature.arena.get(argument),
                    Term::Variable(v) if v as usize == expected_db
                ) {
                    all_match = false;
                    break;
                }
            }
            if all_match {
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

#[derive(Clone)]
struct RecursiveTargetInfo {
    definition: SymbolId,
    subject_pos: usize,
    index_positions: Vec<Option<usize>>,
    total_params: usize,
    motive_strict: bool,
    reverted_positions: Vec<usize>,
}
