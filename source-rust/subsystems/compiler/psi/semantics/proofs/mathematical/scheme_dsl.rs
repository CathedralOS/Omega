// Named-binder syntax DSL that lowers readable theorem and assumption schemes into de Bruijn `TermArena` nodes.

use super::signature::Declaration;
use super::term::{Level, Sort, Term, TermArena, TermHandle};

/// Compact handle into a [`SyntaxArena`] node vector.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Syntax(u32);

enum SyntaxNode {
    Variable(&'static str),
    Sort(Sort),
    Pi(&'static str, Syntax, Syntax),
    Lambda(&'static str, Syntax, Syntax),
    Apply(Syntax, Syntax),
    Sigma(&'static str, Syntax, Syntax),
    Pair(Syntax, Syntax),
    Fst(Syntax),
    Snd(Syntax),
    Id(Syntax, Syntax, Syntax),
    Refl(Syntax, Syntax),
    IdEliminate(Syntax, Syntax, Syntax, Syntax),
    Squash(Syntax),
    SquashIntro(Syntax, Syntax),
    Boxed(Syntax),
    BoxIntro(Syntax, Syntax),
    BoxEliminate(Syntax, Syntax, Syntax),
    Scheme {
        declaration: u32,
        levels_start: u32,
        levels_len: u32,
    },
    Two,
    CaseTwo(Syntax, Syntax, Syntax, Syntax),
}

/// Flat arena for constructing named-binder scheme syntax without per-node heap allocations.
#[derive(Default)]
pub struct SyntaxArena {
    nodes: Vec<SyntaxNode>,
    levels: Vec<Level>,
}

impl SyntaxArena {
    pub fn new() -> Self {
        Self::default()
    }

    /// Discards previously constructed syntax nodes while retaining backing capacity.
    pub fn clear(&mut self) {
        self.nodes.clear();
        self.levels.clear();
    }

    fn push(&mut self, node: SyntaxNode) -> Syntax {
        let index = u32::try_from(self.nodes.len()).expect("scheme syntax arena overflow");
        self.nodes.push(node);
        Syntax(index)
    }

    /// Binds the same `binders` around a statement and its proof without cloning
    /// the binder syntax trees.
    pub(crate) fn theorem(
        &self,
        arena: &mut TermArena,
        level_arity: u32,
        binders: &[(&'static str, Syntax)],
        statement: Syntax,
        body: Syntax,
    ) -> Declaration {
        let mut scope = Vec::with_capacity(binders.len());
        let mut domains = Vec::with_capacity(binders.len());
        for &(name, domain) in binders {
            domains.push(self.build(arena, &mut scope, domain));
            scope.push(name);
        }
        let mut type_term = self.build(arena, &mut scope, statement);
        let mut proof = self.build(arena, &mut scope, body);
        for &domain in domains.iter().rev() {
            type_term = arena.insert(Term::Pi {
                domain,
                codomain: type_term,
            });
            proof = arena.insert(Term::Lambda {
                domain,
                body: proof,
            });
        }
        Declaration::definition(level_arity, type_term, proof)
    }

    pub(crate) fn assume(
        &self,
        arena: &mut TermArena,
        level_arity: u32,
        statement: Syntax,
    ) -> Declaration {
        Declaration::assumption(level_arity, self.build(arena, &mut Vec::new(), statement))
    }

    pub fn build(
        &self,
        arena: &mut TermArena,
        scope: &mut Vec<&'static str>,
        syntax: Syntax,
    ) -> TermHandle {
        match &self.nodes[syntax.0 as usize] {
            SyntaxNode::Variable(name) => {
                let position = scope
                    .iter()
                    .rposition(|bound| bound == name)
                    .unwrap_or_else(|| panic!("unbound scheme variable {name}"));
                let index = scope.len() - 1 - position;
                arena.insert(Term::Variable(index as u32))
            }
            SyntaxNode::Sort(sort) => arena.insert(Term::Sort(sort.clone())),
            SyntaxNode::Pi(name, domain, codomain) => {
                let domain = self.build(arena, scope, *domain);
                scope.push(name);
                let codomain = self.build(arena, scope, *codomain);
                scope.pop();
                arena.insert(Term::Pi { domain, codomain })
            }
            SyntaxNode::Sigma(name, domain, codomain) => {
                let domain = self.build(arena, scope, *domain);
                scope.push(name);
                let codomain = self.build(arena, scope, *codomain);
                scope.pop();
                arena.insert(Term::Sigma { domain, codomain })
            }
            SyntaxNode::Lambda(name, domain, body) => {
                let domain = self.build(arena, scope, *domain);
                scope.push(name);
                let body = self.build(arena, scope, *body);
                scope.pop();
                arena.insert(Term::Lambda { domain, body })
            }
            SyntaxNode::Apply(function, argument) => {
                let function = self.build(arena, scope, *function);
                let argument = self.build(arena, scope, *argument);
                arena.insert(Term::Apply { function, argument })
            }
            SyntaxNode::Pair(first, second) => {
                let first = self.build(arena, scope, *first);
                let second = self.build(arena, scope, *second);
                arena.insert(Term::Pair { first, second })
            }
            SyntaxNode::Fst(pair) => {
                let pair = self.build(arena, scope, *pair);
                arena.insert(Term::Fst { pair })
            }
            SyntaxNode::Snd(pair) => {
                let pair = self.build(arena, scope, *pair);
                arena.insert(Term::Snd { pair })
            }
            SyntaxNode::Id(ty, left, right) => {
                let ty = self.build(arena, scope, *ty);
                let left = self.build(arena, scope, *left);
                let right = self.build(arena, scope, *right);
                arena.insert(Term::Id { ty, left, right })
            }
            SyntaxNode::Refl(ty, value) => {
                let ty = self.build(arena, scope, *ty);
                let value = self.build(arena, scope, *value);
                arena.insert(Term::Refl { ty, value })
            }
            SyntaxNode::IdEliminate(motive, base, endpoint, proof) => {
                let motive = self.build(arena, scope, *motive);
                let base = self.build(arena, scope, *base);
                let endpoint = self.build(arena, scope, *endpoint);
                let proof = self.build(arena, scope, *proof);
                arena.insert(Term::IdEliminate {
                    motive,
                    base,
                    endpoint,
                    proof,
                })
            }
            SyntaxNode::Squash(ty) => {
                let ty = self.build(arena, scope, *ty);
                arena.insert(Term::Squash { ty })
            }
            SyntaxNode::SquashIntro(ty, value) => {
                let ty = self.build(arena, scope, *ty);
                let value = self.build(arena, scope, *value);
                arena.insert(Term::SquashIntro { ty, value })
            }
            SyntaxNode::Boxed(ty) => {
                let ty = self.build(arena, scope, *ty);
                arena.insert(Term::Box { ty })
            }
            SyntaxNode::BoxIntro(ty, value) => {
                let ty = self.build(arena, scope, *ty);
                let value = self.build(arena, scope, *value);
                arena.insert(Term::BoxIntro { ty, value })
            }
            SyntaxNode::BoxEliminate(motive, body, scrutinee) => {
                let motive = self.build(arena, scope, *motive);
                let body = self.build(arena, scope, *body);
                let scrutinee = self.build(arena, scope, *scrutinee);
                arena.insert(Term::BoxEliminate {
                    motive,
                    body,
                    scrutinee,
                })
            }
            SyntaxNode::Scheme {
                declaration,
                levels_start,
                levels_len,
            } => {
                let start = *levels_start as usize;
                let end = start + *levels_len as usize;
                arena.insert(Term::Constant {
                    declaration: *declaration,
                    levels: self.levels[start..end].to_vec(),
                })
            }
            SyntaxNode::Two => arena.insert(Term::Two),
            SyntaxNode::CaseTwo(motive, zero_branch, one_branch, scrutinee) => {
                let motive = self.build(arena, scope, *motive);
                let zero_branch = self.build(arena, scope, *zero_branch);
                let one_branch = self.build(arena, scope, *one_branch);
                let scrutinee = self.build(arena, scope, *scrutinee);
                arena.insert(Term::CaseTwo {
                    motive,
                    zero_branch,
                    one_branch,
                    scrutinee,
                })
            }
        }
    }

    pub fn v(&mut self, name: &'static str) -> Syntax {
        self.push(SyntaxNode::Variable(name))
    }

    pub fn sort(&mut self, level: Level) -> Syntax {
        self.push(SyntaxNode::Sort(Sort::Type(level)))
    }

    pub(crate) fn ty(&mut self, parameter: u32) -> Syntax {
        self.sort(Level::Parameter(parameter))
    }

    pub(crate) fn strict(&mut self, parameter: u32) -> Syntax {
        self.push(SyntaxNode::Sort(Sort::Strict(Level::Parameter(parameter))))
    }

    pub(crate) fn app(&mut self, function: Syntax, argument: Syntax) -> Syntax {
        self.push(SyntaxNode::Apply(function, argument))
    }

    pub fn apps(
        &mut self,
        function: Syntax,
        arguments: impl IntoIterator<Item = Syntax>,
    ) -> Syntax {
        arguments
            .into_iter()
            .fold(function, |acc, arg| self.app(acc, arg))
    }

    pub fn pi(&mut self, name: &'static str, domain: Syntax, codomain: Syntax) -> Syntax {
        self.push(SyntaxNode::Pi(name, domain, codomain))
    }

    pub fn pis<I>(&mut self, binders: I, body: Syntax) -> Syntax
    where
        I: IntoIterator<Item = (&'static str, Syntax)>,
        I::IntoIter: DoubleEndedIterator,
    {
        binders
            .into_iter()
            .rev()
            .fold(body, |inner, (name, domain)| self.pi(name, domain, inner))
    }

    pub(crate) fn lams<I>(&mut self, binders: I, body: Syntax) -> Syntax
    where
        I: IntoIterator<Item = (&'static str, Syntax)>,
        I::IntoIter: DoubleEndedIterator,
    {
        binders
            .into_iter()
            .rev()
            .fold(body, |inner, (name, domain)| self.lam(name, domain, inner))
    }

    pub fn lam(&mut self, name: &'static str, domain: Syntax, body: Syntax) -> Syntax {
        self.push(SyntaxNode::Lambda(name, domain, body))
    }

    pub fn sigma(&mut self, name: &'static str, domain: Syntax, codomain: Syntax) -> Syntax {
        self.push(SyntaxNode::Sigma(name, domain, codomain))
    }

    pub(crate) fn pair(&mut self, first: Syntax, second: Syntax) -> Syntax {
        self.push(SyntaxNode::Pair(first, second))
    }

    pub fn fst(&mut self, pair: Syntax) -> Syntax {
        self.push(SyntaxNode::Fst(pair))
    }

    pub fn snd(&mut self, pair: Syntax) -> Syntax {
        self.push(SyntaxNode::Snd(pair))
    }

    pub fn id(&mut self, type_term: Syntax, left: Syntax, right: Syntax) -> Syntax {
        self.push(SyntaxNode::Id(type_term, left, right))
    }

    pub(crate) fn refl(&mut self, type_term: Syntax, value: Syntax) -> Syntax {
        self.push(SyntaxNode::Refl(type_term, value))
    }

    pub(crate) fn jelim(
        &mut self,
        motive: Syntax,
        base: Syntax,
        endpoint: Syntax,
        proof: Syntax,
    ) -> Syntax {
        self.push(SyntaxNode::IdEliminate(motive, base, endpoint, proof))
    }

    pub(crate) fn squash(&mut self, type_term: Syntax) -> Syntax {
        self.push(SyntaxNode::Squash(type_term))
    }

    pub(crate) fn squash_intro(&mut self, type_term: Syntax, value: Syntax) -> Syntax {
        self.push(SyntaxNode::SquashIntro(type_term, value))
    }

    pub(crate) fn boxed(&mut self, type_term: Syntax) -> Syntax {
        self.push(SyntaxNode::Boxed(type_term))
    }

    pub(crate) fn box_intro(&mut self, type_term: Syntax, value: Syntax) -> Syntax {
        self.push(SyntaxNode::BoxIntro(type_term, value))
    }

    pub(crate) fn box_eliminate(
        &mut self,
        motive: Syntax,
        body: Syntax,
        scrutinee: Syntax,
    ) -> Syntax {
        self.push(SyntaxNode::BoxEliminate(motive, body, scrutinee))
    }

    pub fn scheme_at(
        &mut self,
        declaration: u32,
        levels: impl IntoIterator<Item = Level>,
    ) -> Syntax {
        let levels_start = u32::try_from(self.levels.len()).expect("scheme levels arena overflow");
        self.levels.extend(levels);
        let levels_len = u32::try_from(self.levels.len() - levels_start as usize)
            .expect("scheme levels count overflow");
        self.push(SyntaxNode::Scheme {
            declaration,
            levels_start,
            levels_len,
        })
    }

    pub fn two(&mut self) -> Syntax {
        self.push(SyntaxNode::Two)
    }

    pub fn case_two(
        &mut self,
        motive: Syntax,
        zero_branch: Syntax,
        one_branch: Syntax,
        scrutinee: Syntax,
    ) -> Syntax {
        self.push(SyntaxNode::CaseTwo(
            motive,
            zero_branch,
            one_branch,
            scrutinee,
        ))
    }
}
