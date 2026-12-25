// Synthesizes kernel case-test functions and finite-sum reconstruction and
// membership proofs so payload-free sum identities follow from matching case tests.

use super::{PlainData, Term, TermArena, TermHandle};

#[derive(Clone)]
pub(super) struct Sum {
    pub(super) tests: Vec<TermHandle>, // One `S -> Two` discriminator lambda per constructor (`TwoZero` = match).
    reconstruction: Option<TermHandle>, // `Π x : S. Id S x (rebuild (tests x))`; `Some` only when every case has arity 0.
    constructors: Vec<TermHandle>,
    carrier: TermHandle,
    two: TermHandle,
    value_motive: TermHandle,
    first: u32, // Signature declaration index of the inductive sum type.
    data: PlainData,
}

impl Sum {
    pub(super) fn of(
        arena: &mut TermArena,
        data: PlainData,
        first: u32,
        carrier: TermHandle,
    ) -> Self {
        let count = data.cases();
        let two = arena.insert(Term::Two);
        let yes = arena.insert(Term::TwoZero);
        let no = arena.insert(Term::TwoOne);
        let subject = arena.insert(Term::Variable(0));
        let bit_motive = arena.insert(Term::Lambda {
            domain: carrier,
            body: two,
        });
        let value_motive = arena.insert(Term::Lambda {
            domain: two,
            body: carrier,
        });
        let mut tests = Vec::with_capacity(count);
        let mut constructors = Vec::with_capacity(count);
        for index in 0..count {
            let branches = (0..count)
                .map(|case| {
                    data.branch(
                        arena,
                        first,
                        bit_motive,
                        case,
                        if case == index { yes } else { no },
                    )
                })
                .collect::<Vec<_>>();
            let body = data.induct(arena, first, bit_motive, &branches, subject);
            tests.push(arena.insert(Term::Lambda {
                domain: carrier,
                body,
            }));
            constructors.push(arena.insert(Term::Constant {
                declaration: data.constructor_entry(first, index),
                levels: Vec::new(),
            }));
        }
        let reconstruction = (0..count).all(|case| data.arity(case) == 0).then(|| {
            // Given the first n-1 case answers, return the first true case,
            // defaulting to the last constructor. Induction below checks this
            // definition on all actual constructor values.
            let observed: Vec<_> = tests
                .iter()
                .map(|&test| arena.apply_arguments(test, &[subject]))
                .collect();
            let recovered = Self::rebuild(arena, &constructors, value_motive, &observed);
            let identity = arena.insert(Term::Id {
                ty: carrier,
                left: subject,
                right: recovered,
            });
            let motive = arena.insert(Term::Lambda {
                domain: carrier,
                body: identity,
            });
            let reflexivity = constructors
                .iter()
                .map(|&value| arena.insert(Term::Refl { ty: carrier, value }))
                .collect::<Vec<_>>();
            let proof = data.induct(arena, first, motive, &reflexivity, subject);
            arena.insert(Term::Lambda {
                domain: carrier,
                body: proof,
            })
        });
        Self {
            tests,
            constructors,
            carrier,
            two,
            value_motive,
            first,
            data,
            reconstruction,
        }
    }

    pub(super) fn arity(&self, case: usize) -> u32 {
        self.data.arity(case)
    }

    pub(super) fn constructor(&self, case: usize) -> TermHandle {
        self.constructors[case]
    }

    fn observed(&self, arena: &mut TermArena, subject: TermHandle) -> Vec<TermHandle> {
        self.tests
            .iter()
            .map(|&test| arena.apply_arguments(test, &[subject]))
            .collect()
    }

    fn rebuild(
        arena: &mut TermArena,
        constructors: &[TermHandle],
        motive: TermHandle,
        bits: &[TermHandle],
    ) -> TermHandle {
        let last = constructors.len() - 1;
        let mut selected = constructors[last];
        for (&scrutinee, &constructor) in bits[..last].iter().zip(constructors).rev() {
            selected = arena.insert(Term::CaseTwo {
                motive,
                zero_branch: constructor,
                one_branch: selected,
                scrutinee,
            });
        }
        selected
    }

    /// A single known matching case also suffices. At that case the
    /// membership theorem returns reflexivity. At every other case its
    /// premise says that the two Boolean constructors are identical.
    fn membership_theorem(&self, arena: &mut TermArena, case: usize) -> TermHandle {
        use super::Equality;
        let subject = arena.insert(Term::Variable(0));
        let yes = arena.insert(Term::TwoZero);
        let no = arena.insert(Term::TwoOne);
        let tested = arena.apply_arguments(self.tests[case], &[subject]);
        let premise = arena.insert(Term::Id {
            ty: self.two,
            left: tested,
            right: yes,
        });
        let under = arena.insert(Term::Variable(1));
        let selected = self.constructors[case];
        let identifies = arena.insert(Term::Id {
            ty: self.carrier,
            left: under,
            right: selected,
        });
        let implies = arena.insert(Term::Pi {
            domain: premise,
            codomain: identifies,
        });
        let motive = arena.insert(Term::Lambda {
            domain: self.carrier,
            body: implies,
        });
        let universe = arena.insert(Term::Sort(super::Sort::Type(super::Level::Constant(0))));
        let to_type = arena.insert(Term::Lambda {
            domain: self.two,
            body: universe,
        });
        let unit = arena.insert(Term::Id {
            ty: self.two,
            left: no,
            right: no,
        });
        let inhabited = arena.insert(Term::Refl {
            ty: self.two,
            value: no,
        });
        let mut branches = Vec::with_capacity(self.constructors.len());
        for (index, &constructor) in self.constructors.iter().enumerate() {
            let (bit, body) = if index == case {
                (
                    yes,
                    arena.insert(Term::Refl {
                        ty: self.carrier,
                        value: constructor,
                    }),
                )
            } else {
                let goal = arena.insert(Term::Id {
                    ty: self.carrier,
                    left: constructor,
                    right: selected,
                });
                let conclusion = arena.insert(Term::CaseTwo {
                    motive: to_type,
                    zero_branch: goal,
                    one_branch: unit,
                    scrutinee: under,
                });
                let proof = Equality {
                    carrier: self.two,
                    from: no,
                    to: yes,
                    proof: subject,
                }
                .eliminate(arena, conclusion, inhabited);
                (no, proof)
            };
            let domain = arena.insert(Term::Id {
                ty: self.two,
                left: bit,
                right: yes,
            });
            branches.push(arena.insert(Term::Lambda { domain, body }));
        }
        let body = self
            .data
            .induct(arena, self.first, motive, &branches, subject);
        arena.insert(Term::Lambda {
            domain: self.carrier,
            body,
        })
    }

    fn prove_same_constructor(
        &self,
        arena: &mut TermArena,
        context: &super::Context,
        left: TermHandle,
        right: TermHandle,
        citations: &[TermHandle],
        budget: &mut super::Budget,
    ) -> Result<TermHandle, super::SearchError> {
        use super::{Equality, SearchError, prove, shift};
        let yes = arena.insert(Term::TwoZero);
        for (case, &test) in self.tests.iter().enumerate() {
            let mut membership = |subject| {
                let bit = arena.apply_arguments(test, &[subject]);
                let premise = arena.insert(Term::Id {
                    ty: self.two,
                    left: bit,
                    right: yes,
                });
                prove(arena, context, premise, citations, 65_536, budget)
            };
            let left_member = match membership(left) {
                Ok(proof) => proof,
                Err(SearchError::NoProof) => continue,
                Err(error) => return Err(error),
            };
            let right_member = match membership(right) {
                Ok(proof) => proof,
                Err(SearchError::NoProof) => continue,
                Err(error) => return Err(error),
            };
            let theorem = self.membership_theorem(arena, case);
            let left_case = arena.apply_arguments(theorem, &[left, left_member]);
            let right_case = arena.apply_arguments(theorem, &[right, right_member]);
            let back = Equality {
                carrier: self.carrier,
                from: right,
                to: self.constructors[case],
                proof: right_case,
            }
            .reversed(arena);
            let from = shift(arena, left, 0, 2);
            let destination = arena.insert(Term::Variable(1));
            let conclusion = arena.insert(Term::Id {
                ty: self.carrier,
                left: from,
                right: destination,
            });
            return Ok(back.eliminate(arena, conclusion, left_case));
        }
        Err(SearchError::NoProof)
    }

    pub(super) fn prove_from_case_tests(
        &self,
        arena: &mut TermArena,
        context: &super::Context,
        left: TermHandle,
        right: TermHandle,
        citations: &[TermHandle],
        budget: &mut super::Budget,
    ) -> Result<TermHandle, super::SearchError> {
        use super::{Equality, prove, shift};
        let reconstruction = self.reconstruction.ok_or(super::SearchError::NoProof)?;
        let mut bits = self.observed(arena, left);
        let other = self.observed(arena, right);
        let mut proof = arena.apply_arguments(reconstruction, &[left]);
        let last = self.constructors.len() - 1;
        for index in 0..last {
            let goal = arena.insert(Term::Id {
                ty: self.two,
                left: bits[index],
                right: other[index],
            });
            let bit = match prove(arena, context, goal, citations, 65_536, budget) {
                Ok(bit) => bit,
                Err(super::SearchError::NoProof) => {
                    return self
                        .prove_same_constructor(arena, context, left, right, citations, budget);
                }
                Err(error) => return Err(error),
            };
            let mut under: Vec<_> = bits
                .iter()
                .map(|&known| shift(arena, known, 0, 2))
                .collect();
            under[index] = arena.insert(Term::Variable(1));
            let conclusion = Self::rebuild(arena, &self.constructors, self.value_motive, &under);
            let left_under = shift(arena, left, 0, 2);
            let conclusion = arena.insert(Term::Id {
                ty: self.carrier,
                left: left_under,
                right: conclusion,
            });
            proof = Equality {
                carrier: self.two,
                from: bits[index],
                to: other[index],
                proof: bit,
            }
            .eliminate(arena, conclusion, proof);
            bits[index] = other[index];
        }
        let reconstructed = Self::rebuild(arena, &self.constructors, self.value_motive, &other);
        let recovered = arena.apply_arguments(reconstruction, &[right]);
        let back = Equality {
            carrier: self.carrier,
            from: right,
            to: reconstructed,
            proof: recovered,
        }
        .reversed(arena);
        let left = shift(arena, left, 0, 2);
        let destination = arena.insert(Term::Variable(1));
        let conclusion = arena.insert(Term::Id {
            ty: self.carrier,
            left,
            right: destination,
        });
        Ok(back.eliminate(arena, conclusion, proof))
    }
}
