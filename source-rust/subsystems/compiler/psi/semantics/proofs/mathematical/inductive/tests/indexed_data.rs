// Tests value-indexed inductive lowering, universe lifting, assumption abstraction, and budget-bounded vector induction.

use super::*;
use crate::{
    MathematicalProofEvidence, abstract_proof_evidence_assumptions, check_signature, check_type,
    convertible, judgment_assumption_closure,
};

fn assume(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    type_term: TermHandle,
) -> TermHandle {
    let declaration = declarations.len() as u32;
    declarations.push(Declaration::assumption(0, type_term));
    arena.insert(Term::Constant {
        declaration,
        levels: Vec::new(),
    })
}

/// Build `Box((x : carrier) -> squash(Id carrier x x))` and its canonical inhabitant.
fn level_unit(arena: &mut TermArena, carrier: TermHandle) -> (TermHandle, TermHandle) {
    let x = arena.insert(Term::Variable(0));
    let id = arena.insert(Term::Id {
        ty: carrier,
        left: x,
        right: x,
    });
    let squashed = arena.insert(Term::Squash { ty: id });
    let proposition = arena.insert(Term::Pi {
        domain: carrier,
        codomain: squashed,
    });
    let refl = arena.insert(Term::Refl {
        ty: carrier,
        value: x,
    });
    let squash_val = arena.insert(Term::SquashIntro {
        ty: id,
        value: refl,
    });
    let proof = arena.insert(Term::Lambda {
        domain: carrier,
        body: squash_val,
    });
    let unit = arena.insert(Term::Box { ty: proposition });
    let witness = arena.insert(Term::BoxIntro {
        ty: proposition,
        value: proof,
    });
    (unit, witness)
}

fn checked_context(
    arena: &mut TermArena,
    declarations: &[Declaration],
    level_arity: u32,
) -> Context {
    let signature = check_signature(
        arena,
        declarations,
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .expect("signature must check");
    Context::with_level_arity(level_arity).with_signature(signature)
}

/// Check `term : ty` within the default conversion budget and print the
/// steps the kernel spent.
fn checked(
    arena: &mut TermArena,
    context: &Context,
    term: TermHandle,
    type_term: TermHandle,
    role: &str,
) {
    let mut budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    let result = check_type(arena, context, term, type_term, &mut budget);
    eprintln!(
        "{role}: {} kernel steps",
        DEFAULT_CONVERSION_STEPS - budget.remaining()
    );
    result.unwrap_or_else(|error| panic!("{role}: {error:?}"));
}

fn checked_signature(arena: &mut TermArena, declarations: &[Declaration], role: &str) -> Signature {
    let mut budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    let result = check_signature(arena, declarations, &mut budget);
    eprintln!(
        "{role} signature: {} kernel steps",
        DEFAULT_CONVERSION_STEPS - budget.remaining()
    );
    result.unwrap_or_else(|error| panic!("{role} signature: {error:?}"))
}

#[test]
fn shared_high_universe_constraint_is_lifted_without_assuming_its_truth() {
    let mut arena = TermArena::new();
    let mut declarations = Vec::new();
    let (a_name, x_name, y_name) = (71, 72, 73);
    let a = Key::Named(a_name);
    let sort = arena.insert(Term::Sort(Sort::Type(Level::Parameter(0))));
    let mut terms = Terms::default();
    let field_node = {
        let closed_sort = terms.schemes.closed(sort);
        let var_a = terms.schemes.var(a);
        terms.schemes.lam(a, closed_sort, var_a)
    };
    let field = terms.schemes.lower_closed(field_node, &mut arena).unwrap();
    let unit_node = terms.unit();
    let unit = terms.schemes.lower_closed(unit_node, &mut arena).unwrap();
    let unit_value_node = terms.unit_value();
    let unit_value = terms
        .schemes
        .lower_closed(unit_value_node, &mut arena)
        .unwrap();
    let a_var = arena.insert(Term::Variable(2));
    let x_var = arena.insert(Term::Variable(1));
    let y_var = arena.insert(Term::Variable(0));
    let id_body = arena.insert(Term::Id {
        ty: a_var,
        left: x_var,
        right: y_var,
    });
    let a_var_1 = arena.insert(Term::Variable(1));
    let a_var_0 = arena.insert(Term::Variable(0));
    let close_axy = |arena: &mut TermArena, body: TermHandle| {
        let body = arena.insert(Term::Lambda {
            domain: a_var_1,
            body,
        });
        let body = arena.insert(Term::Lambda {
            domain: a_var_0,
            body,
        });
        arena.insert(Term::Lambda { domain: sort, body })
    };
    let high = close_axy(&mut arena, id_body);
    let low = close_axy(&mut arena, unit);
    let case = |constraints| IndexedCase {
        payload: Vec::new(),
        constraints,
        child_indices: Vec::new(),
    };
    let parameter = IndexedField {
        name: a_name,
        domain: sort,
    };
    let declared = IndexedData {
        parameters: vec![parameter],
        fields: vec![
            IndexedField {
                name: x_name,
                domain: field,
            },
            IndexedField {
                name: y_name,
                domain: field,
            },
        ],
        indices: Vec::new(),
        cases: vec![case(high), case(low)],
        level_arity: 1,
    }
    .declare(&mut arena, &mut declarations)
    .unwrap();
    assert_eq!(declared.family_level, Level::Parameter(0));
    let signature = checked_signature(&mut arena, &declarations, "high-universe constraint");
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let one = arena.insert(Term::TwoOne);
    let instance = declared
        .at_levels(&mut arena, &[two], &[Level::Constant(0)])
        .unwrap();
    let low_val = instance
        .constructor(
            &mut arena,
            ConstructorArguments {
                case: 1,
                fields: &[zero, one],
                payload: &[],
                constraints: unit_value,
                children: &[],
            },
        )
        .unwrap();
    let family_type = instance.family_type(&mut arena, low_val.index);
    checked(
        &mut arena,
        &Context::empty().with_signature(signature.clone()),
        low_val.value,
        family_type,
        "low case value in high-universe family",
    );
    // The other case's Id Two zero one is uninhabited; supplying unit_value
    // for the high case must be rejected.
    let bad_high = instance
        .constructor(
            &mut arena,
            ConstructorArguments {
                case: 0,
                fields: &[zero, one],
                payload: &[],
                constraints: unit_value,
                children: &[],
            },
        )
        .unwrap();
    assert!(
        check_type(
            &mut arena,
            &Context::empty().with_signature(signature),
            bad_high.value,
            family_type,
            &mut Budget::default()
        )
        .is_err()
    );

    // An unused high-universe parameter does not raise the inductive's universe.
    let phantom_node = {
        let closed_sort = terms.schemes.closed(sort);
        let closed_unit = terms.schemes.closed(unit);
        terms.schemes.lam(a, closed_sort, closed_unit)
    };
    let phantom = terms
        .schemes
        .lower_closed(phantom_node, &mut arena)
        .unwrap();
    let phantom = IndexedData {
        parameters: vec![parameter],
        fields: Vec::new(),
        indices: Vec::new(),
        cases: vec![case(phantom), case(phantom)],
        level_arity: 1,
    }
    .declare(&mut arena, &mut declarations)
    .unwrap();
    assert_eq!(phantom.family_level, Level::Constant(0));
    checked_signature(&mut arena, &declarations, "phantom parameter");
}

/// The deleted elaborator closed each case lemma over its fields with
/// its own `abstract_parameters`; `abstract_proof_evidence_assumptions` is
/// that operation in this crate.
#[test]
fn constructor_abstraction_binds_dependent_child_and_premise_domains() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let value = arena.insert(Term::Constant {
        declaration: 0,
        levels: Vec::new(),
    });
    let predicate = arena.insert(Term::Id {
        ty: two,
        left: value,
        right: value,
    });
    let evidence = arena.insert(Term::Constant {
        declaration: 1,
        levels: Vec::new(),
    });
    let declarations = vec![
        Declaration::assumption(0, two),
        Declaration::assumption(0, predicate),
    ];
    let abstracted = abstract_proof_evidence_assumptions(
        &mut arena,
        &MathematicalProofEvidence {
            signature: declarations,
            level_arity: 0,
            context: Vec::new(),
            term: evidence,
            expected: predicate,
        },
        &[0, 1],
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .unwrap();
    assert_eq!(abstracted.retained_declarations, vec![None, None]);
    let proof = abstracted.proof_evidence.term;
    let statement = abstracted.proof_evidence.expected;
    let signature = Signature::from_declarations(abstracted.proof_evidence.signature);
    assert!(judgment_assumption_closure(&arena, &signature, &[proof, statement]).is_empty());
    let context = Context::empty().with_signature(signature);
    check_type(
        &mut arena,
        &context,
        proof,
        statement,
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .unwrap();

    // The returned proof is parametric: changing the supplied child's
    // endpoint cannot establish a different receiving equality.
    let zero = arena.insert(Term::TwoZero);
    let one = arena.insert(Term::TwoOne);
    let reflexivity = arena.insert(Term::Refl {
        ty: two,
        value: zero,
    });
    let supplied = arena.apply_arguments(proof, &[zero, reflexivity]);
    let false_result = arena.insert(Term::Id {
        ty: two,
        left: zero,
        right: one,
    });
    assert!(
        check_type(
            &mut arena,
            &context,
            supplied,
            false_result,
            &mut Budget::new(DEFAULT_CONVERSION_STEPS)
        )
        .is_err()
    );
}

#[test]
fn lifted_constructor_projection_and_induction_compute_at_a_generalized_level() {
    let mut arena = TermArena::new();
    let mut declarations = Vec::new();
    let sort = arena.insert(Term::Sort(Sort::Type(Level::Parameter(0))));
    let carrier_position = declarations.len() as u32;
    declarations.push(Declaration::assumption(1, sort));
    let carrier = arena.insert(Term::Constant {
        declaration: carrier_position,
        levels: vec![Level::Parameter(0)],
    });
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let one = arena.insert(Term::TwoOne);
    let mut terms = Terms::default();
    let unit_node = terms.unit();
    let unit = terms.schemes.lower_closed(unit_node, &mut arena).unwrap();
    let unit_value_node = terms.unit_value();
    let unit_value = terms
        .schemes
        .lower_closed(unit_value_node, &mut arena)
        .unwrap();
    let cases = [(81, carrier), (82, two)]
        .into_iter()
        .map(|(name, domain)| {
            let constraints_node = {
                let closed_domain = terms.schemes.closed(domain);
                let closed_unit = terms.schemes.closed(unit);
                terms
                    .schemes
                    .lam(Key::Named(name), closed_domain, closed_unit)
            };
            let constraints = terms
                .schemes
                .lower_closed(constraints_node, &mut arena)
                .unwrap();
            IndexedCase {
                payload: vec![IndexedField { name, domain }],
                constraints,
                child_indices: Vec::new(),
            }
        })
        .collect::<Vec<_>>();
    let declared = IndexedData {
        parameters: Vec::new(),
        fields: Vec::new(),
        indices: Vec::new(),
        cases: cases.clone(),
        level_arity: 1,
    }
    .declare(&mut arena, &mut declarations)
    .unwrap();
    assert_eq!(declared.family_level.parameter_arity(), 1);
    let instance = declared.at(&mut arena, &[]).unwrap();

    // Build the low case directly in the native inductive without padding.
    let built = instance
        .constructor(
            &mut arena,
            ConstructorArguments {
                case: 1,
                fields: &[],
                payload: &[one],
                constraints: unit_value,
                children: &[],
            },
        )
        .unwrap();
    let constructor_type = instance.family_type(&mut arena, built.index);

    // The result itself lives at the generalized level. Returning the
    // low case's actual field proves iota reduction extracts it directly.
    let (result_unit, result_witness) = level_unit(&mut arena, carrier);
    let result_type = arena.insert(Term::Sigma {
        domain: result_unit,
        codomain: two,
    });
    let invariant = arena.insert(Term::Lambda {
        domain: instance.index_type,
        body: result_type,
    });
    let invariant = instance.declare_invariant(
        &mut arena,
        &mut declarations,
        invariant,
        Level::Parameter(0),
    );
    let mut lemmas = Vec::new();
    for (ordinal, case) in cases.iter().enumerate() {
        let field = case.payload[0];
        let value = if ordinal == 0 {
            terms.schemes.closed(zero)
        } else {
            terms.schemes.var(Key::Named(field.name))
        };
        let predicate = terms.fresh();
        let body_node = {
            let closed_witness = terms.schemes.closed(result_witness);
            let paired = terms.schemes.pair(closed_witness, value);
            let closed_unit = terms.schemes.closed(unit);
            let inner = terms.schemes.lam(predicate, closed_unit, paired);
            let closed_domain = terms.schemes.closed(field.domain);
            terms
                .schemes
                .lam(Key::Named(field.name), closed_domain, inner)
        };
        let body = terms.schemes.lower_closed(body_node, &mut arena).unwrap();
        let context = context(&declarations, 1);
        let type_term = infer_type(&mut arena, &context, body, &mut Budget::default()).unwrap();
        let expected = instance.lemma_type(&mut arena, invariant, ordinal).unwrap();
        checked(
            &mut arena,
            &context,
            body,
            expected,
            "lifted lemma against lemma_type",
        );
        let declaration = declarations.len() as u32;
        declarations.push(Declaration::definition(1, type_term, body));
        lemmas.push(arena.insert(Term::Constant {
            declaration,
            levels: vec![Level::Parameter(0)],
        }));
    }
    let induction = instance
        .induction(&mut arena, &declarations, invariant, &lemmas)
        .unwrap();
    let signature = checked_signature(&mut arena, &declarations, "lifted");
    let context = Context::with_level_arity(1).with_signature(signature.clone());
    for (term, type_term, role) in [
        (built.value, constructor_type, "lifted constructor"),
        (induction.theorem, induction.theorem_type, "lifted theorem"),
    ] {
        checked(&mut arena, &context, term, type_term, role);
    }
    let computed = arena.apply_arguments(induction.theorem, &[built.index, built.value]);
    let expected = arena.insert(Term::Pair {
        first: result_witness,
        second: one,
    });
    let wrong_result = arena.insert(Term::Pair {
        first: result_witness,
        second: zero,
    });
    checked(
        &mut arena,
        &context,
        computed,
        result_type,
        "lifted computation",
    );
    assert!(
        convertible(
            &mut arena,
            &context,
            computed,
            expected,
            result_type,
            &mut Budget::default()
        )
        .unwrap()
    );
    assert!(
        !convertible(
            &mut arena,
            &context,
            computed,
            wrong_result,
            result_type,
            &mut Budget::default()
        )
        .unwrap()
    );
    assert!(
        check_type(
            &mut arena,
            &Context::empty().with_signature(signature),
            induction.theorem,
            induction.theorem_type,
            &mut Budget::default(),
        )
        .is_err()
    );
}

/// As above, with `abstract_proof_evidence_assumptions` and
/// `judgment_assumption_closure` in place of the deleted elaborator's
/// `abstract_parameters` and `excludes_parameters`.
#[test]
fn source_case_abstraction_preserves_bound_proof_variables_and_dependency_closure() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let mut declarations = vec![Declaration::assumption(0, two)];
    let value = arena.insert(Term::Constant {
        declaration: 0,
        levels: Vec::new(),
    });
    let predicate = arena.insert(Term::Id {
        ty: two,
        left: value,
        right: value,
    });
    let bound = arena.insert(Term::Variable(0));
    let proof = arena.insert(Term::Lambda {
        domain: predicate,
        body: bound,
    });
    let ty = arena.insert(Term::Pi {
        domain: predicate,
        codomain: predicate,
    });
    let signature = Signature::from_declarations(declarations.clone());
    assert!(judgment_assumption_closure(&arena, &signature, &[proof, ty]).contains(&0));
    let abstracted = abstract_proof_evidence_assumptions(
        &mut arena,
        &MathematicalProofEvidence {
            signature: declarations.clone(),
            level_arity: 0,
            context: Vec::new(),
            term: proof,
            expected: ty,
        },
        &[0],
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .unwrap();
    let (proof, ty) = (
        abstracted.proof_evidence.term,
        abstracted.proof_evidence.expected,
    );
    let signature = Signature::from_declarations(abstracted.proof_evidence.signature);
    assert!(judgment_assumption_closure(&arena, &signature, &[proof, ty]).is_empty());
    check_type(
        &mut arena,
        &Context::empty().with_signature(signature),
        proof,
        ty,
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .unwrap();

    // A definition that unfolds to the assumption still depends on it.
    declarations.push(Declaration::definition(0, two, value));
    let hidden = arena.insert(Term::Constant {
        declaration: 1,
        levels: Vec::new(),
    });
    let signature = Signature::from_declarations(declarations);
    assert!(judgment_assumption_closure(&arena, &signature, &[hidden]).contains(&0));
}

/// `(field : Two)`, indexed by the field itself, with a case of no
/// children and a case with one child at the node's own index.
fn two_indexed(arena: &mut TermArena) -> (Vec<Declaration>, IndexedData, TermHandle) {
    let declarations = Vec::new();
    let two = arena.insert(Term::Two);
    let name = 2;
    let x = Key::Named(name);
    let empty = arena.insert(Term::Empty);
    let strict_unit = arena.insert(Term::Pi {
        domain: empty,
        codomain: empty,
    });
    let unit = arena.insert(Term::Box { ty: strict_unit });
    let mut terms = Terms::default();
    let constraints_node = {
        let closed_two = terms.schemes.closed(two);
        let closed_unit = terms.schemes.closed(unit);
        terms.schemes.lam(x, closed_two, closed_unit)
    };
    let constraints = terms.schemes.lower_closed(constraints_node, arena).unwrap();
    let child_index_node = {
        let closed_two = terms.schemes.closed(two);
        let var_x = terms.schemes.var(x);
        terms.schemes.lam(x, closed_two, var_x)
    };
    let child_index = terms.schemes.lower_closed(child_index_node, arena).unwrap();
    let cases = [0usize, 1]
        .into_iter()
        .map(|count| IndexedCase {
            payload: Vec::new(),
            constraints,
            child_indices: vec![child_index; count],
        })
        .collect();
    let data = IndexedData {
        parameters: Vec::new(),
        fields: vec![IndexedField { name, domain: two }],
        indices: vec![name],
        cases,
        level_arity: 0,
    };
    (declarations, data, unit)
}

#[test]
fn generated_source_induction_checks_multiple_cases_and_child_positions() {
    let mut arena = TermArena::new();
    let (mut declarations, data, unit) = two_indexed(&mut arena);
    let two = arena.insert(Term::Two);
    let declared = data.declare(&mut arena, &mut declarations).unwrap();
    let instance = declared.at(&mut arena, &[]).unwrap();
    let index = arena.insert(Term::Variable(0));
    let reflexive = arena.insert(Term::Id {
        ty: two,
        left: index,
        right: index,
    });
    let invariant = arena.insert(Term::Lambda {
        domain: two,
        body: reflexive,
    });
    let invariant =
        instance.declare_invariant(&mut arena, &mut declarations, invariant, Level::Constant(0));
    let mut lemmas = Vec::new();
    for (ordinal, case) in declared.data.cases.iter().enumerate() {
        let constant = arena.insert(Term::Variable((case.child_indices.len() + 1) as u32));
        let mut body = arena.insert(Term::Refl {
            ty: two,
            value: constant,
        });
        for ordinal in (0..case.child_indices.len()).rev() {
            let value = arena.insert(Term::Variable((ordinal + 1) as u32));
            let domain = arena.insert(Term::Id {
                ty: two,
                left: value,
                right: value,
            });
            body = arena.insert(Term::Lambda { domain, body });
        }
        body = arena.insert(Term::Lambda { domain: unit, body });
        body = arena.insert(Term::Lambda { domain: two, body });
        let ctx = context(&declarations, 0);
        let ty = infer_type(
            &mut arena,
            &ctx,
            body,
            &mut Budget::new(DEFAULT_CONVERSION_STEPS),
        )
        .unwrap();
        let expected = instance.lemma_type(&mut arena, invariant, ordinal).unwrap();
        checked(
            &mut arena,
            &ctx,
            body,
            expected,
            "two-indexed lemma against lemma_type",
        );
        let declaration = declarations.len() as u32;
        declarations.push(Declaration::definition(0, ty, body));
        lemmas.push(arena.insert(Term::Constant {
            declaration,
            levels: Vec::new(),
        }));
    }
    let induction = instance
        .induction(&mut arena, &declarations, invariant, &lemmas)
        .unwrap();
    let signature = checked_signature(&mut arena, &declarations, "two-indexed");
    let ctx = Context::empty().with_signature(signature);
    checked(
        &mut arena,
        &ctx,
        induction.theorem,
        induction.theorem_type,
        "two-indexed theorem",
    );
    let sort = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    assert!(
        check_type(
            &mut arena,
            &ctx,
            induction.theorem,
            sort,
            &mut Budget::new(DEFAULT_CONVERSION_STEPS)
        )
        .is_err()
    );
}

/// The stand-in integer vocabulary: opaque constants in place of the
/// integer theory this crate does not have.
struct Vector {
    arena: TermArena,
    declarations: Vec<Declaration>,
    source_like: bool,
    integer: TermHandle,
    scalar: TermHandle,
    embedding: Option<u32>,
    multiply: TermHandle,
    less_or_equal: TermHandle,
    zero: TermHandle,
    one: TermHandle,
    ten: TermHandle,
    eighty: TermHandle,
}

fn binary(
    arena: &mut TermArena,
    operation: TermHandle,
    left: TermHandle,
    right: TermHandle,
) -> TermHandle {
    arena.apply_arguments(operation, &[left, right])
}

fn equality(
    arena: &mut TermArena,
    integer: TermHandle,
    left: TermHandle,
    right: TermHandle,
) -> TermHandle {
    arena.insert(Term::Id {
        ty: integer,
        left,
        right,
    })
}

fn and(arena: &mut TermArena, left: TermHandle, right: TermHandle) -> TermHandle {
    let codomain = shift(arena, right, 0, 1);
    arena.insert(Term::Sigma {
        domain: left,
        codomain,
    })
}

fn close(
    arena: &mut TermArena,
    domain: TermHandle,
    count: usize,
    mut body: TermHandle,
) -> TermHandle {
    for _ in 0..count {
        body = arena.insert(Term::Lambda { domain, body });
    }
    body
}

impl Vector {
    /// The identity embedding from the source alias to the integers,
    /// checked by kernel conversion; the value itself is returned.
    fn embed(&mut self, value: TermHandle) -> TermHandle {
        if !self.source_like {
            return value;
        }
        let arena = &mut self.arena;
        let integer = self.integer;
        let declaration = match self.embedding {
            Some(declaration) => declaration,
            None => {
                let ty = arena.insert(Term::Pi {
                    domain: integer,
                    codomain: integer,
                });
                let variable = arena.insert(Term::Variable(0));
                let body = arena.insert(Term::Lambda {
                    domain: integer,
                    body: variable,
                });
                let declaration = self.declarations.len() as u32;
                self.declarations.push(Declaration::definition(0, ty, body));
                self.embedding = Some(declaration);
                declaration
            }
        };
        let function = arena.insert(Term::Constant {
            declaration,
            levels: Vec::new(),
        });
        let raw = apply(arena, function, value);
        let mut ctx = context(&self.declarations, 0);
        for _ in 0..5 {
            ctx = ctx.extend(self.scalar);
        }
        assert!(
            convertible(
                arena,
                &ctx,
                raw,
                value,
                integer,
                &mut Budget::new(DEFAULT_CONVERSION_STEPS),
            )
            .unwrap()
        );
        value
    }

    /// Close `body` over `count` source fields, once with the source
    /// alias and once with the integer carrier, and check both agree.
    fn close_source_telescope(&mut self, count: usize, body: TermHandle) -> TermHandle {
        let arena = &mut self.arena;
        let raw = close(arena, self.scalar, count, body);
        let compact = close(arena, self.integer, count, body);
        let ctx = context(&self.declarations, 0);
        let inferred = infer_type(
            arena,
            &ctx,
            compact,
            &mut Budget::new(DEFAULT_CONVERSION_STEPS),
        )
        .unwrap();
        let raw_type =
            infer_type(arena, &ctx, raw, &mut Budget::new(DEFAULT_CONVERSION_STEPS)).unwrap();
        assert_eq!(
            judgment_assumption_closure(arena, ctx.signature(), &[raw, raw_type]),
            judgment_assumption_closure(arena, ctx.signature(), &[compact, inferred]),
        );
        assert!(
            convertible(
                arena,
                &ctx,
                raw,
                compact,
                inferred,
                &mut Budget::new(DEFAULT_CONVERSION_STEPS)
            )
            .unwrap()
        );
        compact
    }

    /// `Vector<Length, Total>` with
    /// `Nil requires Length == 0 && Total == 0` and
    /// `Cons(previous, previous_total, head, tail: Vector<previous, previous_total>)
    /// requires head <= 10 && previous + 1 == Length && previous_total + head == Total`.
    fn new(source_like: bool) -> (Self, DeclaredIndexedData) {
        let mut arena = TermArena::new();
        let mut declarations = Vec::new();
        let type_zero = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
        let integer = assume(&mut arena, &mut declarations, type_zero);
        let operation = arena.insert(Term::Pi {
            domain: integer,
            codomain: integer,
        });
        let operation = arena.insert(Term::Pi {
            domain: integer,
            codomain: operation,
        });
        let add = assume(&mut arena, &mut declarations, operation);
        let multiply = assume(&mut arena, &mut declarations, operation);
        let relation = arena.insert(Term::Pi {
            domain: integer,
            codomain: type_zero,
        });
        let relation = arena.insert(Term::Pi {
            domain: integer,
            codomain: relation,
        });
        let less_or_equal = assume(&mut arena, &mut declarations, relation);
        let [zero, one, ten, eighty] =
            [(); 4].map(|()| assume(&mut arena, &mut declarations, integer));
        let scalar = if source_like {
            let alias = declarations.len() as u32;
            declarations.push(Declaration::definition(0, type_zero, integer));
            arena.insert(Term::Constant {
                declaration: alias,
                levels: Vec::new(),
            })
        } else {
            integer
        };
        let mut vector = Vector {
            arena,
            declarations,
            source_like,
            integer,
            scalar,
            embedding: None,
            multiply,
            less_or_equal,
            zero,
            one,
            ten,
            eighty,
        };
        let (length_name, total_name) = (10, 11);
        let payload_names = [12, 13, 14];
        let arena = &mut vector.arena;
        let length = arena.insert(Term::Variable(1));
        let total = arena.insert(Term::Variable(0));
        let length_zero = equality(arena, integer, length, zero);
        let total_zero = equality(arena, integer, total, zero);
        let nil_predicate = and(arena, length_zero, total_zero);
        let nil_constraints = vector.close_source_telescope(2, nil_predicate);
        let arena = &mut vector.arena;
        let length = arena.insert(Term::Variable(4));
        let total = arena.insert(Term::Variable(3));
        let previous = arena.insert(Term::Variable(2));
        let previous_total = arena.insert(Term::Variable(1));
        let head = arena.insert(Term::Variable(0));
        let head_bound = binary(arena, less_or_equal, head, ten);
        let previous = vector.embed(previous);
        let embedded_length = vector.embed(length);
        let successor = binary(&mut vector.arena, add, previous, one);
        let length_equation = equality(&mut vector.arena, integer, successor, embedded_length);
        let embedded_previous_total = vector.embed(previous_total);
        let embedded_head = vector.embed(head);
        let embedded_total = vector.embed(total);
        let arena = &mut vector.arena;
        let sum = binary(arena, add, embedded_previous_total, embedded_head);
        let total_equation = equality(arena, integer, sum, embedded_total);
        let equations = and(arena, length_equation, total_equation);
        let cons_predicate = and(arena, head_bound, equations);
        let cons_constraints = vector.close_source_telescope(5, cons_predicate);
        let arena = &mut vector.arena;
        let previous = arena.insert(Term::Variable(2));
        let index = arena.insert(Term::Pair {
            first: previous,
            second: previous_total,
        });
        let child_index = vector.close_source_telescope(5, index);
        let field = |name| IndexedField {
            name,
            domain: integer,
        };
        let data = IndexedData {
            parameters: Vec::new(),
            fields: vec![field(length_name), field(total_name)],
            indices: vec![length_name, total_name],
            cases: vec![
                IndexedCase {
                    payload: Vec::new(),
                    constraints: nil_constraints,
                    child_indices: Vec::new(),
                },
                IndexedCase {
                    payload: payload_names.map(field).to_vec(),
                    constraints: cons_constraints,
                    child_indices: vec![child_index],
                },
            ],
            level_arity: 0,
        };
        let declared = data
            .declare(&mut vector.arena, &mut vector.declarations)
            .unwrap();
        (vector, declared)
    }

    /// An assumed proof of Cons's constraints at these values.
    fn cons_evidence(
        &mut self,
        declared: &DeclaredIndexedData,
        values: [TermHandle; 5],
    ) -> TermHandle {
        let constraints = declared.data.cases[1].constraints;
        let type_term = self.arena.apply_arguments(constraints, &values);
        assume(&mut self.arena, &mut self.declarations, type_term)
    }
}

fn vector_budget(source_like: bool) {
    let (mut vector, declared) = Vector::new(source_like);
    let instance = declared.at(&mut vector.arena, &[]).unwrap();
    let (zero, one, ten, eighty) = (vector.zero, vector.one, vector.ten, vector.eighty);

    // (a) the family at an index, and (b) its constructor values.
    let arena = &mut vector.arena;
    let zero_zero = arena.insert(Term::Pair {
        first: zero,
        second: zero,
    });
    let at_zero = instance.family_type(arena, zero_zero);
    let reflexive = arena.insert(Term::Refl {
        ty: vector.integer,
        value: zero,
    });
    let nil_evidence = arena.insert(Term::Pair {
        first: reflexive,
        second: reflexive,
    });
    let nil = instance
        .constructor(
            arena,
            ConstructorArguments {
                case: 0,
                fields: &[zero, zero],
                payload: &[],
                constraints: nil_evidence,
                children: &[],
            },
        )
        .unwrap();
    let cons_evidence = vector.cons_evidence(&declared, [one, one, zero, zero, one]);
    let cons = instance
        .constructor(
            &mut vector.arena,
            ConstructorArguments {
                case: 1,
                fields: &[one, one],
                payload: &[zero, zero, one],
                constraints: cons_evidence,
                children: &[nil.value],
            },
        )
        .unwrap();
    let ctx = checked_context(&mut vector.arena, &vector.declarations, 0);
    checked(
        &mut vector.arena,
        &ctx,
        nil.value,
        at_zero,
        "indexed vector Nil at (0, 0)",
    );
    let one_one = vector.arena.insert(Term::Pair {
        first: one,
        second: one,
    });
    let at_one = instance.family_type(&mut vector.arena, one_one);
    checked(
        &mut vector.arena,
        &ctx,
        cons.value,
        at_one,
        "indexed vector Cons at (1, 1)",
    );

    // (c) the induction over Total <= 10 * Length.
    let arena = &mut vector.arena;
    let i = arena.insert(Term::Variable(0));
    let length = arena.insert(Term::Fst { pair: i });
    let total = arena.insert(Term::Snd { pair: i });
    let (authored_length, authored_total) = if source_like {
        (
            arena.insert(Term::Variable(1)),
            arena.insert(Term::Variable(0)),
        )
    } else {
        (length, total)
    };
    let authored_length = vector.embed(authored_length);
    let authored_total = vector.embed(authored_total);
    let arena = &mut vector.arena;
    let bound = binary(arena, vector.multiply, ten, authored_length);
    let goal = binary(arena, vector.less_or_equal, authored_total, bound);
    let goal = if source_like {
        let authored = close(arena, vector.scalar, 2, goal);
        let applied = apply(arena, authored, length);
        let raw_goal = apply(arena, applied, total);
        let Term::Lambda { body, .. } = arena.get(authored) else {
            unreachable!()
        };
        let remaining = substitute(arena, body, length);
        let Term::Lambda { body, .. } = arena.get(remaining) else {
            unreachable!()
        };
        let normalized = substitute(arena, body, total);
        let ctx = context(&vector.declarations, 0).extend(instance.index_type);
        let sort = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
        assert!(
            convertible(
                arena,
                &ctx,
                raw_goal,
                normalized,
                sort,
                &mut Budget::new(DEFAULT_CONVERSION_STEPS),
            )
            .unwrap()
        );
        normalized
    } else {
        goal
    };
    let invariant = arena.insert(Term::Lambda {
        domain: instance.index_type,
        body: goal,
    });
    let invariant = instance.declare_invariant(
        arena,
        &mut vector.declarations,
        invariant,
        Level::Constant(0),
    );
    // The per-case arithmetic lemmas, assumed at the type the induction
    // asks for: the integer theory would prove them.
    let mut lemmas = Vec::new();
    for case in 0..declared.data.cases.len() {
        let ty = instance
            .lemma_type(&mut vector.arena, invariant, case)
            .unwrap();
        lemmas.push(assume(&mut vector.arena, &mut vector.declarations, ty));
    }
    let induction = instance
        .induction(&mut vector.arena, &vector.declarations, invariant, &lemmas)
        .unwrap();
    let signature = checked_signature(&mut vector.arena, &vector.declarations, "indexed vector");
    let ctx = Context::empty().with_signature(signature);
    checked(
        &mut vector.arena,
        &ctx,
        induction.theorem,
        induction.theorem_type,
        "indexed vector theorem",
    );
    let applied = vector
        .arena
        .apply_arguments(induction.theorem, &[cons.index, cons.value]);
    let goal = apply(&mut vector.arena, invariant, cons.index);
    checked(
        &mut vector.arena,
        &ctx,
        applied,
        goal,
        "indexed vector theorem at Cons",
    );

    // A closed specialization uses direct evidence instead of the recursor.
    let arena = &mut vector.arena;
    let closed_goal = binary(arena, vector.less_or_equal, ten, eighty);
    let closed_proof = assume(arena, &mut vector.declarations, closed_goal);
    let arena = &mut vector.arena;
    let closed_invariant = arena.insert(Term::Lambda {
        domain: instance.index_type,
        body: closed_goal,
    });
    let (theorem, ty) = instance.constant_invariant_theorem(arena, closed_invariant, closed_proof);
    let ctx = checked_context(arena, &vector.declarations, 0);
    checked(
        arena,
        &ctx,
        theorem,
        ty,
        "indexed vector closed specialization",
    );
    let false_goal = binary(arena, vector.less_or_equal, eighty, ten);
    let false_invariant = arena.insert(Term::Lambda {
        domain: instance.index_type,
        body: false_goal,
    });
    let (_, false_type) = instance.constant_invariant_theorem(arena, false_invariant, closed_proof);
    assert!(
        check_type(
            arena,
            &ctx,
            theorem,
            false_type,
            &mut Budget::new(DEFAULT_CONVERSION_STEPS)
        )
        .is_err()
    );
}

#[test]
fn indexed_vector_constructors_and_induction_fit_the_default_budget() {
    vector_budget(false);
}

#[test]
fn indexed_vector_with_source_alias_and_embeddings_fits_the_default_budget() {
    vector_budget(true);
}

/// `Cons(previous: 1, ...)` requires its tail at `(1, 0)`; a tail at
/// `(0, 0)` is refused. Its positive twin, with `previous: 0`, checks.
#[test]
fn constructor_with_a_child_at_the_wrong_index_is_rejected() {
    let (mut vector, declared) = Vector::new(false);
    let instance = declared.at(&mut vector.arena, &[]).unwrap();
    let (zero, one) = (vector.zero, vector.one);
    let reflexive = vector.arena.insert(Term::Refl {
        ty: vector.integer,
        value: zero,
    });
    let nil_evidence = vector.arena.insert(Term::Pair {
        first: reflexive,
        second: reflexive,
    });
    let nil = instance
        .constructor(
            &mut vector.arena,
            ConstructorArguments {
                case: 0,
                fields: &[zero, zero],
                payload: &[],
                constraints: nil_evidence,
                children: &[],
            },
        )
        .unwrap();
    let cons = |vector: &mut Vector, previous| {
        let evidence = vector.cons_evidence(&declared, [one, one, previous, zero, one]);
        instance
            .constructor(
                &mut vector.arena,
                ConstructorArguments {
                    case: 1,
                    fields: &[one, one],
                    payload: &[previous, zero, one],
                    constraints: evidence,
                    children: &[nil.value],
                },
            )
            .unwrap()
    };
    let right = cons(&mut vector, zero);
    let wrong = cons(&mut vector, one);
    let context = checked_context(&mut vector.arena, &vector.declarations, 0);
    let right_type = instance.family_type(&mut vector.arena, right.index);
    checked(
        &mut vector.arena,
        &context,
        right.value,
        right_type,
        "Cons with its tail at (0, 0)",
    );
    let wrong_type = instance.family_type(&mut vector.arena, wrong.index);
    let mut budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    let refused = check_type(
        &mut vector.arena,
        &context,
        wrong.value,
        wrong_type,
        &mut budget,
    );
    eprintln!(
        "Cons requiring its tail at (1, 0): {} kernel steps, {refused:?}",
        DEFAULT_CONVERSION_STEPS - budget.remaining()
    );
    assert!(
        matches!(refused, Err(CoreError::ArgumentTypeMismatch { .. })),
        "{refused:?}"
    );
}
