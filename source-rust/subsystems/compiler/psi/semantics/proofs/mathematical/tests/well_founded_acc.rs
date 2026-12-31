// Integration tests proving well-founded `Nat` division/modulo and soundness rejections via native `Acc` inductives with zero assumptions.

//! Option C Well-Founded Recursion via Accessibility (`Acc`) — Zero New Kernel Rules, Zero Assumptions.
//!
//! Directly tests whether Option C's unified native inductives support:
//! 1. `Acc<u, v> (A : Type u) (R : A -> A -> Type v) : A -> Type max(u, v)` as a higher-order,
//!    indexed, universe-polymorphic native inductive with 0 assumptions, plus 1-step higher-order
//!    iota-reduction of `Acc.rec` on `Acc.intro`.
//! 2. `nat_wf : Π(n : Nat). Acc<0,0> Nat lt n` proved constructively with 0 assumptions.
//! 3. Real `div` and `mod` via well-founded recursion on `Acc Nat lt` (no fuel hack!), with:
//!    - closed computation: `div(17, 5) == 3`, `mod(17, 5) == 2`
//!    - full theorem: `Π(a b : Nat) (hb : lt Zero b). Id Nat (plus (mul (div a b hb) b) (mod a b hb)) a`
//!    - remainder bound: `Π(a b : Nat) (hb : lt Zero b). lt (mod a b hb) b`
//!    - all with empty `judgment_assumption_closure`!
//! 4. Negative soundness tests:
//!    - `no_acc_refl : Π(A : Type 0) (R : A -> A -> Type 0) (x : A). R x x -> Acc A R x -> Empty`
//!      (so `Acc Nat (λ x y. Id Nat x y) Zero` is provably empty!)
//!    - bogus non-decreasing recursive calls rejected by `check_type`.

use std::time::Instant;

use mathematical_kernel::{
    Budget, Context, DEFAULT_CONVERSION_STEPS, Declaration, Level, Sort, Term, TermArena,
    TermHandle, check_signature, check_signature_with_attribution, check_type, convertible,
    declare_inductive_family, judgment_assumption_closure, shift, weak_head_normalize,
};

const WF_BUDGET: u32 = 20_000_000;

/// Minimal named-binder term builder over `TermArena` to keep dependent proofs readable
/// and prevent de Bruijn index arithmetic errors.
struct NamedTermBuilder<'a> {
    arena: &'a mut TermArena,
    scope: Vec<&'static str>, // Outermost first. The innermost matching binder determines the de Bruijn index.
}

impl<'a> NamedTermBuilder<'a> {
    fn new(arena: &'a mut TermArena) -> Self {
        Self {
            arena,
            scope: Vec::new(),
        }
    }

    fn bound_variable(&mut self, name: &str) -> TermHandle {
        let binder_position = self
            .scope
            .iter()
            .rposition(|&binder_name| binder_name == name)
            .unwrap_or_else(|| panic!("unbound variable `{name}` in scope {:?}", self.scope));
        let de_bruijn_index = (self.scope.len() - 1 - binder_position) as u32;
        self.arena.insert(Term::Variable(de_bruijn_index))
    }

    fn constant_without_levels(&mut self, declaration: u32) -> TermHandle {
        self.arena.insert(Term::Constant {
            declaration,
            levels: Vec::new(),
        })
    }

    fn constant_with_levels(&mut self, declaration: u32, levels: Vec<Level>) -> TermHandle {
        self.arena.insert(Term::Constant {
            declaration,
            levels,
        })
    }

    fn type_at_level(&mut self, level: u32) -> TermHandle {
        self.arena
            .insert(Term::Sort(Sort::Type(Level::Constant(level))))
    }

    fn type_level(&mut self, level: Level) -> TermHandle {
        self.arena.insert(Term::Sort(Sort::Type(level)))
    }

    fn enter_binder(&mut self, name: &'static str, domain: TermHandle) -> TermHandle {
        self.scope.push(name);
        domain
    }

    // Keep each nested binder and definition in its own `#[inline(never)]` function.
    // Inlining the entire well-founded division proof into one function exhausts
    // LLVM's stack during `-C opt-level=3` optimization on `x86_64-pc-windows-msvc`.
    #[inline(never)]
    fn build_pi(
        &mut self,
        domains: &[TermHandle],
        build_codomain: impl FnOnce(&mut Self) -> TermHandle,
    ) -> TermHandle {
        let codomain = build_codomain(self);
        self.finish_pi(domains, codomain)
    }

    #[inline(never)]
    fn build_lam(
        &mut self,
        domains: &[TermHandle],
        build_body: impl FnOnce(&mut Self) -> TermHandle,
    ) -> TermHandle {
        let body = build_body(self);
        self.finish_lam(domains, body)
    }

    #[inline(never)]
    fn build_definition(
        &mut self,
        build: impl FnOnce(&mut Self) -> (TermHandle, TermHandle),
    ) -> (TermHandle, TermHandle) {
        build(self)
    }

    fn finish_pi(&mut self, domains: &[TermHandle], mut codomain: TermHandle) -> TermHandle {
        for &domain in domains.iter().rev() {
            self.scope.pop();
            codomain = self.arena.insert(Term::Pi { domain, codomain });
        }
        codomain
    }

    fn finish_lam(&mut self, domains: &[TermHandle], mut body: TermHandle) -> TermHandle {
        for &domain in domains.iter().rev() {
            self.scope.pop();
            body = self.arena.insert(Term::Lambda { domain, body });
        }
        body
    }

    fn finish_pi_and_lam(
        &mut self,
        domains: &[TermHandle],
        mut codomain: TermHandle,
        mut body: TermHandle,
    ) -> (TermHandle, TermHandle) {
        for &domain in domains.iter().rev() {
            self.scope.pop();
            codomain = self.arena.insert(Term::Pi { domain, codomain });
            body = self.arena.insert(Term::Lambda { domain, body });
        }
        (codomain, body)
    }

    fn arrow(&mut self, domain: TermHandle, codomain: TermHandle) -> TermHandle {
        let shifted = shift(self.arena, codomain, 0, 1);
        self.arena.insert(Term::Pi {
            domain,
            codomain: shifted,
        })
    }

    fn apps(&mut self, head: TermHandle, arguments: &[TermHandle]) -> TermHandle {
        self.arena.apply_arguments(head, arguments)
    }

    fn id(&mut self, value_type: TermHandle, left: TermHandle, right: TermHandle) -> TermHandle {
        self.arena.insert(Term::Id {
            ty: value_type,
            left,
            right,
        })
    }

    fn refl(&mut self, value_type: TermHandle, value: TermHandle) -> TermHandle {
        self.arena.insert(Term::Refl {
            ty: value_type,
            value,
        })
    }

    fn eliminate_void(
        &mut self,
        declarations: CoreDeclarations,
        value_type: TermHandle,
        scrutinee: TermHandle,
    ) -> TermHandle {
        let void = self.constant_without_levels(declarations.void);
        let void_recursor =
            self.constant_with_levels(declarations.void_rec, vec![Level::Constant(0)]);
        let type_under_binder = shift(self.arena, value_type, 0, 1);
        let motive = self.arena.insert(Term::Lambda {
            domain: void,
            body: type_under_binder,
        });
        self.apps(void_recursor, &[motive, scrutinee])
    }

    fn two(&mut self) -> TermHandle {
        self.arena.insert(Term::Two)
    }

    fn two_zero(&mut self) -> TermHandle {
        self.arena.insert(Term::TwoZero)
    }

    /// Lift an equality of arguments through a function.
    fn cong(
        &mut self,
        argument_type: TermHandle,
        result_type: TermHandle,
        function: TermHandle,
        from: TermHandle,
        to: TermHandle,
        equality_proof: TermHandle,
    ) -> TermHandle {
        let start_under_binder = shift(self.arena, from, 0, 1);
        let argument_type_under_binder = shift(self.arena, argument_type, 0, 1);
        let start_image = self.apps(function, &[from]);
        let start_image_under_two_binders = shift(self.arena, start_image, 0, 2);
        let function_under_two_binders = shift(self.arena, function, 0, 2);
        let result_type_under_two_binders = shift(self.arena, result_type, 0, 2);
        let bound_endpoint = self.arena.insert(Term::Variable(0));
        let endpoint_under_proof = self.arena.insert(Term::Variable(1));
        let equality_type = self.id(
            argument_type_under_binder,
            start_under_binder,
            bound_endpoint,
        );
        let endpoint_image = self.apps(function_under_two_binders, &[endpoint_under_proof]);
        let body = self.id(
            result_type_under_two_binders,
            start_image_under_two_binders,
            endpoint_image,
        );
        let inner = self.arena.insert(Term::Lambda {
            domain: equality_type,
            body,
        });
        let motive = self.arena.insert(Term::Lambda {
            domain: argument_type,
            body: inner,
        });
        let base = self.refl(result_type, start_image);
        self.arena.insert(Term::IdEliminate {
            motive,
            base,
            endpoint: to,
            proof: equality_proof,
        })
    }

    /// Compose two equality proofs that share the middle term.
    fn id_trans(
        &mut self,
        value_type: TermHandle,
        start: TermHandle,
        middle: TermHandle,
        end: TermHandle,
        first_equality: TermHandle,
        second_equality: TermHandle,
    ) -> TermHandle {
        let type_under_binder = shift(self.arena, value_type, 0, 1);
        let middle_under_binder = shift(self.arena, middle, 0, 1);
        let type_under_two_binders = shift(self.arena, value_type, 0, 2);
        let start_under_two_binders = shift(self.arena, start, 0, 2);
        let bound_endpoint = self.arena.insert(Term::Variable(0));
        let endpoint_under_proof = self.arena.insert(Term::Variable(1));
        let endpoint_equality_type =
            self.id(type_under_binder, middle_under_binder, bound_endpoint);
        let body = self.id(
            type_under_two_binders,
            start_under_two_binders,
            endpoint_under_proof,
        );
        let inner = self.arena.insert(Term::Lambda {
            domain: endpoint_equality_type,
            body,
        });
        let motive = self.arena.insert(Term::Lambda {
            domain: value_type,
            body: inner,
        });
        self.arena.insert(Term::IdEliminate {
            motive,
            base: first_equality,
            endpoint: end,
            proof: second_equality,
        })
    }
}

macro_rules! wf_term {
    ($builder:ident, $name:literal) => {
        $builder.bound_variable($name)
    };
    ($builder:ident, (pi [$(($name:literal : $domain:tt)),+ $(,)?] $body:tt)) => {{
        let domains = [$({
            let domain = wf_term!($builder, $domain);
            $builder.enter_binder($name, domain)
        }),+];
        $builder.build_pi(&domains, |$builder| {
            let _ = &$builder;
            wf_term!($builder, $body)
        })
    }};
    ($builder:ident, (lam [$(($name:literal : $domain:tt)),+ $(,)?] $body:tt)) => {{
        let domains = [$({
            let domain = wf_term!($builder, $domain);
            $builder.enter_binder($name, domain)
        }),+];
        $builder.build_lam(&domains, |$builder| {
            let _ = &$builder;
            wf_term!($builder, $body)
        })
    }};
    ($builder:ident, (arrow $domain:tt, $codomain:tt)) => {{
        let domain = wf_term!($builder, $domain);
        let codomain = wf_term!($builder, $codomain);
        $builder.arrow(domain, codomain)
    }};
    ($builder:ident, (app $head:tt $(, $arg:tt)+ $(,)?)) => {{
        let head = wf_term!($builder, $head);
        let arguments = [$(wf_term!($builder, $arg)),+];
        $builder.apps(head, &arguments)
    }};
    ($builder:ident, (id $carrier:tt, $left:tt, $right:tt)) => {{
        let carrier = wf_term!($builder, $carrier);
        let left = wf_term!($builder, $left);
        let right = wf_term!($builder, $right);
        $builder.id(carrier, left, right)
    }};
    ($builder:ident, (refl $carrier:tt, $value:tt)) => {{
        let carrier = wf_term!($builder, $carrier);
        let value = wf_term!($builder, $value);
        $builder.refl(carrier, value)
    }};
    ($builder:ident, (cong $arg_ty:tt, $res_ty:tt, $func:tt, $from:tt, $to:tt, $eq:tt)) => {{
        let argument_type = wf_term!($builder, $arg_ty);
        let result_type = wf_term!($builder, $res_ty);
        let function = wf_term!($builder, $func);
        let from = wf_term!($builder, $from);
        let to = wf_term!($builder, $to);
        let equality_proof = wf_term!($builder, $eq);
        $builder.cong(argument_type, result_type, function, from, to, equality_proof)
    }};
    ($builder:ident, (trans $carrier:tt, $start:tt, $mid:tt, $end:tt, $first:tt, $second:tt)) => {{
        let carrier = wf_term!($builder, $carrier);
        let start = wf_term!($builder, $start);
        let middle = wf_term!($builder, $mid);
        let end = wf_term!($builder, $end);
        let first = wf_term!($builder, $first);
        let second = wf_term!($builder, $second);
        $builder.id_trans(carrier, start, middle, end, first, second)
    }};
    ($builder:ident, (void_elim $core:expr, $carrier:tt, $scrutinee:tt)) => {{
        let carrier = wf_term!($builder, $carrier);
        let scrutinee = wf_term!($builder, $scrutinee);
        $builder.eliminate_void($core, carrier, scrutinee)
    }};
    ($builder:ident, $handle:ident) => {
        $handle
    };
}

macro_rules! push_wf_def {
    ($builder:ident, $decls:expr, [$(($name:literal : $domain:tt)),+ $(,)?] => $ret:tt := $body:tt) => {{
        let (definition_type, definition_body) = $builder.build_definition(|$builder| {
            let domains = [$({
                let domain = wf_term!($builder, $domain);
                $builder.enter_binder($name, domain)
            }),+];
            let codomain = wf_term!($builder, $ret);
            let body_term = wf_term!($builder, $body);
            $builder.finish_pi_and_lam(&domains, codomain, body_term)
        });
        let declaration_index = $decls.len() as u32;
        $decls.push(Declaration::definition(0, definition_type, definition_body));
        declaration_index
    }};
}

/// Indices of the core native inductives (`Void`, `Acc`, `Nat`, `Le`, `Sum`).
#[derive(Clone, Copy)]
struct CoreDeclarations {
    void: u32,
    void_rec: u32,
    acc: u32,
    acc_intro: u32,
    acc_rec: u32,
    nat: u32,
    zero: u32,
    succ: u32,
    nat_rec: u32,
    le: u32,
    le_refl: u32,
    le_step: u32,
    le_rec: u32,
    sum: u32,
    inl: u32,
    inr: u32,
    sum_rec: u32,
}

fn declare_void(arena: &mut TermArena, base: u32) -> Vec<Declaration> {
    let type_zero = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    declare_inductive_family(arena, base, 0, 0, type_zero, &[])
}

fn declare_acc(arena: &mut TermArena, base: u32) -> Vec<Declaration> {
    let mut builder = NamedTermBuilder::new(arena);
    let level_u = Level::Parameter(0);
    let level_v = Level::Parameter(1);
    let type_u = builder.type_level(level_u.clone());
    let type_v = builder.type_level(level_v.clone());
    let type_max = builder.type_level(level_u.clone().maximum(level_v.clone()));
    let acc_const = builder.constant_with_levels(base, vec![level_u, level_v]);

    // Acc<u,v> (A : Type u) (R : A -> A -> Type v) : A -> Type max(u, v)
    let accessibility_type = wf_term!(
        builder,
        (pi [("A": type_u), ("R": (pi [("_": "A")] (arrow "A", type_v)))] (arrow "A", type_max))
    );

    // Acc.intro : Π(A : Type u) (R : A -> A -> Type v) (x : A).
    //             (Π(y : A). R y x -> Acc<u,v> A R y) -> Acc<u,v> A R x
    let constructor_type = wf_term!(
        builder,
        (pi [
            ("A": type_u),
            ("R": (pi [("_": "A")] (arrow "A", type_v))),
            ("x": "A"),
            ("_f": (pi [("y": "A"), ("_h": (app "R", "y", "x"))] (app acc_const, "A", "R", "y")))
        ] (app acc_const, "A", "R", "x"))
    );

    declare_inductive_family(arena, base, 2, 2, accessibility_type, &[constructor_type])
}

fn declare_nat(arena: &mut TermArena, base: u32) -> Vec<Declaration> {
    let mut builder = NamedTermBuilder::new(arena);
    let type_zero = builder.type_at_level(0);
    let nat = builder.constant_without_levels(base);
    let succ_ty = builder.arrow(nat, nat);
    declare_inductive_family(arena, base, 0, 0, type_zero, &[nat, succ_ty])
}

fn declare_le(arena: &mut TermArena, base: u32, nat_decl: u32, succ_decl: u32) -> Vec<Declaration> {
    let mut builder = NamedTermBuilder::new(arena);
    let type_zero = builder.type_at_level(0);
    let nat = builder.constant_without_levels(nat_decl);
    let succ = builder.constant_without_levels(succ_decl);
    let le = builder.constant_without_levels(base);

    let le_ty = wf_term!(builder, (pi [("n": nat)] (arrow nat, type_zero)));
    let refl_type = wf_term!(builder, (pi [("n": nat)] (app le, "n", "n")));
    let step_type = wf_term!(
        builder,
        (pi [("n": nat), ("m": nat), ("_h": (app le, "n", "m"))] (app le, "n", (app succ, "m")))
    );

    declare_inductive_family(arena, base, 0, 1, le_ty, &[refl_type, step_type])
}

fn declare_sum(arena: &mut TermArena, base: u32) -> Vec<Declaration> {
    let mut builder = NamedTermBuilder::new(arena);
    let level_u = Level::Parameter(0);
    let level_v = Level::Parameter(1);
    let type_u = builder.type_level(level_u.clone());
    let type_v = builder.type_level(level_v.clone());
    let type_max = builder.type_level(level_u.clone().maximum(level_v.clone()));
    let sum_const = builder.constant_with_levels(base, vec![level_u, level_v]);

    let sum_type = wf_term!(builder, (pi [("A": type_u), ("B": type_v)] type_max));
    let inl_type = wf_term!(
        builder,
        (pi [("A": type_u), ("B": type_v), ("_a": "A")] (app sum_const, "A", "B"))
    );
    let inr_type = wf_term!(
        builder,
        (pi [("A": type_u), ("B": type_v), ("_b": "B")] (app sum_const, "A", "B"))
    );

    declare_inductive_family(arena, base, 2, 2, sum_type, &[inl_type, inr_type])
}

fn declare_core_inductives(arena: &mut TermArena) -> (Vec<Declaration>, CoreDeclarations) {
    let mut declarations = Vec::new();
    let void = declarations.len() as u32;
    declarations.extend(declare_void(arena, void));
    let acc = declarations.len() as u32;
    declarations.extend(declare_acc(arena, acc));
    let nat = declarations.len() as u32;
    declarations.extend(declare_nat(arena, nat));
    let succ = nat + 2;
    let le = declarations.len() as u32;
    declarations.extend(declare_le(arena, le, nat, succ));
    let sum = declarations.len() as u32;
    declarations.extend(declare_sum(arena, sum));

    (
        declarations,
        CoreDeclarations {
            void,
            void_rec: void + 1,
            acc,
            acc_intro: acc + 1,
            acc_rec: acc + 2,
            nat,
            zero: nat + 1,
            succ,
            nat_rec: nat + 3,
            le,
            le_refl: le + 1,
            le_step: le + 2,
            le_rec: le + 3,
            sum,
            inl: sum + 1,
            inr: sum + 2,
            sum_rec: sum + 3,
        },
    )
}

fn nat_lit(arena: &mut TermArena, core: CoreDeclarations, value: u32) -> TermHandle {
    let mut numeral = arena.insert(Term::Constant {
        declaration: core.zero,
        levels: Vec::new(),
    });
    let succ = arena.insert(Term::Constant {
        declaration: core.succ,
        levels: Vec::new(),
    });
    for _ in 0..value {
        numeral = arena.apply_arguments(succ, &[numeral]);
    }
    numeral
}

/// Build a closed proof of `Le (Succ Zero) (nat_lit value)` for `value >= 1`.
fn proof_lt_zero(arena: &mut TermArena, core: CoreDeclarations, value: u32) -> TermHandle {
    assert!(value >= 1, "value must be >= 1");
    let one = nat_lit(arena, core, 1);
    let le_refl = arena.insert(Term::Constant {
        declaration: core.le_refl,
        levels: Vec::new(),
    });
    let le_step = arena.insert(Term::Constant {
        declaration: core.le_step,
        levels: Vec::new(),
    });
    let mut proof = arena.apply_arguments(le_refl, &[one]);
    for current in 1..value {
        let current_term = nat_lit(arena, core, current);
        proof = arena.apply_arguments(le_step, &[one, current_term, proof]);
    }
    proof
}

// ============================================================================
// Test 1: `Acc` declaration + 1-step higher-order iota-reduction
// ============================================================================

#[test]
fn test_1_acc_declaration_and_higher_order_iota() {
    eprintln!("\n=== Test 1: Acc Declaration & Higher-Order Iota-Reduction ===");
    let mut arena = TermArena::new();
    let started = Instant::now();
    let declarations = declare_acc(&mut arena, 0);
    let mut budget = Budget::new(WF_BUDGET);
    let signature = check_signature(&mut arena, &declarations, &mut budget).unwrap();
    let elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
    let steps = WF_BUDGET - budget.remaining();

    let level_zero = Level::Constant(0);
    let acc_const = arena.insert(Term::Constant {
        declaration: 0,
        levels: vec![level_zero.clone(), level_zero.clone()],
    });
    let intro_const = arena.insert(Term::Constant {
        declaration: 1,
        levels: vec![level_zero.clone(), level_zero.clone()],
    });
    let rec_const = arena.insert(Term::Constant {
        declaration: 2,
        levels: vec![level_zero.clone(), level_zero.clone(), level_zero],
    });
    assert!(
        judgment_assumption_closure(&arena, &signature, &[acc_const, intro_const, rec_const])
            .is_empty()
    );
    eprintln!(
        "  Acc<u,v> decl            : {:>7} steps | {:>5} terms | {:>7.2} ms | 0 assumptions",
        steps,
        arena.len(),
        elapsed_ms
    );

    // Check 1-step higher-order iota-reduction:
    // Acc.rec A R P step x (Acc.intro A R x f)
    //   ==>  step x f (λ (y : A) (h : R y x). Acc.rec A R P step y (f y h))
    let (context, lhs, rhs, expected_type) = {
        let mut builder = NamedTermBuilder::new(&mut arena);
        let type_zero = builder.type_at_level(0);
        let acc00 = acc_const;
        let intro00 = intro_const;
        let rec000 = rec_const;
        let mut context = Context::empty().with_signature(signature);

        context = context.extend(type_zero);
        builder.scope.push("A");
        let relation_type = wf_term!(builder, (pi [("_": "A")] (arrow "A", type_zero)));
        context = context.extend(relation_type);
        builder.scope.push("R");
        let motive_type = wf_term!(
            builder,
            (pi [("x": "A")] (arrow (app acc00, "A", "R", "x"), type_zero))
        );
        context = context.extend(motive_type);
        builder.scope.push("P");
        let step_type = wf_term!(
            builder,
            (pi [
                ("x": "A"),
                ("f": (pi [("y": "A"), ("_h": (app "R", "y", "x"))] (app acc00, "A", "R", "y"))),
                ("_ih": (pi [("y": "A"), ("h": (app "R", "y", "x"))] (app "P", "y", (app "f", "y", "h"))))
            ] (app "P", "x", (app intro00, "A", "R", "x", "f")))
        );
        context = context.extend(step_type);
        builder.scope.push("step");
        let element_type = builder.bound_variable("A");
        context = context.extend(element_type);
        builder.scope.push("x");
        let fiber_type = wf_term!(
            builder,
            (pi [("y": "A"), ("_h": (app "R", "y", "x"))] (app acc00, "A", "R", "y"))
        );
        context = context.extend(fiber_type);
        builder.scope.push("f");

        let intro_xf = wf_term!(builder, (app intro00, "A", "R", "x", "f"));
        let lhs = wf_term!(builder, (app rec000, "A", "R", "P", "step", "x", intro_xf));
        let rec_ih = wf_term!(
            builder,
            (lam [("y": "A"), ("h": (app "R", "y", "x"))]
                (app rec000, "A", "R", "P", "step", "y", (app "f", "y", "h")))
        );
        let rhs = wf_term!(builder, (app "step", "x", "f", rec_ih));
        let expected_type = wf_term!(builder, (app "P", "x", intro_xf));
        (context, lhs, rhs, expected_type)
    };

    let mut whnf_budget = Budget::new(1);
    let whnf = weak_head_normalize(&mut arena, context.signature(), lhs, &mut whnf_budget).unwrap();
    assert_eq!(
        1 - whnf_budget.remaining(),
        1,
        "Acc.rec on Acc.intro must take exactly 1 iota step"
    );
    assert!(
        arena.structurally_equal(whnf, rhs),
        "1-step WHNF of Acc.rec on Acc.intro must match higher-order RHS structurally"
    );

    let mut conversion_budget = Budget::new(WF_BUDGET);
    assert!(
        convertible(
            &mut arena,
            &context,
            lhs,
            rhs,
            expected_type,
            &mut conversion_budget
        )
        .unwrap()
    );
    eprintln!(
        "  Acc.rec higher-order iota: 1 WHNF step | {} conv steps (PASS)",
        WF_BUDGET - conversion_budget.remaining()
    );
}

// ============================================================================
// Tests 2, 3, 4: `nat_wf`, real `div`/`mod` without fuel, `div*b + mod = a`,
//                closed computation `div(17,5)=3`, `mod(17,5)=2`, & negative tests
// ============================================================================

#[derive(Clone, Copy)]
struct OrderAndWfDeclarations {
    lt: u32,
    pred_le: u32,
    no_lt_zero: u32,
    nat_wf: u32,
}

#[inline(never)]
fn build_order_and_wf_declarations(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: CoreDeclarations,
) -> OrderAndWfDeclarations {
    let mut builder = NamedTermBuilder::new(arena);
    let nat = builder.constant_without_levels(core.nat);
    let zero = builder.constant_without_levels(core.zero);
    let succ = builder.constant_without_levels(core.succ);
    let le = builder.constant_without_levels(core.le);
    let le_refl = builder.constant_without_levels(core.le_refl);
    let le_step = builder.constant_without_levels(core.le_step);
    let le_rec = builder.constant_with_levels(core.le_rec, vec![Level::Constant(0)]);
    let nat_rec = builder.constant_with_levels(core.nat_rec, vec![Level::Constant(0)]);
    let nat_rec1 = builder.constant_with_levels(core.nat_rec, vec![Level::Constant(1)]);
    let acc00 =
        builder.constant_with_levels(core.acc, vec![Level::Constant(0), Level::Constant(0)]);
    let intro00 =
        builder.constant_with_levels(core.acc_intro, vec![Level::Constant(0), Level::Constant(0)]);
    let void = builder.constant_without_levels(core.void);
    let type_zero = builder.type_at_level(0);
    let two = builder.two();
    let two_zero = builder.two_zero();

    // 1. lt : Nat -> Nat -> Type 0 := λ a b. Le (Succ a) b
    let lt_decl = push_wf_def!(builder, declarations, [("a": nat), ("b": nat)] => type_zero := (app le, (app succ, "a"), "b"));
    let lt = builder.constant_without_levels(lt_decl);

    // 2. pred : Nat -> Nat
    let pred_decl = push_wf_def!(
        builder, declarations, [("n": nat)] => nat :=
        (app nat_rec, (lam [("_": nat)] nat), zero, (lam [("k": nat), ("_ih": nat)] "k"), "n")
    );
    let pred = builder.constant_without_levels(pred_decl);

    // 3. le_trans : Π(a b c : Nat). Le a b -> Le b c -> Le a c
    let le_trans_decl = push_wf_def!(
        builder, declarations,
        [("a": nat), ("b": nat), ("c": nat), ("hab": (app le, "a", "b")), ("hbc": (app le, "b", "c"))] =>
        (app le, "a", "c") :=
        (app le_rec, "b",
            (lam [("k": nat), ("_": (app le, "b", "k"))] (app le, "a", "k")),
            "hab",
            (lam [("m": nat), ("_hbm": (app le, "b", "m")), ("ih": (app le, "a", "m"))] (app le_step, "a", "m", "ih")),
            "c", "hbc")
    );
    let le_trans = builder.constant_without_levels(le_trans_decl);

    // 4. le_pred_self : Π(m : Nat). Le (pred m) m
    let le_pred_self_decl = push_wf_def!(
        builder, declarations, [("m": nat)] => (app le, (app pred, "m"), "m") :=
        (app nat_rec,
            (lam [("k": nat)] (app le, (app pred, "k"), "k")),
            (app le_refl, zero),
            (lam [("k": nat), ("_ih": (app le, (app pred, "k"), "k"))] (app le_step, "k", "k", (app le_refl, "k"))),
            "m")
    );
    let le_pred_self = builder.constant_without_levels(le_pred_self_decl);

    // 5. pred_le : Π(a b : Nat). Le a b -> Le (pred a) (pred b)
    let pred_le_decl = push_wf_def!(
        builder, declarations,
        [("a": nat), ("b": nat), ("h": (app le, "a", "b"))] =>
        (app le, (app pred, "a"), (app pred, "b")) :=
        (app le_rec, "a",
            (lam [("k": nat), ("_": (app le, "a", "k"))] (app le, (app pred, "a"), (app pred, "k"))),
            (app le_refl, (app pred, "a")),
            (lam [("m": nat), ("_ham": (app le, "a", "m")), ("ih": (app le, (app pred, "a"), (app pred, "m")))]
                (app le_trans, (app pred, "a"), (app pred, "m"), "m", "ih", (app le_pred_self, "m"))),
            "b", "h")
    );
    let pred_le = builder.constant_without_levels(pred_le_decl);

    // 6. is_zero_empty : Nat -> Type 0 (Zero => Void, Succ _ => Two)
    let is_zero_empty_decl = push_wf_def!(
        builder, declarations, [("n": nat)] => type_zero :=
        (app nat_rec1, (lam [("_": nat)] type_zero), void, (lam [("_k": nat), ("_ih": type_zero)] two), "n")
    );
    let is_zero_empty = builder.constant_without_levels(is_zero_empty_decl);

    // 7. no_lt_zero : Π(y : Nat). Le (Succ y) Zero -> Void
    let no_lt_zero_decl = push_wf_def!(
        builder, declarations,
        [("y": nat), ("h": (app le, (app succ, "y"), zero))] => void :=
        (app le_rec, (app succ, "y"),
            (lam [("k": nat), ("_": (app le, (app succ, "y"), "k"))] (app is_zero_empty, "k")),
            two_zero,
            (lam [("m": nat), ("_h": (app le, (app succ, "y"), "m")), ("_ih": (app is_zero_empty, "m"))] two_zero),
            zero, "h")
    );
    let no_lt_zero = builder.constant_without_levels(no_lt_zero_decl);

    // 8. wf_aux : Π(n : Nat) (y : Nat). lt y n -> Acc<0,0> Nat lt y
    let wf_aux_decl = push_wf_def!(
        builder, declarations,
        [("n": nat)] => (pi [("y": nat), ("_h": (app lt, "y", "n"))] (app acc00, nat, lt, "y")) :=
        (app nat_rec,
            (lam [("k": nat)] (pi [("y": nat), ("_h": (app lt, "y", "k"))] (app acc00, nat, lt, "y"))),
            (lam [("y": nat), ("h": (app lt, "y", zero))]
                (void_elim core, (app acc00, nat, lt, "y"), (app no_lt_zero, "y", "h"))),
            (lam [
                ("k": nat),
                ("ih": (pi [("z": nat), ("_hz": (app lt, "z", "k"))] (app acc00, nat, lt, "z"))),
                ("y": nat),
                ("h": (app lt, "y", (app succ, "k")))
            ] (app intro00, nat, lt, "y",
                (lam [("z": nat), ("hz": (app lt, "z", "y"))]
                    (app "ih", "z",
                        (app le_trans, (app succ, "z"), "y", "k", "hz",
                            (app pred_le, (app succ, "y"), (app succ, "k"), "h")))))),
            "n")
    );
    let wf_aux = builder.constant_without_levels(wf_aux_decl);

    // 9. nat_wf : Π(n : Nat). Acc<0,0> Nat lt n
    let nat_wf_decl = push_wf_def!(
        builder, declarations,
        [("n": nat)] => (app acc00, nat, lt, "n") :=
        (app intro00, nat, lt, "n", (app wf_aux, "n"))
    );

    OrderAndWfDeclarations {
        lt: lt_decl,
        pred_le: pred_le_decl,
        no_lt_zero: no_lt_zero_decl,
        nat_wf: nat_wf_decl,
    }
}

#[derive(Clone, Copy)]
struct ArithmeticDeclarations {
    plus: u32,
    mul: u32,
    sub: u32,
    lt_dec: u32,
    sub_lt: u32,
    plus_assoc: u32,
    add_sub_cancel: u32,
}

#[inline(never)]
fn build_arithmetic_declarations(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: CoreDeclarations,
    order: OrderAndWfDeclarations,
) -> ArithmeticDeclarations {
    let mut builder = NamedTermBuilder::new(arena);
    let nat = builder.constant_without_levels(core.nat);
    let zero = builder.constant_without_levels(core.zero);
    let succ = builder.constant_without_levels(core.succ);
    let le = builder.constant_without_levels(core.le);
    let le_refl = builder.constant_without_levels(core.le_refl);
    let le_step = builder.constant_without_levels(core.le_step);
    let le_rec = builder.constant_with_levels(core.le_rec, vec![Level::Constant(0)]);
    let nat_rec = builder.constant_with_levels(core.nat_rec, vec![Level::Constant(0)]);
    let sum00 =
        builder.constant_with_levels(core.sum, vec![Level::Constant(0), Level::Constant(0)]);
    let inl00 =
        builder.constant_with_levels(core.inl, vec![Level::Constant(0), Level::Constant(0)]);
    let inr00 =
        builder.constant_with_levels(core.inr, vec![Level::Constant(0), Level::Constant(0)]);
    let sum_rec = builder.constant_with_levels(
        core.sum_rec,
        vec![Level::Constant(0), Level::Constant(0), Level::Constant(0)],
    );
    let lt = builder.constant_without_levels(order.lt);
    let pred_le = builder.constant_without_levels(order.pred_le);
    let no_lt_zero = builder.constant_without_levels(order.no_lt_zero);
    let nat_to_nat = builder.arrow(nat, nat);

    // 10. plus : Nat -> Nat -> Nat
    let plus_decl = push_wf_def!(
        builder, declarations, [("a": nat), ("b": nat)] => nat :=
        (app nat_rec, (lam [("_": nat)] nat), "b", (lam [("_k": nat), ("ih": nat)] (app succ, "ih")), "a")
    );
    let plus = builder.constant_without_levels(plus_decl);

    // 11. mul : Nat -> Nat -> Nat
    let mul_decl = push_wf_def!(
        builder, declarations, [("a": nat), ("b": nat)] => nat :=
        (app nat_rec, (lam [("_": nat)] nat), zero, (lam [("_k": nat), ("ih": nat)] (app plus, "b", "ih")), "a")
    );

    // 12. sub : Nat -> Nat -> Nat
    let sub_decl = push_wf_def!(
        builder, declarations, [("a": nat)] => nat_to_nat :=
        (app nat_rec,
            (lam [("_": nat)] nat_to_nat),
            (lam [("_b": nat)] zero),
            (lam [("a'": nat), ("ih": nat_to_nat), ("b": nat)]
                (app nat_rec,
                    (lam [("_": nat)] nat),
                    (app succ, "a'"),
                    (lam [("b'": nat), ("_ih_b": nat)] (app "ih", "b'")),
                    "b")),
            "a")
    );
    let sub = builder.constant_without_levels(sub_decl);

    // 13. le_zero : Π(n : Nat). Le Zero n
    let le_zero_decl = push_wf_def!(
        builder, declarations, [("n": nat)] => (app le, zero, "n") :=
        (app nat_rec,
            (lam [("k": nat)] (app le, zero, "k")),
            (app le_refl, zero),
            (lam [("k": nat), ("ih": (app le, zero, "k"))] (app le_step, zero, "k", "ih")),
            "n")
    );
    let le_zero = builder.constant_without_levels(le_zero_decl);

    // 14. le_succ_mono : Π(a b : Nat). Le a b -> Le (Succ a) (Succ b)
    let le_succ_mono_decl = push_wf_def!(
        builder, declarations,
        [("a": nat), ("b": nat), ("h": (app le, "a", "b"))] =>
        (app le, (app succ, "a"), (app succ, "b")) :=
        (app le_rec, "a",
            (lam [("k": nat), ("_": (app le, "a", "k"))] (app le, (app succ, "a"), (app succ, "k"))),
            (app le_refl, (app succ, "a")),
            (lam [("m": nat), ("_h": (app le, "a", "m")), ("ih": (app le, (app succ, "a"), (app succ, "m")))]
                (app le_step, (app succ, "a"), (app succ, "m"), "ih")),
            "b", "h")
    );
    let le_succ_mono = builder.constant_without_levels(le_succ_mono_decl);

    // 15. lt_dec : Π(a b : Nat). Sum<0,0> (lt a b) (Le b a)
    let lt_dec_decl = push_wf_def!(
        builder, declarations,
        [("a": nat)] => (pi [("b": nat)] (app sum00, (app lt, "a", "b"), (app le, "b", "a"))) :=
        (app nat_rec,
            (lam [("x": nat)] (pi [("b": nat)] (app sum00, (app lt, "x", "b"), (app le, "b", "x")))),
            (lam [("b": nat)]
                (app nat_rec,
                    (lam [("y": nat)] (app sum00, (app lt, zero, "y"), (app le, "y", zero))),
                    (app inr00, (app lt, zero, zero), (app le, zero, zero), (app le_refl, zero)),
                    (lam [("b'": nat), ("_ih_b": (app sum00, (app lt, zero, "b'"), (app le, "b'", zero)))]
                        (app inl00, (app lt, zero, (app succ, "b'")), (app le, (app succ, "b'"), zero),
                            (app le_succ_mono, zero, "b'", (app le_zero, "b'")))),
                    "b")),
            (lam [
                ("a'": nat),
                ("ih_a": (pi [("b": nat)] (app sum00, (app lt, "a'", "b"), (app le, "b", "a'")))),
                ("b": nat)
            ] (app nat_rec,
                (lam [("y": nat)] (app sum00, (app lt, (app succ, "a'"), "y"), (app le, "y", (app succ, "a'")))),
                (app inr00, (app lt, (app succ, "a'"), zero), (app le, zero, (app succ, "a'")),
                    (app le_zero, (app succ, "a'"))),
                (lam [("b'": nat), ("_ih_b": (app sum00, (app lt, (app succ, "a'"), "b'"), (app le, "b'", (app succ, "a'"))))]
                    (app sum_rec,
                        (app lt, "a'", "b'"),
                        (app le, "b'", "a'"),
                        (lam [("_": (app sum00, (app lt, "a'", "b'"), (app le, "b'", "a'")))]
                            (app sum00, (app lt, (app succ, "a'"), (app succ, "b'")), (app le, (app succ, "b'"), (app succ, "a'")))),
                        (lam [("hl": (app lt, "a'", "b'"))]
                            (app inl00, (app lt, (app succ, "a'"), (app succ, "b'")), (app le, (app succ, "b'"), (app succ, "a'")),
                                (app le_succ_mono, (app succ, "a'"), "b'", "hl"))),
                        (lam [("hr": (app le, "b'", "a'"))]
                            (app inr00, (app lt, (app succ, "a'"), (app succ, "b'")), (app le, (app succ, "b'"), (app succ, "a'")),
                                (app le_succ_mono, "b'", "a'", "hr"))),
                        (app "ih_a", "b'"))),
                "b")),
            "a")
    );

    // 16. sub_zero : Π(a : Nat). Id Nat (sub a Zero) a
    let sub_zero_decl = push_wf_def!(
        builder, declarations, [("a": nat)] => (id nat, (app sub, "a", zero), "a") :=
        (app nat_rec,
            (lam [("k": nat)] (id nat, (app sub, "k", zero), "k")),
            (refl nat, zero),
            (lam [("k": nat), ("_ih": (id nat, (app sub, "k", zero), "k"))] (refl nat, (app succ, "k"))),
            "a")
    );
    let sub_zero = builder.constant_without_levels(sub_zero_decl);

    // 17. sub_le : Π(a b : Nat). Le (sub a b) a
    let sub_le_decl = push_wf_def!(
        builder, declarations, [("a": nat)] => (pi [("b": nat)] (app le, (app sub, "a", "b"), "a")) :=
        (app nat_rec,
            (lam [("x": nat)] (pi [("b": nat)] (app le, (app sub, "x", "b"), "x"))),
            (lam [("_b": nat)] (app le_refl, zero)),
            (lam [
                ("a'": nat),
                ("ih_a": (pi [("b": nat)] (app le, (app sub, "a'", "b"), "a'"))),
                ("b": nat)
            ] (app nat_rec,
                (lam [("y": nat)] (app le, (app sub, (app succ, "a'"), "y"), (app succ, "a'"))),
                (app le_refl, (app succ, "a'")),
                (lam [("b'": nat), ("_ih_b": (app le, (app sub, (app succ, "a'"), "b'"), (app succ, "a'")))]
                    (app le_step, (app sub, "a'", "b'"), "a'", (app "ih_a", "b'"))),
                "b")),
            "a")
    );
    let sub_le = builder.constant_without_levels(sub_le_decl);

    // 18. sub_lt : Π(a b : Nat). lt Zero b -> Le b a -> lt (sub a b) a
    let sub_lt_decl = push_wf_def!(
        builder, declarations,
        [("a": nat), ("b": nat)] =>
        (pi [("_hb": (app lt, zero, "b")), ("_hle": (app le, "b", "a"))] (app lt, (app sub, "a", "b"), "a")) :=
        (app nat_rec,
            (lam [("y": nat)] (pi [("_hb": (app lt, zero, "y")), ("_hle": (app le, "y", "a"))] (app lt, (app sub, "a", "y"), "a"))),
            (lam [("hb": (app lt, zero, zero)), ("_hle": (app le, zero, "a"))]
                (void_elim core, (app lt, (app sub, "a", zero), "a"), (app no_lt_zero, zero, "hb"))),
            (lam [
                ("b'": nat),
                ("_ih_b": (pi [("_hb": (app lt, zero, "b'")), ("_hle": (app le, "b'", "a"))] (app lt, (app sub, "a", "b'"), "a"))),
                ("_hb": (app lt, zero, (app succ, "b'")))
            ] (app nat_rec,
                (lam [("x": nat)] (pi [("_hle": (app le, (app succ, "b'"), "x"))] (app lt, (app sub, "x", (app succ, "b'")), "x"))),
                (lam [("hle": (app le, (app succ, "b'"), zero))]
                    (void_elim core, (app lt, (app sub, zero, (app succ, "b'")), zero), (app no_lt_zero, "b'", "hle"))),
                (lam [
                    ("a'": nat),
                    ("_ih_a": (pi [("_hle": (app le, (app succ, "b'"), "a'"))] (app lt, (app sub, "a'", (app succ, "b'")), "a'"))),
                    ("_hle": (app le, (app succ, "b'"), (app succ, "a'")))
                ] (app le_succ_mono, (app sub, "a'", "b'"), "a'", (app sub_le, "a'", "b'"))),
                "a")),
            "b")
    );

    // 19. plus_assoc : Π(a b c : Nat). Id Nat (plus (plus a b) c) (plus a (plus b c))
    let plus_assoc_decl = push_wf_def!(
        builder, declarations,
        [("a": nat)] =>
        (pi [("b": nat), ("c": nat)] (id nat, (app plus, (app plus, "a", "b"), "c"), (app plus, "a", (app plus, "b", "c")))) :=
        (app nat_rec,
            (lam [("x": nat)] (pi [("b": nat), ("c": nat)] (id nat, (app plus, (app plus, "x", "b"), "c"), (app plus, "x", (app plus, "b", "c"))))),
            (lam [("b": nat), ("c": nat)] (refl nat, (app plus, "b", "c"))),
            (lam [
                ("k": nat),
                ("ih": (pi [("b": nat), ("c": nat)] (id nat, (app plus, (app plus, "k", "b"), "c"), (app plus, "k", (app plus, "b", "c"))))),
                ("b": nat),
                ("c": nat)
            ] (cong nat, nat, succ, (app plus, (app plus, "k", "b"), "c"), (app plus, "k", (app plus, "b", "c")), (app "ih", "b", "c"))),
            "a")
    );

    // 20. add_sub_cancel : Π(b a : Nat). Le b a -> Id Nat (plus b (sub a b)) a
    let add_sub_cancel_decl = push_wf_def!(
        builder, declarations,
        [("b": nat)] =>
        (pi [("a": nat), ("_h": (app le, "b", "a"))] (id nat, (app plus, "b", (app sub, "a", "b")), "a")) :=
        (app nat_rec,
            (lam [("y": nat)] (pi [("a": nat), ("_h": (app le, "y", "a"))] (id nat, (app plus, "y", (app sub, "a", "y")), "a"))),
            (lam [("a": nat), ("_h": (app le, zero, "a"))] (app sub_zero, "a")),
            (lam [
                ("b'": nat),
                ("ih_b": (pi [("a": nat), ("_h": (app le, "b'", "a"))] (id nat, (app plus, "b'", (app sub, "a", "b'")), "a"))),
                ("a": nat)
            ] (app nat_rec,
                (lam [("x": nat)] (pi [("_h": (app le, (app succ, "b'"), "x"))] (id nat, (app plus, (app succ, "b'"), (app sub, "x", (app succ, "b'"))), "x"))),
                (lam [("h": (app le, (app succ, "b'"), zero))]
                    (void_elim core, (id nat, (app plus, (app succ, "b'"), (app sub, zero, (app succ, "b'"))), zero), (app no_lt_zero, "b'", "h"))),
                (lam [
                    ("a'": nat),
                    ("_ih_a": (pi [("_h": (app le, (app succ, "b'"), "a'"))] (id nat, (app plus, (app succ, "b'"), (app sub, "a'", (app succ, "b'"))), "a'"))),
                    ("h": (app le, (app succ, "b'"), (app succ, "a'")))
                ] (cong nat, nat, succ,
                    (app plus, "b'", (app sub, "a'", "b'")),
                    "a'",
                    (app "ih_b", "a'", (app pred_le, (app succ, "b'"), (app succ, "a'"), "h")))),
                "a")),
            "b")
    );

    ArithmeticDeclarations {
        plus: plus_decl,
        mul: mul_decl,
        sub: sub_decl,
        lt_dec: lt_dec_decl,
        sub_lt: sub_lt_decl,
        plus_assoc: plus_assoc_decl,
        add_sub_cancel: add_sub_cancel_decl,
    }
}

#[derive(Clone, Copy)]
struct DivModDeclarations {
    div: u32,
    rem: u32,
    div_mod_id: u32,
    mod_lt: u32,
}

#[inline(never)]
fn build_div_mod_declarations(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: CoreDeclarations,
    order: OrderAndWfDeclarations,
    arith: ArithmeticDeclarations,
) -> DivModDeclarations {
    // Declare `DivModResult (a b : Nat) : Type 0` as a 1-constructor dependent native inductive.
    let dm_base = declarations.len() as u32;
    let dm_ctor = dm_base + 1;
    let dm_rec = dm_base + 2;
    {
        let (dm_ty, mk_ty) = {
            let mut builder = NamedTermBuilder::new(arena);
            let nat = builder.constant_without_levels(core.nat);
            let type_zero = builder.type_at_level(0);
            let plus = builder.constant_without_levels(arith.plus);
            let mul = builder.constant_without_levels(arith.mul);
            let lt = builder.constant_without_levels(order.lt);
            let dm = builder.constant_without_levels(dm_base);
            let dm_ty = wf_term!(builder, (pi [("a": nat), ("b": nat)] type_zero));
            let mk_ty = wf_term!(
                builder,
                (pi [
                    ("a": nat),
                    ("b": nat),
                    ("q": nat),
                    ("r": nat),
                    ("_eq": (id nat, (app plus, (app mul, "q", "b"), "r"), "a")),
                    ("_r_lt": (app lt, "r", "b"))
                ] (app dm, "a", "b"))
            );
            (dm_ty, mk_ty)
        };
        declarations.extend(declare_inductive_family(
            arena,
            dm_base,
            0,
            2,
            dm_ty,
            &[mk_ty],
        ));
    }

    let mut builder = NamedTermBuilder::new(arena);
    let nat = builder.constant_without_levels(core.nat);
    let zero = builder.constant_without_levels(core.zero);
    let succ = builder.constant_without_levels(core.succ);
    let le = builder.constant_without_levels(core.le);
    let lt = builder.constant_without_levels(order.lt);
    let plus = builder.constant_without_levels(arith.plus);
    let mul = builder.constant_without_levels(arith.mul);
    let sub = builder.constant_without_levels(arith.sub);
    let lt_dec = builder.constant_without_levels(arith.lt_dec);
    let sub_lt = builder.constant_without_levels(arith.sub_lt);
    let plus_assoc = builder.constant_without_levels(arith.plus_assoc);
    let add_sub_cancel = builder.constant_without_levels(arith.add_sub_cancel);
    let nat_wf = builder.constant_without_levels(order.nat_wf);
    let dm = builder.constant_without_levels(dm_base);
    let mk_dm = builder.constant_without_levels(dm_ctor);
    let dm_rec0 = builder.constant_with_levels(dm_rec, vec![Level::Constant(0)]);
    let acc00 =
        builder.constant_with_levels(core.acc, vec![Level::Constant(0), Level::Constant(0)]);
    let acc_rec000 = builder.constant_with_levels(
        core.acc_rec,
        vec![Level::Constant(0), Level::Constant(0), Level::Constant(0)],
    );
    let sum00 =
        builder.constant_with_levels(core.sum, vec![Level::Constant(0), Level::Constant(0)]);
    let sum_rec000 = builder.constant_with_levels(
        core.sum_rec,
        vec![Level::Constant(0), Level::Constant(0), Level::Constant(0)],
    );

    // Projections `dm_q`, `dm_r`, `dm_eq`, `dm_lt`:
    let dm_q_decl = push_wf_def!(
        builder, declarations,
        [("a": nat), ("b": nat), ("d": (app dm, "a", "b"))] => nat :=
        (app dm_rec0, "a", "b",
            (lam [("_": (app dm, "a", "b"))] nat),
            (lam [
                ("q": nat),
                ("r": nat),
                ("_eq": (id nat, (app plus, (app mul, "q", "b"), "r"), "a")),
                ("_r_lt": (app lt, "r", "b"))
            ] "q"),
            "d")
    );
    let dm_q = builder.constant_without_levels(dm_q_decl);

    let dm_r_decl = push_wf_def!(
        builder, declarations,
        [("a": nat), ("b": nat), ("d": (app dm, "a", "b"))] => nat :=
        (app dm_rec0, "a", "b",
            (lam [("_": (app dm, "a", "b"))] nat),
            (lam [
                ("q": nat),
                ("r": nat),
                ("_eq": (id nat, (app plus, (app mul, "q", "b"), "r"), "a")),
                ("_r_lt": (app lt, "r", "b"))
            ] "r"),
            "d")
    );
    let dm_r = builder.constant_without_levels(dm_r_decl);

    let dm_eq_decl = push_wf_def!(
        builder, declarations,
        [("a": nat), ("b": nat), ("d": (app dm, "a", "b"))] =>
        (id nat, (app plus, (app mul, (app dm_q, "a", "b", "d"), "b"), (app dm_r, "a", "b", "d")), "a") :=
        (app dm_rec0, "a", "b",
            (lam [("x": (app dm, "a", "b"))]
                (id nat, (app plus, (app mul, (app dm_q, "a", "b", "x"), "b"), (app dm_r, "a", "b", "x")), "a")),
            (lam [
                ("q": nat),
                ("r": nat),
                ("eq": (id nat, (app plus, (app mul, "q", "b"), "r"), "a")),
                ("_r_lt": (app lt, "r", "b"))
            ] "eq"),
            "d")
    );
    let dm_eq = builder.constant_without_levels(dm_eq_decl);

    let dm_lt_decl = push_wf_def!(
        builder, declarations,
        [("a": nat), ("b": nat), ("d": (app dm, "a", "b"))] =>
        (app lt, (app dm_r, "a", "b", "d"), "b") :=
        (app dm_rec0, "a", "b",
            (lam [("x": (app dm, "a", "b"))] (app lt, (app dm_r, "a", "b", "x"), "b")),
            (lam [
                ("q": nat),
                ("r": nat),
                ("_eq": (id nat, (app plus, (app mul, "q", "b"), "r"), "a")),
                ("r_lt": (app lt, "r", "b"))
            ] "r_lt"),
            "d")
    );
    let dm_lt = builder.constant_without_levels(dm_lt_decl);

    // 21. div_mod_spec : Π(a b : Nat). lt Zero b -> DivModResult a b
    let div_mod_spec_decl = push_wf_def!(
        builder, declarations,
        [("a": nat), ("b": nat), ("hb": (app lt, zero, "b"))] => (app dm, "a", "b") :=
        (app acc_rec000, nat, lt,
            (lam [("x": nat), ("_acc": (app acc00, nat, lt, "x"))] (app dm, "x", "b")),
            (lam [
                ("x": nat),
                ("_f": (pi [("y": nat), ("_h": (app lt, "y", "x"))] (app acc00, nat, lt, "y"))),
                ("ih": (pi [("y": nat), ("_h": (app lt, "y", "x"))] (app dm, "y", "b")))
            ] (app sum_rec000,
                (app lt, "x", "b"),
                (app le, "b", "x"),
                (lam [("_": (app sum00, (app lt, "x", "b"), (app le, "b", "x")))] (app dm, "x", "b")),
                (lam [("h_lt": (app lt, "x", "b"))] (app mk_dm, "x", "b", zero, "x", (refl nat, "x"), "h_lt")),
                (lam [("h_le": (app le, "b", "x"))]
                    (app dm_rec0,
                        (app sub, "x", "b"), "b",
                        (lam [("_": (app dm, (app sub, "x", "b"), "b"))] (app dm, "x", "b")),
                        (lam [
                            ("q'": nat),
                            ("r'": nat),
                            ("eq'": (id nat, (app plus, (app mul, "q'", "b"), "r'"), (app sub, "x", "b"))),
                            ("r_lt": (app lt, "r'", "b"))
                        ] (app mk_dm, "x", "b", (app succ, "q'"), "r'",
                            (trans nat,
                                (app plus, (app plus, "b", (app mul, "q'", "b")), "r'"),
                                (app plus, "b", (app sub, "x", "b")),
                                "x",
                                (trans nat,
                                    (app plus, (app plus, "b", (app mul, "q'", "b")), "r'"),
                                    (app plus, "b", (app plus, (app mul, "q'", "b"), "r'")),
                                    (app plus, "b", (app sub, "x", "b")),
                                    (app plus_assoc, "b", (app mul, "q'", "b"), "r'"),
                                    (cong nat, nat, (lam [("k": nat)] (app plus, "b", "k")),
                                        (app plus, (app mul, "q'", "b"), "r'"),
                                        (app sub, "x", "b"),
                                        "eq'")),
                                (app add_sub_cancel, "b", "x", "h_le")),
                            "r_lt")),
                        (app "ih", (app sub, "x", "b"), (app sub_lt, "x", "b", "hb", "h_le")))),
                (app lt_dec, "x", "b"))),
            "a", (app nat_wf, "a"))
    );
    let spec = builder.constant_without_levels(div_mod_spec_decl);

    // 22. div : Π(a b : Nat). lt Zero b -> Nat
    let div_decl = push_wf_def!(
        builder, declarations,
        [("a": nat), ("b": nat), ("hb": (app lt, zero, "b"))] => nat :=
        (app dm_q, "a", "b", (app spec, "a", "b", "hb"))
    );
    let div = builder.constant_without_levels(div_decl);

    // 23. mod : Π(a b : Nat). lt Zero b -> Nat
    let mod_decl = push_wf_def!(
        builder, declarations,
        [("a": nat), ("b": nat), ("hb": (app lt, zero, "b"))] => nat :=
        (app dm_r, "a", "b", (app spec, "a", "b", "hb"))
    );
    let rem = builder.constant_without_levels(mod_decl);

    // 24. div_mod_identity : Π(a b : Nat) (hb : lt Zero b). Id Nat (plus (mul (div a b hb) b) (mod a b hb)) a
    let div_mod_id_decl = push_wf_def!(
        builder, declarations,
        [("a": nat), ("b": nat), ("hb": (app lt, zero, "b"))] =>
        (id nat, (app plus, (app mul, (app div, "a", "b", "hb"), "b"), (app rem, "a", "b", "hb")), "a") :=
        (app dm_eq, "a", "b", (app spec, "a", "b", "hb"))
    );

    // 25. mod_lt : Π(a b : Nat) (hb : lt Zero b). lt (mod a b hb) b
    let mod_lt_decl = push_wf_def!(
        builder, declarations,
        [("a": nat), ("b": nat), ("hb": (app lt, zero, "b"))] =>
        (app lt, (app rem, "a", "b", "hb"), "b") :=
        (app dm_lt, "a", "b", (app spec, "a", "b", "hb"))
    );

    DivModDeclarations {
        div: div_decl,
        rem: mod_decl,
        div_mod_id: div_mod_id_decl,
        mod_lt: mod_lt_decl,
    }
}

#[test]
fn test_2_3_4_nat_wf_div_mod_identity_and_soundness() {
    eprintln!("\n=== Tests 2-4: nat_wf, Well-Founded div/mod (No Fuel!), & Soundness ===");
    let mut arena = TermArena::new();

    // --- Step A: Core inductives (Acc, Nat, Le, Sum) ---
    let started_core = Instant::now();
    let (mut declarations, core) = declare_core_inductives(&mut arena);
    let mut core_budget = Budget::new(WF_BUDGET);
    let signature_core = check_signature(&mut arena, &declarations, &mut core_budget).unwrap();
    let core_ms = started_core.elapsed().as_secs_f64() * 1000.0;
    let core_steps = WF_BUDGET - core_budget.remaining();
    let core_roots = [
        arena.insert(Term::Constant {
            declaration: core.acc,
            levels: vec![Level::Constant(0), Level::Constant(0)],
        }),
        arena.insert(Term::Constant {
            declaration: core.nat,
            levels: Vec::new(),
        }),
        arena.insert(Term::Constant {
            declaration: core.le,
            levels: Vec::new(),
        }),
        arena.insert(Term::Constant {
            declaration: core.sum,
            levels: vec![Level::Constant(0), Level::Constant(0)],
        }),
    ];
    assert!(judgment_assumption_closure(&arena, &signature_core, &core_roots).is_empty());
    eprintln!(
        "  Void+Acc+Nat+Le+Sum decls: {:>7} steps | {:>5} terms | {:>7.2} ms | 0 assumptions",
        core_steps,
        arena.len(),
        core_ms
    );

    // --- Step B: `lt`, order lemmas, and `nat_wf` ---
    let order = build_order_and_wf_declarations(&mut arena, &mut declarations, core);
    let started_wf = Instant::now();
    let mut wf_budget = Budget::new(WF_BUDGET);
    let sig_wf =
        check_signature_with_attribution(&mut arena, &declarations, &mut wf_budget).unwrap();
    let wf_ms = started_wf.elapsed().as_secs_f64() * 1000.0;
    let wf_steps = WF_BUDGET - wf_budget.remaining();
    let nat_wf_const = arena.insert(Term::Constant {
        declaration: order.nat_wf,
        levels: Vec::new(),
    });
    assert!(judgment_assumption_closure(&arena, &sig_wf, &[nat_wf_const]).is_empty());
    eprintln!(
        "  nat_wf proof (0 assumpt) : {:>7} steps | {:>5} terms | {:>7.2} ms | fits 65,536: {}",
        wf_steps,
        arena.len(),
        wf_ms,
        wf_steps <= DEFAULT_CONVERSION_STEPS
    );

    // --- Step C & D: Arithmetic and well-founded `div`/`mod` ---
    let arith = build_arithmetic_declarations(&mut arena, &mut declarations, core, order);
    let div_mod = build_div_mod_declarations(&mut arena, &mut declarations, core, order, arith);

    let started_full = Instant::now();
    let mut full_budget = Budget::new(WF_BUDGET);
    let signature = check_signature_with_attribution(&mut arena, &declarations, &mut full_budget)
        .unwrap_or_else(|error| {
            panic!(
                "check_signature failed at decl {}: {:?}\n  arena dump: {:?}",
                error.declaration,
                error.error,
                if let mathematical_kernel::CoreError::ArgumentTypeMismatch {
                    expected,
                    actual,
                    ..
                } = error.error
                {
                    (arena.get(expected), arena.get(actual))
                } else {
                    (Term::Dummy, Term::Dummy)
                }
            );
        });
    let full_ms = started_full.elapsed().as_secs_f64() * 1000.0;
    let full_steps = WF_BUDGET - full_budget.remaining();

    let div_const = arena.insert(Term::Constant {
        declaration: div_mod.div,
        levels: Vec::new(),
    });
    let mod_const = arena.insert(Term::Constant {
        declaration: div_mod.rem,
        levels: Vec::new(),
    });
    let id_const = arena.insert(Term::Constant {
        declaration: div_mod.div_mod_id,
        levels: Vec::new(),
    });
    let mod_lt_const = arena.insert(Term::Constant {
        declaration: div_mod.mod_lt,
        levels: Vec::new(),
    });
    assert!(
        judgment_assumption_closure(
            &arena,
            &signature,
            &[div_const, mod_const, id_const, mod_lt_const]
        )
        .is_empty(),
        "div, mod, div_mod_identity, and mod_lt must have 0 assumptions!"
    );
    eprintln!(
        "  Full div/mod + identity  : {:>7} steps | {:>5} terms | {:>7.2} ms | 0 assumptions | fits 65,536: {}",
        full_steps,
        arena.len(),
        full_ms,
        full_steps <= DEFAULT_CONVERSION_STEPS
    );

    // Check `div_mod_identity` standalone via `check_type`:
    let context = Context::empty().with_signature(signature);
    {
        let identity_decl = &declarations[div_mod.div_mod_id as usize];
        let mut isolated_arena = arena.clone();
        let started = Instant::now();
        let mut type_check_budget = Budget::new(WF_BUDGET);
        check_type(
            &mut isolated_arena,
            &context,
            identity_decl.body.unwrap(),
            identity_decl.ty,
            &mut type_check_budget,
        )
        .unwrap();
        let steps = WF_BUDGET - type_check_budget.remaining();
        eprintln!(
            "  div_mod_identity check   : {:>7} steps | {:>5} terms | {:>7.2} ms | fits 65,536: {}",
            steps,
            isolated_arena.len(),
            started.elapsed().as_secs_f64() * 1000.0,
            steps <= DEFAULT_CONVERSION_STEPS
        );
    }

    // --- Step E: Closed computation: div(17, 5) == 3, mod(17, 5) == 2, div(29, 7) == 4, mod(29, 7) == 1 ---
    let nat = arena.insert(Term::Constant {
        declaration: core.nat,
        levels: Vec::new(),
    });
    for (dividend, divisor, expected_quotient, expected_remainder, label) in [
        (17, 5, 3, 2, "div/mod(17, 5)"),
        (29, 7, 4, 1, "div/mod(29, 7)"),
    ] {
        let mut isolated_arena = arena.clone();
        let dividend_term = nat_lit(&mut isolated_arena, core, dividend);
        let divisor_term = nat_lit(&mut isolated_arena, core, divisor);
        let quotient_term = nat_lit(&mut isolated_arena, core, expected_quotient);
        let remainder_term = nat_lit(&mut isolated_arena, core, expected_remainder);
        let positive_divisor = proof_lt_zero(&mut isolated_arena, core, divisor);
        let div_call = isolated_arena
            .apply_arguments(div_const, &[dividend_term, divisor_term, positive_divisor]);
        let mod_call = isolated_arena
            .apply_arguments(mod_const, &[dividend_term, divisor_term, positive_divisor]);
        let started = Instant::now();
        let mut comparison_budget = Budget::new(WF_BUDGET);
        assert!(
            convertible(
                &mut isolated_arena,
                &context,
                div_call,
                quotient_term,
                nat,
                &mut comparison_budget
            )
            .unwrap()
        );
        assert!(
            convertible(
                &mut isolated_arena,
                &context,
                mod_call,
                remainder_term,
                nat,
                &mut comparison_budget
            )
            .unwrap()
        );
        let steps = WF_BUDGET - comparison_budget.remaining();
        eprintln!(
            "  {label:<24} : {:>7} steps | {:>5} terms | {:>7.2} ms | fits 65,536: {}",
            steps,
            isolated_arena.len(),
            started.elapsed().as_secs_f64() * 1000.0,
            steps <= DEFAULT_CONVERSION_STEPS
        );
    }

    // --- Step F: Negative soundness tests ---
    // (1) Prove `Acc Nat (λ x y. Id Nat x y) Zero -> Empty` via `no_acc_refl`.
    {
        let mut isolated_arena = arena.clone();
        let (no_acc_eq_zero_type, no_acc_eq_zero_proof) = {
            let mut builder = NamedTermBuilder::new(&mut isolated_arena);
            let type_zero = builder.type_at_level(0);
            let nat = builder.constant_without_levels(core.nat);
            let zero = builder.constant_without_levels(core.zero);
            let empty = builder.constant_without_levels(core.void);
            let acc00 = builder
                .constant_with_levels(core.acc, vec![Level::Constant(0), Level::Constant(0)]);
            let acc_rec000 = builder.constant_with_levels(
                core.acc_rec,
                vec![Level::Constant(0), Level::Constant(0), Level::Constant(0)],
            );

            let no_acc_refl = wf_term!(
                builder,
                (lam [
                    ("A": type_zero),
                    ("R": (pi [("_": "A")] (arrow "A", type_zero))),
                    ("x": "A"),
                    ("hxx": (app "R", "x", "x")),
                    ("acc": (app acc00, "A", "R", "x"))
                ] (app (app acc_rec000, "A", "R",
                    (lam [("y": "A"), ("_ay": (app acc00, "A", "R", "y"))] (arrow (app "R", "y", "y"), empty)),
                    (lam [
                        ("y": "A"),
                        ("_f": (pi [("z": "A"), ("_h": (app "R", "z", "y"))] (app acc00, "A", "R", "z"))),
                        ("ih": (pi [("z": "A"), ("_h": (app "R", "z", "y"))] (arrow (app "R", "z", "z"), empty))),
                        ("hyy": (app "R", "y", "y"))
                    ] (app "ih", "y", "hyy", "hyy")),
                    "x", "acc"), "hxx"))
            );
            let eq_nat = wf_term!(builder, (lam [("x": nat), ("y": nat)] (id nat, "x", "y")));
            let ty = wf_term!(builder, (arrow (app acc00, nat, eq_nat, zero), empty));
            let proof = wf_term!(
                builder,
                (app no_acc_refl, nat, eq_nat, zero, (refl nat, zero))
            );
            (ty, proof)
        };
        let mut type_check_budget = Budget::new(WF_BUDGET);
        check_type(
            &mut isolated_arena,
            &context,
            no_acc_eq_zero_proof,
            no_acc_eq_zero_type,
            &mut type_check_budget,
        )
        .unwrap();
        eprintln!(
            "  [PASS] Proved Acc Nat (λ x y. Id Nat x y) Zero -> Empty ({} steps)",
            WF_BUDGET - type_check_budget.remaining()
        );
    }

    // (2) Trying to build `Acc Nat (λ x y. Id Nat x y) Zero` directly without a decrease is refused.
    {
        let mut isolated_arena = arena.clone();
        let (bad_type, bad_term) = {
            let mut builder = NamedTermBuilder::new(&mut isolated_arena);
            let nat = builder.constant_without_levels(core.nat);
            let zero = builder.constant_without_levels(core.zero);
            let acc00 = builder
                .constant_with_levels(core.acc, vec![Level::Constant(0), Level::Constant(0)]);
            let intro00 = builder
                .constant_with_levels(core.acc_intro, vec![Level::Constant(0), Level::Constant(0)]);
            let nat_wf = builder.constant_without_levels(order.nat_wf);
            let eq_nat = wf_term!(builder, (lam [("x": nat), ("y": nat)] (id nat, "x", "y")));
            let ty = wf_term!(builder, (app acc00, nat, eq_nat, zero));
            let bogus_fiber = wf_term!(
                builder,
                (lam [("y": nat), ("_h": (id nat, "y", zero))] (app nat_wf, "y"))
            );
            let term = wf_term!(builder, (app intro00, nat, eq_nat, zero, bogus_fiber));
            (ty, term)
        };
        let error = check_type(
            &mut isolated_arena,
            &context,
            bad_term,
            bad_type,
            &mut Budget::new(WF_BUDGET),
        )
        .unwrap_err();
        eprintln!("  [PASS] Bogus Acc Nat eq Zero refused: {error:?}");
    }

    // (3) Bogus non-decreasing recursive call in `Acc.rec` is refused by typing.
    {
        let mut isolated_arena = arena.clone();
        let (function_type, bad_rec) = {
            let mut builder = NamedTermBuilder::new(&mut isolated_arena);
            let nat = builder.constant_without_levels(core.nat);
            let le_refl = builder.constant_without_levels(core.le_refl);
            let lt = builder.constant_without_levels(order.lt);
            let nat_wf = builder.constant_without_levels(order.nat_wf);
            let acc00 = builder
                .constant_with_levels(core.acc, vec![Level::Constant(0), Level::Constant(0)]);
            let acc_rec000 = builder.constant_with_levels(
                core.acc_rec,
                vec![Level::Constant(0), Level::Constant(0), Level::Constant(0)],
            );
            let ty = builder.arrow(nat, nat);
            let body = wf_term!(
                builder,
                (lam [("a": nat)]
                    (app acc_rec000, nat, lt,
                        (lam [("x": nat), ("_": (app acc00, nat, lt, "x"))] nat),
                        (lam [
                            ("x": nat),
                            ("_f": (pi [("y": nat), ("_h": (app lt, "y", "x"))] (app acc00, nat, lt, "y"))),
                            ("ih": (pi [("y": nat)] (arrow (app lt, "y", "x"), nat)))
                        ] (app "ih", "x", (app le_refl, "x"))),
                        "a", (app nat_wf, "a")))
            );
            (ty, body)
        };
        let error = check_type(
            &mut isolated_arena,
            &context,
            bad_rec,
            function_type,
            &mut Budget::new(WF_BUDGET),
        )
        .unwrap_err();
        eprintln!("  [PASS] Bogus non-decreasing recursive call in Acc.rec refused: {error:?}");
    }
}
