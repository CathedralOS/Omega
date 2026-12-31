// Constructs the 20 declarations of the set-quotient scheme (7 primitive assumptions and 13 derived kernel theorems).

use super::*;

macro_rules! scheme_term {
    ($syntax:expr, $name:literal) => {
        $syntax.v($name)
    };
    ($syntax:expr, (ty $param:expr)) => {
        $syntax.ty($param)
    };
    ($syntax:expr, (strict $param:expr)) => {
        $syntax.strict($param)
    };
    ($syntax:expr, (sort $level:expr)) => {
        $syntax.sort($level)
    };
    ($syntax:expr, (quotient)) => {
        quotient_of($syntax)
    };
    ($syntax:expr, (project $representative:tt)) => {{
        let representative = scheme_term!($syntax, $representative);
        project_of($syntax, representative)
    }};
    ($syntax:expr, (related $left:tt, $right:tt)) => {{
        let left_operand = scheme_term!($syntax, $left);
        let right_operand = scheme_term!($syntax, $right);
        related($syntax, left_operand, right_operand)
    }};
    ($syntax:expr, (sound $left:tt, $right:tt, $evidence:tt)) => {{
        let left_operand = scheme_term!($syntax, $left);
        let right_operand = scheme_term!($syntax, $right);
        let proof_term = scheme_term!($syntax, $evidence);
        sound_of($syntax, left_operand, right_operand, proof_term)
    }};
    ($syntax:expr, (is_set $level:expr, $carrier:tt)) => {{
        let carrier = scheme_term!($syntax, $carrier);
        is_set($syntax, $level, carrier)
    }};
    ($syntax:expr, (motive_scheme $declaration:expr $(, $arg:tt)*)) => {{
        let head = motive_scheme($syntax, $declaration);
        let arguments = [$(scheme_term!($syntax, $arg)),*];
        $syntax.apps(head, arguments)
    }};
    ($syntax:expr, (scheme $declaration:expr, [$($level:expr),* $(,)?] $(, $arg:tt)*)) => {{
        let head = $syntax.scheme_at($declaration, [$($level),*]);
        let arguments = [$(scheme_term!($syntax, $arg)),*];
        $syntax.apps(head, arguments)
    }};
    ($syntax:expr, (apps $head:tt, $($arg:tt),+ $(,)?)) => {{
        let function = scheme_term!($syntax, $head);
        let arguments = [$(scheme_term!($syntax, $arg)),+];
        $syntax.apps(function, arguments)
    }};
    ($syntax:expr, (pis [$(($name:literal : $domain:tt)),+ $(,)?] $body:tt)) => {{
        let binders = [$(($name, scheme_term!($syntax, $domain))),+];
        let body = scheme_term!($syntax, $body);
        $syntax.pis(binders, body)
    }};
    ($syntax:expr, (lams [$(($name:literal : $domain:tt)),+ $(,)?] $body:tt)) => {{
        let binders = [$(($name, scheme_term!($syntax, $domain))),+];
        let body = scheme_term!($syntax, $body);
        $syntax.lams(binders, body)
    }};
    ($syntax:expr, (related_pis $evidence:literal, $rest:tt)) => {{
        let rest = scheme_term!($syntax, $rest);
        related_pis($syntax, $evidence, rest)
    }};
    ($syntax:expr, (related_lams $rest:tt)) => {{
        let rest = scheme_term!($syntax, $rest);
        related_lams($syntax, rest)
    }};
    ($syntax:expr, (pi ($name:literal : $domain:tt) $body:tt)) => {{
        let domain = scheme_term!($syntax, $domain);
        let body = scheme_term!($syntax, $body);
        $syntax.pi($name, domain, body)
    }};
    ($syntax:expr, (lam ($name:literal : $domain:tt) $body:tt)) => {{
        let domain = scheme_term!($syntax, $domain);
        let body = scheme_term!($syntax, $body);
        $syntax.lam($name, domain, body)
    }};
    ($syntax:expr, (sigma ($name:literal : $domain:tt) $body:tt)) => {{
        let domain = scheme_term!($syntax, $domain);
        let body = scheme_term!($syntax, $body);
        $syntax.sigma($name, domain, body)
    }};
    ($syntax:expr, ($method:ident $arg0:tt)) => {{
        let arg0 = scheme_term!($syntax, $arg0);
        $syntax.$method(arg0)
    }};
    ($syntax:expr, ($method:ident $arg0:tt, $arg1:tt)) => {{
        let arg0 = scheme_term!($syntax, $arg0);
        let arg1 = scheme_term!($syntax, $arg1);
        $syntax.$method(arg0, arg1)
    }};
    ($syntax:expr, ($method:ident $arg0:tt, $arg1:tt, $arg2:tt)) => {{
        let arg0 = scheme_term!($syntax, $arg0);
        let arg1 = scheme_term!($syntax, $arg1);
        let arg2 = scheme_term!($syntax, $arg2);
        $syntax.$method(arg0, arg1, arg2)
    }};
    ($syntax:expr, ($method:ident $arg0:tt, $arg1:tt, $arg2:tt, $arg3:tt)) => {{
        let arg0 = scheme_term!($syntax, $arg0);
        let arg1 = scheme_term!($syntax, $arg1);
        let arg2 = scheme_term!($syntax, $arg2);
        let arg3 = scheme_term!($syntax, $arg3);
        $syntax.$method(arg0, arg1, arg2, arg3)
    }};
    ($syntax:expr, $value:ident) => {
        $value
    };
}

fn related_binders(
    syntax: &mut SyntaxArena,
    evidence: &'static str,
) -> [(&'static str, Syntax); 3] {
    let carrier = syntax.v("A");
    let relation = scheme_term!(syntax, (related "a", "b"));
    [("a", carrier), ("b", carrier), (evidence, relation)]
}

fn related_pis(syntax: &mut SyntaxArena, evidence: &'static str, rest: Syntax) -> Syntax {
    let binders = related_binders(syntax, evidence);
    syntax.pis(binders, rest)
}

fn related_lams(syntax: &mut SyntaxArena, rest: Syntax) -> Syntax {
    let binders = related_binders(syntax, "r");
    syntax.lams(binders, rest)
}

fn identity_binders(syntax: &mut SyntaxArena) -> [(&'static str, Syntax); 4] {
    let level_zero = syntax.ty(0);
    let carrier = syntax.v("X");
    let equality = scheme_term!(syntax, (id carrier, "x", "y"));
    [
        ("X", level_zero),
        ("x", carrier),
        ("y", carrier),
        ("p", equality),
    ]
}

fn is_set_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let identity = scheme_term!(syntax, (id "X", "x", "y"));
    let body = scheme_term!(
        syntax,
        (pis [("x": "X"), ("y": "X"), ("p": identity), ("q": identity)] (id identity, "p", "q"))
    );
    let level_zero = syntax.ty(0);
    syntax.theorem(arena, 1, &[("X", level_zero)], level_zero, body)
}

fn quotient_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let sort = syntax.sort(carrier_level());
    let statement = pi_description(syntax, sort);
    syntax.assume(arena, 2, statement)
}

fn project_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let arrow = scheme_term!(syntax, (pi ("_": "A") (quotient)));
    let statement = pi_description(syntax, arrow);
    syntax.assume(arena, 2, statement)
}

fn set_quotient_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let set_quotient = scheme_term!(syntax, (is_set carrier_level(), (quotient)));
    let statement = pi_description(syntax, set_quotient);
    syntax.assume(arena, 2, statement)
}

fn sound_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let body = scheme_term!(
        syntax,
        (related_pis "_", (id (quotient), (project "a"), (project "b")))
    );
    let statement = pi_description(syntax, body);
    syntax.assume(arena, 2, statement)
}

/// Effectivity is consistent only for a propositional equivalence
/// relation (wiki/spec/proofs/quotients.md#set-quotient-foundation), so
/// the law takes those proofs as explicit hypotheses. Without them, the
/// constant relation `λ_ _. Id Two zero one` would let
/// `effective(x, x, refl)` prove `Id Two zero one`. The quotient type
/// itself stays indexed only by `A` and `R`, as the spec requires.
fn effective_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let rel_ab = scheme_term!(syntax, (related "a", "b"));
    let propositional = scheme_term!(
        syntax,
        (pis [("a": "A"), ("b": "A"), ("r": rel_ab), ("s": rel_ab)] (id rel_ab, "r", "s"))
    );
    let reflexive = scheme_term!(syntax, (pi ("a": "A") (related "a", "a")));
    let symmetric = scheme_term!(syntax, (related_pis "_", (related "b", "a")));
    let transitive = scheme_term!(
        syntax,
        (pis [("a": "A"), ("b": "A"), ("c": "A"), ("_": rel_ab), ("_": (related "b", "c"))] (related "a", "c"))
    );
    let projection_eq = scheme_term!(syntax, (id (quotient), (project "a"), (project "b")));
    let rest = scheme_term!(
        syntax,
        (pis [
            ("propositional": propositional),
            ("reflexive": reflexive),
            ("symmetric": symmetric),
            ("transitive": transitive),
            ("a": "A"),
            ("b": "A"),
            ("_": projection_eq),
        ] rel_ab)
    );
    let statement = pi_description(syntax, rest);
    syntax.assume(arena, 2, statement)
}

fn transport_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let quotient = quotient_of(syntax);
    let motive = scheme_term!(
        syntax,
        (lam ("y": quotient) (lam ("_": (id quotient, (project "a"), "y")) (app "P", "y")))
    );
    let motive_ty = motive_type(syntax);
    let mut binders = described(syntax, &[("P", motive_ty)]);
    binders.extend(related_binders(syntax, "r"));
    let premise = scheme_term!(syntax, (app "P", (project "a")));
    let statement = scheme_term!(syntax, (pi ("_": premise) (app "P", (project "b"))));
    let body = scheme_term!(
        syntax,
        (lam ("h": premise) (jelim motive, "h", (project "b"), (sound "a", "b", "r")))
    );
    syntax.theorem(arena, 3, &binders, statement, body)
}

fn pi_cases(syntax: &mut SyntaxArena, rest: Syntax) -> Syntax {
    let quotient = quotient_of(syntax);
    let transported = scheme_term!(
        syntax,
        (motive_scheme QUOTIENT_TRANSPORT, "A", "R", "P", "a", "b", "r", (app "d", "a"))
    );
    let sets = scheme_term!(
        syntax,
        (pi ("z": quotient) (is_set Level::Parameter(2), (app "P", "z")))
    );
    let coherence_type = scheme_term!(
        syntax,
        (related_pis "r", (id (app "P", (project "b")), transported, (app "d", "b")))
    );
    let family_motive = motive_type(syntax);
    let section_on_reps = scheme_term!(syntax, (pi ("a": "A") (app "P", (project "a"))));
    syntax.pis(
        [
            ("P", family_motive),
            ("sets", sets),
            ("d", section_on_reps),
            ("c", coherence_type),
        ],
        rest,
    )
}

fn elim_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let target = scheme_term!(syntax, (pi ("z": (quotient)) (app "P", "z")));
    let cases = pi_cases(syntax, target);
    let statement = pi_description(syntax, cases);
    syntax.assume(arena, 3, statement)
}

fn beta_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let section = scheme_term!(
        syntax,
        (motive_scheme QUOTIENT_ELIM, "A", "R", "P", "sets", "d", "c", (project "a"))
    );
    let target = scheme_term!(
        syntax,
        (pi ("a": "A") (id (app "P", (project "a")), section, (app "d", "a")))
    );
    let cases = pi_cases(syntax, target);
    let statement = pi_description(syntax, cases);
    syntax.assume(arena, 3, statement)
}

fn id_trans_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let motive = scheme_term!(
        syntax,
        (lam ("z2": "B") (lam ("_": (id "B", "y", "z2")) (id "B", "x", "z2")))
    );
    let level_zero = syntax.ty(0);
    let carrier = syntax.v("B");
    let path_xy = scheme_term!(syntax, (id "B", "x", "y"));
    let path_yz = scheme_term!(syntax, (id "B", "y", "z"));
    let binders = [
        ("B", level_zero),
        ("x", carrier),
        ("y", carrier),
        ("z", carrier),
        ("p", path_xy),
        ("q", path_yz),
    ];
    let statement = scheme_term!(syntax, (id "B", "x", "z"));
    let body = scheme_term!(syntax, (jelim motive, "p", "z", "q"));
    syntax.theorem(arena, 1, &binders, statement, body)
}

fn transport_const_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let constant_motive = scheme_term!(
        syntax,
        (lam ("y2": "A") (lam ("_": (id "A", "x", "y2")) "B"))
    );
    let inner = scheme_term!(syntax, (jelim constant_motive, "b", "y", "p"));
    let outer_motive = scheme_term!(
        syntax,
        (lam ("y2": "A") (lam ("p2": (id "A", "x", "y2")) (id "B", (jelim constant_motive, "b", "y2", "p2"), "b")))
    );
    let level_zero = syntax.ty(0);
    let level_one = syntax.ty(1);
    let domain_a = syntax.v("A");
    let domain_b = syntax.v("B");
    let path_xy = scheme_term!(syntax, (id "A", "x", "y"));
    let binders = [
        ("A", level_zero),
        ("B", level_one),
        ("x", domain_a),
        ("y", domain_a),
        ("p", path_xy),
        ("b", domain_b),
    ];
    let body = scheme_term!(syntax, (jelim outer_motive, (refl "B", "b"), "y", "p"));
    let statement = scheme_term!(syntax, (id "B", inner, "b"));
    syntax.theorem(arena, 2, &binders, statement, body)
}

/// The section `lift` takes to `elim` at the constant family `λ_. B`:
/// its case `f`, its fibers' setness `setB`, and the coherence the
/// congruence `respect` gives once transport along a constant family is
/// cancelled. [`lift_beta_declaration`] cites the same three, so its
/// point computation is about exactly the section `lift` defines.
fn lift_section(syntax: &mut SyntaxArena) -> [Syntax; 3] {
    let quotient = quotient_of(syntax);
    let constant_family = scheme_term!(syntax, (lam ("_": quotient) "B"));
    let transported_case = scheme_term!(
        syntax,
        (scheme QUOTIENT_TRANSPORT_CONST, [carrier_level(), Level::Parameter(2)],
            quotient, "B", (project "a"), (project "b"), (sound "a", "b", "r"), (app "f", "a"))
    );
    let transported = scheme_term!(
        syntax,
        (motive_scheme QUOTIENT_TRANSPORT, "A", "R", constant_family, "a", "b", "r", (app "f", "a"))
    );
    let coherence = scheme_term!(
        syntax,
        (related_lams
            (scheme QUOTIENT_ID_TRANS, [Level::Parameter(2)],
                "B", transported, (app "f", "a"), (app "f", "b"), transported_case, (apps "respect", "a", "b", "r")))
    );
    let sets = scheme_term!(syntax, (lam ("_": quotient) "setB"));
    [constant_family, sets, coherence]
}

/// What `lift` and its point computation bind after `A` and `R`: the
/// result set `B`, the operation on representatives and its congruence.
fn lift_binders(syntax: &mut SyntaxArena) -> Vec<(&'static str, Syntax)> {
    let level_two = syntax.ty(2);
    let result_set = scheme_term!(syntax, (is_set Level::Parameter(2), "B"));
    let function_type = scheme_term!(syntax, (pi ("_": "A") "B"));
    let respect_type = scheme_term!(
        syntax,
        (related_pis "_", (id "B", (app "f", "a"), (app "f", "b")))
    );
    described(
        syntax,
        &[
            ("B", level_two),
            ("setB", result_set),
            ("f", function_type),
            ("respect", respect_type),
        ],
    )
}

fn lift_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let [family, sets, coherence] = lift_section(syntax);
    let quotient = quotient_of(syntax);
    let section = scheme_term!(
        syntax,
        (motive_scheme QUOTIENT_ELIM, "A", "R", family, sets, "f", coherence, "z")
    );
    let statement = scheme_term!(syntax, (pi ("_": quotient) "B"));
    let binders = lift_binders(syntax);
    let body = scheme_term!(syntax, (lam ("z": quotient) section));
    syntax.theorem(arena, 3, &binders, statement, body)
}

/// The point computation of `lift`: at the class of `a` it is `f a`.
/// Derived from `beta` at the section `lift` defines, so it adds no
/// assumption and no conversion rule; only the kernel's unfolding of the
/// derived `lift` relates the two.
fn lift_beta_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let [family, sets, coherence] = lift_section(syntax);
    let lifted = scheme_term!(
        syntax,
        (motive_scheme QUOTIENT_LIFT, "A", "R", "B", "setB", "f", "respect", (project "a"))
    );
    let statement = scheme_term!(syntax, (id "B", lifted, (app "f", "a")));
    let body = scheme_term!(
        syntax,
        (motive_scheme QUOTIENT_BETA, "A", "R", family, sets, "f", coherence, "a")
    );
    let mut binders = lift_binders(syntax);
    let carrier_a = syntax.v("A");
    binders.push(("a", carrier_a));
    syntax.theorem(arena, 3, &binders, statement, body)
}

fn id_sym_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let motive = scheme_term!(
        syntax,
        (lam ("y2": "X") (lam ("_": (id "X", "x", "y2")) (id "X", "y2", "x")))
    );
    let body = scheme_term!(syntax, (jelim motive, (refl "X", "x"), "y", "p"));
    let binders = identity_binders(syntax);
    let statement = scheme_term!(syntax, (id "X", "y", "x"));
    syntax.theorem(arena, 1, &binders, statement, body)
}

fn cancelled(syntax: &mut SyntaxArena, endpoint: &'static str, proof: &'static str) -> Syntax {
    let endpoint_var = syntax.v(endpoint);
    let proof_var = syntax.v(proof);
    let sym = scheme_term!(
        syntax,
        (scheme QUOTIENT_ID_SYM, [Level::Parameter(0)], "X", "x", endpoint_var, proof_var)
    );
    scheme_term!(
        syntax,
        (scheme QUOTIENT_ID_TRANS, [Level::Parameter(0)], "X", endpoint_var, "x", endpoint_var, sym, proof_var)
    )
}

fn id_cancel_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let cancels = |syntax: &mut SyntaxArena, endpoint: &'static str, proof: &'static str| {
        let endpoint_var = syntax.v(endpoint);
        let lhs = cancelled(syntax, endpoint, proof);
        scheme_term!(
            syntax,
            (id (id "X", endpoint_var, endpoint_var), lhs, (refl "X", endpoint_var))
        )
    };
    let cancels_y2 = cancels(syntax, "y2", "p2");
    let motive = scheme_term!(
        syntax,
        (lam ("y2": "X") (lam ("p2": (id "X", "x", "y2")) cancels_y2))
    );
    let base = scheme_term!(syntax, (refl (id "X", "x", "x"), (refl "X", "x")));
    let body = scheme_term!(syntax, (jelim motive, base, "y", "p"));
    let binders = identity_binders(syntax);
    let statement = cancels(syntax, "y", "p");
    syntax.theorem(arena, 1, &binders, statement, body)
}

fn prop_is_set_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let normal = |syntax: &mut SyntaxArena, endpoint_name: &'static str| {
        let endpoint = syntax.v(endpoint_name);
        let sym = scheme_term!(
            syntax,
            (scheme QUOTIENT_ID_SYM, [Level::Parameter(0)], "X", "x", "x", (apps "f", "x", "x"))
        );
        scheme_term!(
            syntax,
            (scheme QUOTIENT_ID_TRANS, [Level::Parameter(0)], "X", "x", "x", endpoint, sym, (apps "f", "x", endpoint))
        )
    };
    let norm_y2 = normal(syntax, "y2");
    let path_motive = scheme_term!(
        syntax,
        (lam ("y2": "X") (lam ("p2": (id "X", "x", "y2")) (id (id "X", "x", "y2"), "p2", norm_y2)))
    );
    let norm_x = normal(syntax, "x");
    let cancel_x = scheme_term!(
        syntax,
        (scheme QUOTIENT_ID_CANCEL, [Level::Parameter(0)], "X", "x", "x", (apps "f", "x", "x"))
    );
    let path_base = scheme_term!(
        syntax,
        (scheme QUOTIENT_ID_SYM, [Level::Parameter(0)], (id "X", "x", "x"), norm_x, (refl "X", "x"), cancel_x)
    );
    let path_p = scheme_term!(syntax, (jelim path_motive, path_base, "y", "p"));
    let path_q = scheme_term!(syntax, (jelim path_motive, path_base, "y", "q"));
    let is_prop = scheme_term!(syntax, (pis [("x2": "X"), ("y2": "X")] (id "X", "x2", "y2")));
    let identity_xy = scheme_term!(syntax, (id "X", "x", "y"));
    let norm_y = normal(syntax, "y");
    let sym_q = scheme_term!(
        syntax,
        (scheme QUOTIENT_ID_SYM, [Level::Parameter(0)], identity_xy, "q", norm_y, path_q)
    );
    let body = scheme_term!(
        syntax,
        (lams [("x": "X"), ("y": "X"), ("p": identity_xy), ("q": identity_xy)]
            (scheme QUOTIENT_ID_TRANS, [Level::Parameter(0)], identity_xy, "p", norm_y, "q", path_p, sym_q))
    );
    let level_zero = syntax.ty(0);
    let binders = [("X", level_zero), ("f", is_prop)];
    let statement = scheme_term!(syntax, (is_set Level::Parameter(0), "X"));
    syntax.theorem(arena, 1, &binders, statement, body)
}

fn box_prop_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let boxed_sort = scheme_term!(syntax, (boxed "S"));
    let intro_a = scheme_term!(syntax, (box_intro "S", "a"));
    let inner_motive =
        scheme_term!(syntax, (lam ("y3": boxed_sort) (id boxed_sort, intro_a, "y3")));
    let outer_motive = scheme_term!(
        syntax,
        (lam ("x2": boxed_sort) (pi ("y2": boxed_sort) (id boxed_sort, "x2", "y2")))
    );
    let case = scheme_term!(
        syntax,
        (lam ("a": "S") (lam ("y2": boxed_sort) (box_eliminate inner_motive, (lam ("b": "S") (refl boxed_sort, intro_a)), "y2")))
    );
    let strict_zero = syntax.strict(0);
    let binders = [("S", strict_zero), ("x", boxed_sort), ("y", boxed_sort)];
    let body = scheme_term!(syntax, (app (box_eliminate outer_motive, case, "x"), "y"));
    let statement = scheme_term!(syntax, (id boxed_sort, "x", "y"));
    syntax.theorem(arena, 1, &binders, statement, body)
}

fn ind_prop_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let quotient = quotient_of(syntax);
    let boxed_family = scheme_term!(syntax, (lam ("z2": quotient) (boxed (app "P", "z2"))));
    let sets = scheme_term!(
        syntax,
        (lam ("z3": quotient)
            (scheme QUOTIENT_PROP_IS_SET, [Level::Parameter(2)],
                (boxed (app "P", "z3")),
                (scheme QUOTIENT_BOX_PROP, [Level::Parameter(2)], (app "P", "z3"))))
    );
    let case = scheme_term!(
        syntax,
        (lam ("a": "A") (box_intro (app "P", (project "a")), (app "d", "a")))
    );
    let transported = scheme_term!(
        syntax,
        (motive_scheme QUOTIENT_TRANSPORT, "A", "R", boxed_family, "a", "b", "r", (app case, "a"))
    );
    let coherence = scheme_term!(
        syntax,
        (related_lams
            (scheme QUOTIENT_BOX_PROP, [Level::Parameter(2)],
                (app "P", (project "b")), transported, (app case, "b")))
    );
    let section = scheme_term!(
        syntax,
        (motive_scheme QUOTIENT_ELIM, "A", "R", boxed_family, sets, case, coherence, "z")
    );
    let pz = scheme_term!(syntax, (app "P", "z"));
    let unboxed = scheme_term!(
        syntax,
        (box_eliminate (lam ("_": (boxed pz)) pz), (lam ("t": pz) "t"), section)
    );
    let predicate_type = scheme_term!(syntax, (pi ("_": quotient) (strict 2)));
    let case_type = scheme_term!(syntax, (pi ("a": "A") (app "P", (project "a"))));
    let binders = described(
        syntax,
        &[("P", predicate_type), ("d", case_type), ("z", quotient)],
    );
    syntax.theorem(arena, 3, &binders, pz, unboxed)
}

fn coverage_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let quotient = quotient_of(syntax);
    let covered = |syntax: &mut SyntaxArena, anchor_name: &'static str| {
        let anchor = syntax.v(anchor_name);
        scheme_term!(syntax, (squash (sigma ("a2": "A") (id quotient, (project "a2"), anchor))))
    };
    let witness_a = scheme_term!(
        syntax,
        (sigma ("a2": "A") (id quotient, (project "a2"), (project "a")))
    );
    let case = scheme_term!(
        syntax,
        (lam ("a": "A") (squash_intro witness_a, (pair "a", (refl quotient, (project "a")))))
    );
    let covered_z2 = covered(syntax, "z2");
    let motive = scheme_term!(syntax, (lam ("z2": quotient) covered_z2));
    let body = scheme_term!(
        syntax,
        (scheme QUOTIENT_IND_PROP, [Level::Parameter(0), Level::Parameter(1), carrier_level()],
            "A", "R", motive, case, "z")
    );
    let binders = described(syntax, &[("z", quotient)]);
    let statement = covered(syntax, "z");
    syntax.theorem(arena, 2, &binders, statement, body)
}

fn unique_declaration(arena: &mut TermArena, syntax: &mut SyntaxArena) -> Declaration {
    syntax.clear();
    let quotient = quotient_of(syntax);
    let agree = |syntax: &mut SyntaxArena, at: Syntax| scheme_term!(syntax, (id (app "P", at), (app "s1", at), (app "s2", at)));
    let var_z2 = syntax.v("z2");
    let agree_z2 = agree(syntax, var_z2);
    let identity_family = scheme_term!(syntax, (lam ("z2": quotient) agree_z2));
    let var_z3 = syntax.v("z3");
    let agree_z3 = agree(syntax, var_z3);
    let sets = scheme_term!(
        syntax,
        (lam ("z3": quotient)
            (scheme QUOTIENT_PROP_IS_SET, [Level::Parameter(2)],
                agree_z3,
                (apps "sets", "z3", (app "s1", "z3"), (app "s2", "z3"))))
    );
    let transported = scheme_term!(
        syntax,
        (motive_scheme QUOTIENT_TRANSPORT, "A", "R", identity_family, "a", "b", "r", (app "h", "a"))
    );
    let coherence = scheme_term!(
        syntax,
        (related_lams
            (apps "sets", (project "b"), (app "s1", (project "b")), (app "s2", (project "b")), transported, (app "h", "b")))
    );
    let section_type = scheme_term!(syntax, (pi ("z": quotient) (app "P", "z")));
    let sets_type = scheme_term!(
        syntax,
        (pi ("z": quotient) (is_set Level::Parameter(2), (app "P", "z")))
    );
    let proj_a = scheme_term!(syntax, (project "a"));
    let agree_proj_a = agree(syntax, proj_a);
    let agreement_type = scheme_term!(syntax, (pi ("a": "A") agree_proj_a));
    let motive_ty = motive_type(syntax);
    let binders = described(
        syntax,
        &[
            ("P", motive_ty),
            ("sets", sets_type),
            ("s1", section_type),
            ("s2", section_type),
            ("h", agreement_type),
            ("z", quotient),
        ],
    );
    let body = scheme_term!(
        syntax,
        (motive_scheme QUOTIENT_ELIM, "A", "R", identity_family, sets, "h", coherence, "z")
    );
    let var_z = syntax.v("z");
    let statement = agree(syntax, var_z);
    syntax.theorem(arena, 3, &binders, statement, body)
}

pub fn quotient_scheme(arena: &mut TermArena) -> Vec<Declaration> {
    let mut syntax = SyntaxArena::new();
    vec![
        is_set_declaration(arena, &mut syntax),
        quotient_declaration(arena, &mut syntax),
        project_declaration(arena, &mut syntax),
        set_quotient_declaration(arena, &mut syntax),
        sound_declaration(arena, &mut syntax),
        effective_declaration(arena, &mut syntax),
        transport_declaration(arena, &mut syntax),
        elim_declaration(arena, &mut syntax),
        beta_declaration(arena, &mut syntax),
        id_trans_declaration(arena, &mut syntax),
        transport_const_declaration(arena, &mut syntax),
        lift_declaration(arena, &mut syntax),
        id_sym_declaration(arena, &mut syntax),
        id_cancel_declaration(arena, &mut syntax),
        prop_is_set_declaration(arena, &mut syntax),
        box_prop_declaration(arena, &mut syntax),
        ind_prop_declaration(arena, &mut syntax),
        coverage_declaration(arena, &mut syntax),
        unique_declaration(arena, &mut syntax),
        lift_beta_declaration(arena, &mut syntax),
    ]
}
