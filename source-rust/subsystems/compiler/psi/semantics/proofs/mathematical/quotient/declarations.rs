// Constructs the 20 declarations of the set-quotient scheme (7 primitive assumptions and 13 derived kernel theorems) anchored at any allocated `QuotientScheme` handles.

use super::*;

macro_rules! scheme_term {
    ($syntax:expr, $scheme:expr, $name:literal) => {
        $syntax.v($name)
    };
    ($syntax:expr, $scheme:expr, (ty $param:expr)) => {
        $syntax.ty($param)
    };
    ($syntax:expr, $scheme:expr, (strict $param:expr)) => {
        $syntax.strict($param)
    };
    ($syntax:expr, $scheme:expr, (sort $level:expr)) => {
        $syntax.sort($level)
    };
    ($syntax:expr, $scheme:expr, (quotient)) => {
        quotient_of($syntax, $scheme)
    };
    ($syntax:expr, $scheme:expr, (project $representative:tt)) => {{
        let representative = scheme_term!($syntax, $scheme, $representative);
        project_of($syntax, $scheme, representative)
    }};
    ($syntax:expr, $scheme:expr, (related $left:tt, $right:tt)) => {{
        let left_operand = scheme_term!($syntax, $scheme, $left);
        let right_operand = scheme_term!($syntax, $scheme, $right);
        related($syntax, left_operand, right_operand)
    }};
    ($syntax:expr, $scheme:expr, (sound $left:tt, $right:tt, $evidence:tt)) => {{
        let left_operand = scheme_term!($syntax, $scheme, $left);
        let right_operand = scheme_term!($syntax, $scheme, $right);
        let proof_term = scheme_term!($syntax, $scheme, $evidence);
        sound_of($syntax, $scheme, left_operand, right_operand, proof_term)
    }};
    ($syntax:expr, $scheme:expr, (is_set $level:expr, $carrier:tt)) => {{
        let carrier = scheme_term!($syntax, $scheme, $carrier);
        is_set($syntax, $scheme, $level, carrier)
    }};
    ($syntax:expr, $scheme:expr, (motive_scheme $declaration:expr $(, $arg:tt)*)) => {{
        let head = motive_scheme($syntax, $declaration);
        let arguments = [$(scheme_term!($syntax, $scheme, $arg)),*];
        $syntax.apps(head, arguments)
    }};
    ($syntax:expr, $scheme:expr, (scheme $declaration:expr, [$($level:expr),* $(,)?] $(, $arg:tt)*)) => {{
        let head = $syntax.scheme_at($declaration, [$($level),*]);
        let arguments = [$(scheme_term!($syntax, $scheme, $arg)),*];
        $syntax.apps(head, arguments)
    }};
    ($syntax:expr, $scheme:expr, (apps $head:tt, $($arg:tt),+ $(,)?)) => {{
        let function = scheme_term!($syntax, $scheme, $head);
        let arguments = [$(scheme_term!($syntax, $scheme, $arg)),+];
        $syntax.apps(function, arguments)
    }};
    ($syntax:expr, $scheme:expr, (pis [$(($name:literal : $domain:tt)),+ $(,)?] $body:tt)) => {{
        let binders = [$(($name, scheme_term!($syntax, $scheme, $domain))),+];
        let body = scheme_term!($syntax, $scheme, $body);
        $syntax.pis(binders, body)
    }};
    ($syntax:expr, $scheme:expr, (lams [$(($name:literal : $domain:tt)),+ $(,)?] $body:tt)) => {{
        let binders = [$(($name, scheme_term!($syntax, $scheme, $domain))),+];
        let body = scheme_term!($syntax, $scheme, $body);
        $syntax.lams(binders, body)
    }};
    ($syntax:expr, $scheme:expr, (related_pis $evidence:literal, $rest:tt)) => {{
        let rest = scheme_term!($syntax, $scheme, $rest);
        related_pis($syntax, $scheme, $evidence, rest)
    }};
    ($syntax:expr, $scheme:expr, (related_lams $rest:tt)) => {{
        let rest = scheme_term!($syntax, $scheme, $rest);
        related_lams($syntax, $scheme, rest)
    }};
    ($syntax:expr, $scheme:expr, (pi ($name:literal : $domain:tt) $body:tt)) => {{
        let domain = scheme_term!($syntax, $scheme, $domain);
        let body = scheme_term!($syntax, $scheme, $body);
        $syntax.pi($name, domain, body)
    }};
    ($syntax:expr, $scheme:expr, (lam ($name:literal : $domain:tt) $body:tt)) => {{
        let domain = scheme_term!($syntax, $scheme, $domain);
        let body = scheme_term!($syntax, $scheme, $body);
        $syntax.lam($name, domain, body)
    }};
    ($syntax:expr, $scheme:expr, (sigma ($name:literal : $domain:tt) $body:tt)) => {{
        let domain = scheme_term!($syntax, $scheme, $domain);
        let body = scheme_term!($syntax, $scheme, $body);
        $syntax.sigma($name, domain, body)
    }};
    ($syntax:expr, $scheme:expr, ($method:ident $arg0:tt)) => {{
        let arg0 = scheme_term!($syntax, $scheme, $arg0);
        $syntax.$method(arg0)
    }};
    ($syntax:expr, $scheme:expr, ($method:ident $arg0:tt, $arg1:tt)) => {{
        let arg0 = scheme_term!($syntax, $scheme, $arg0);
        let arg1 = scheme_term!($syntax, $scheme, $arg1);
        $syntax.$method(arg0, arg1)
    }};
    ($syntax:expr, $scheme:expr, ($method:ident $arg0:tt, $arg1:tt, $arg2:tt)) => {{
        let arg0 = scheme_term!($syntax, $scheme, $arg0);
        let arg1 = scheme_term!($syntax, $scheme, $arg1);
        let arg2 = scheme_term!($syntax, $scheme, $arg2);
        $syntax.$method(arg0, arg1, arg2)
    }};
    ($syntax:expr, $scheme:expr, ($method:ident $arg0:tt, $arg1:tt, $arg2:tt, $arg3:tt)) => {{
        let arg0 = scheme_term!($syntax, $scheme, $arg0);
        let arg1 = scheme_term!($syntax, $scheme, $arg1);
        let arg2 = scheme_term!($syntax, $scheme, $arg2);
        let arg3 = scheme_term!($syntax, $scheme, $arg3);
        $syntax.$method(arg0, arg1, arg2, arg3)
    }};
    ($syntax:expr, $scheme:expr, $value:ident) => {
        $value
    };
}

fn related_binders(
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
    evidence: &'static str,
) -> [(&'static str, Syntax); 3] {
    let _ = scheme;
    let carrier = syntax.v("A");
    let relation = scheme_term!(syntax, scheme, (related "a", "b"));
    [("a", carrier), ("b", carrier), (evidence, relation)]
}

fn related_pis(
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
    evidence: &'static str,
    rest: Syntax,
) -> Syntax {
    let binders = related_binders(syntax, scheme, evidence);
    syntax.pis(binders, rest)
}

fn related_lams(syntax: &mut SyntaxArena, scheme: QuotientScheme, rest: Syntax) -> Syntax {
    let binders = related_binders(syntax, scheme, "r");
    syntax.lams(binders, rest)
}

fn identity_binders(
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> [(&'static str, Syntax); 4] {
    let _ = scheme;
    let level_zero = syntax.ty(0);
    let carrier = syntax.v("X");
    let equality = scheme_term!(syntax, scheme, (id carrier, "x", "y"));
    [
        ("X", level_zero),
        ("x", carrier),
        ("y", carrier),
        ("p", equality),
    ]
}

fn is_set_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    let _ = scheme;
    syntax.clear();
    let identity = scheme_term!(syntax, scheme, (id "X", "x", "y"));
    let body = scheme_term!(
        syntax,
        scheme,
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

fn project_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    syntax.clear();
    let arrow = scheme_term!(syntax, scheme, (pi ("_": "A") (quotient)));
    let statement = pi_description(syntax, arrow);
    syntax.assume(arena, 2, statement)
}

fn set_quotient_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    syntax.clear();
    let set_quotient = scheme_term!(syntax, scheme, (is_set carrier_level(), (quotient)));
    let statement = pi_description(syntax, set_quotient);
    syntax.assume(arena, 2, statement)
}

fn sound_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    syntax.clear();
    let body = scheme_term!(
        syntax,
        scheme,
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
fn effective_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    syntax.clear();
    let rel_ab = scheme_term!(syntax, scheme, (related "a", "b"));
    let propositional = scheme_term!(
        syntax,
        scheme,
        (pis [("a": "A"), ("b": "A"), ("r": rel_ab), ("s": rel_ab)] (id rel_ab, "r", "s"))
    );
    let reflexive = scheme_term!(syntax, scheme, (pi ("a": "A") (related "a", "a")));
    let symmetric = scheme_term!(syntax, scheme, (related_pis "_", (related "b", "a")));
    let transitive = scheme_term!(
        syntax,
        scheme,
        (pis [("a": "A"), ("b": "A"), ("c": "A"), ("_": rel_ab), ("_": (related "b", "c"))] (related "a", "c"))
    );
    let projection_eq = scheme_term!(syntax, scheme, (id (quotient), (project "a"), (project "b")));
    let rest = scheme_term!(
        syntax,
        scheme,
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

fn transport_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    syntax.clear();
    let quotient = quotient_of(syntax, scheme);
    let motive = scheme_term!(
        syntax,
        scheme,
        (lam ("y": quotient) (lam ("_": (id quotient, (project "a"), "y")) (app "P", "y")))
    );
    let motive_ty = motive_type(syntax, scheme);
    let mut binders = described(syntax, &[("P", motive_ty)]);
    binders.extend(related_binders(syntax, scheme, "r"));
    let premise = scheme_term!(syntax, scheme, (app "P", (project "a")));
    let statement = scheme_term!(syntax, scheme, (pi ("_": premise) (app "P", (project "b"))));
    let body = scheme_term!(
        syntax,
        scheme,
        (lam ("h": premise) (jelim motive, "h", (project "b"), (sound "a", "b", "r")))
    );
    syntax.theorem(arena, 3, &binders, statement, body)
}

fn pi_cases(syntax: &mut SyntaxArena, scheme: QuotientScheme, rest: Syntax) -> Syntax {
    let quotient = quotient_of(syntax, scheme);
    let transported = scheme_term!(
        syntax,
        scheme,
        (motive_scheme scheme.transport, "A", "R", "P", "a", "b", "r", (app "d", "a"))
    );
    let sets = scheme_term!(
        syntax,
        scheme,
        (pi ("z": quotient) (is_set Level::Parameter(2), (app "P", "z")))
    );
    let coherence_type = scheme_term!(
        syntax,
        scheme,
        (related_pis "r", (id (app "P", (project "b")), transported, (app "d", "b")))
    );
    let family_motive = motive_type(syntax, scheme);
    let section_on_reps = scheme_term!(syntax, scheme, (pi ("a": "A") (app "P", (project "a"))));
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

fn elim_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    syntax.clear();
    let target = scheme_term!(syntax, scheme, (pi ("z": (quotient)) (app "P", "z")));
    let cases = pi_cases(syntax, scheme, target);
    let statement = pi_description(syntax, cases);
    syntax.assume(arena, 3, statement)
}

fn beta_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    syntax.clear();
    let section = scheme_term!(
        syntax,
        scheme,
        (motive_scheme scheme.elim, "A", "R", "P", "sets", "d", "c", (project "a"))
    );
    let target = scheme_term!(
        syntax,
        scheme,
        (pi ("a": "A") (id (app "P", (project "a")), section, (app "d", "a")))
    );
    let cases = pi_cases(syntax, scheme, target);
    let statement = pi_description(syntax, cases);
    syntax.assume(arena, 3, statement)
}

fn id_trans_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    let _ = scheme;
    syntax.clear();
    let motive = scheme_term!(
        syntax,
        scheme,
        (lam ("z2": "B") (lam ("_": (id "B", "y", "z2")) (id "B", "x", "z2")))
    );
    let level_zero = syntax.ty(0);
    let carrier = syntax.v("B");
    let path_xy = scheme_term!(syntax, scheme, (id "B", "x", "y"));
    let path_yz = scheme_term!(syntax, scheme, (id "B", "y", "z"));
    let binders = [
        ("B", level_zero),
        ("x", carrier),
        ("y", carrier),
        ("z", carrier),
        ("p", path_xy),
        ("q", path_yz),
    ];
    let statement = scheme_term!(syntax, scheme, (id "B", "x", "z"));
    let body = scheme_term!(syntax, scheme, (jelim motive, "p", "z", "q"));
    syntax.theorem(arena, 1, &binders, statement, body)
}

fn transport_const_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    let _ = scheme;
    syntax.clear();
    let constant_motive = scheme_term!(
        syntax,
        scheme,
        (lam ("y2": "A") (lam ("_": (id "A", "x", "y2")) "B"))
    );
    let inner = scheme_term!(syntax, scheme, (jelim constant_motive, "b", "y", "p"));
    let outer_motive = scheme_term!(
        syntax,
        scheme,
        (lam ("y2": "A") (lam ("p2": (id "A", "x", "y2")) (id "B", (jelim constant_motive, "b", "y2", "p2"), "b")))
    );
    let level_zero = syntax.ty(0);
    let level_one = syntax.ty(1);
    let domain_a = syntax.v("A");
    let domain_b = syntax.v("B");
    let path_xy = scheme_term!(syntax, scheme, (id "A", "x", "y"));
    let binders = [
        ("A", level_zero),
        ("B", level_one),
        ("x", domain_a),
        ("y", domain_a),
        ("p", path_xy),
        ("b", domain_b),
    ];
    let body = scheme_term!(syntax, scheme, (jelim outer_motive, (refl "B", "b"), "y", "p"));
    let statement = scheme_term!(syntax, scheme, (id "B", inner, "b"));
    syntax.theorem(arena, 2, &binders, statement, body)
}

/// The section `lift` takes to `elim` at the constant family `λ_. B`:
/// its case `f`, its fibers' setness `setB`, and the coherence the
/// congruence `respect` gives once transport along a constant family is
/// cancelled. [`lift_beta_declaration`] cites the same three, so its
/// point computation is about exactly the section `lift` defines.
fn lift_section(syntax: &mut SyntaxArena, scheme: QuotientScheme) -> [Syntax; 3] {
    let quotient = quotient_of(syntax, scheme);
    let constant_family = scheme_term!(syntax, scheme, (lam ("_": quotient) "B"));
    let transported_case = scheme_term!(
        syntax,
        scheme,
        (scheme scheme.transport_const, [carrier_level(), Level::Parameter(2)],
            quotient, "B", (project "a"), (project "b"), (sound "a", "b", "r"), (app "f", "a"))
    );
    let transported = scheme_term!(
        syntax,
        scheme,
        (motive_scheme scheme.transport, "A", "R", constant_family, "a", "b", "r", (app "f", "a"))
    );
    let coherence = scheme_term!(
        syntax,
        scheme,
        (related_lams
            (scheme scheme.id_trans, [Level::Parameter(2)],
                "B", transported, (app "f", "a"), (app "f", "b"), transported_case, (apps "respect", "a", "b", "r")))
    );
    let sets = scheme_term!(syntax, scheme, (lam ("_": quotient) "setB"));
    [constant_family, sets, coherence]
}

/// What `lift` and its point computation bind after `A` and `R`: the
/// result set `B`, the operation on representatives and its congruence.
fn lift_binders(syntax: &mut SyntaxArena, scheme: QuotientScheme) -> Vec<(&'static str, Syntax)> {
    let level_two = syntax.ty(2);
    let result_set = scheme_term!(syntax, scheme, (is_set Level::Parameter(2), "B"));
    let function_type = scheme_term!(syntax, scheme, (pi ("_": "A") "B"));
    let respect_type = scheme_term!(
        syntax,
        scheme,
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

fn lift_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    syntax.clear();
    let [family, sets, coherence] = lift_section(syntax, scheme);
    let quotient = quotient_of(syntax, scheme);
    let section = scheme_term!(
        syntax,
        scheme,
        (motive_scheme scheme.elim, "A", "R", family, sets, "f", coherence, "z")
    );
    let statement = scheme_term!(syntax, scheme, (pi ("_": quotient) "B"));
    let binders = lift_binders(syntax, scheme);
    let body = scheme_term!(syntax, scheme, (lam ("z": quotient) section));
    syntax.theorem(arena, 3, &binders, statement, body)
}

/// The point computation of `lift`: at the class of `a` it is `f a`.
/// Derived from `beta` at the section `lift` defines, so it adds no
/// assumption and no conversion rule; only the kernel's unfolding of the
/// derived `lift` relates the two.
fn lift_beta_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    syntax.clear();
    let [family, sets, coherence] = lift_section(syntax, scheme);
    let lifted = scheme_term!(
        syntax,
        scheme,
        (motive_scheme scheme.lift, "A", "R", "B", "setB", "f", "respect", (project "a"))
    );
    let statement = scheme_term!(syntax, scheme, (id "B", lifted, (app "f", "a")));
    let body = scheme_term!(
        syntax,
        scheme,
        (motive_scheme scheme.beta, "A", "R", family, sets, "f", coherence, "a")
    );
    let mut binders = lift_binders(syntax, scheme);
    let carrier_a = syntax.v("A");
    binders.push(("a", carrier_a));
    syntax.theorem(arena, 3, &binders, statement, body)
}

fn id_sym_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    syntax.clear();
    let motive = scheme_term!(
        syntax,
        scheme,
        (lam ("y2": "X") (lam ("_": (id "X", "x", "y2")) (id "X", "y2", "x")))
    );
    let body = scheme_term!(syntax, scheme, (jelim motive, (refl "X", "x"), "y", "p"));
    let binders = identity_binders(syntax, scheme);
    let statement = scheme_term!(syntax, scheme, (id "X", "y", "x"));
    syntax.theorem(arena, 1, &binders, statement, body)
}

fn cancelled(
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
    endpoint: &'static str,
    proof: &'static str,
) -> Syntax {
    let endpoint_var = syntax.v(endpoint);
    let proof_var = syntax.v(proof);
    let sym = scheme_term!(
        syntax,
        scheme,
        (scheme scheme.id_sym, [Level::Parameter(0)], "X", "x", endpoint_var, proof_var)
    );
    scheme_term!(
        syntax,
        scheme,
        (scheme scheme.id_trans, [Level::Parameter(0)], "X", endpoint_var, "x", endpoint_var, sym, proof_var)
    )
}

fn id_cancel_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    syntax.clear();
    let cancels = |syntax: &mut SyntaxArena, endpoint: &'static str, proof: &'static str| {
        let endpoint_var = syntax.v(endpoint);
        let lhs = cancelled(syntax, scheme, endpoint, proof);
        scheme_term!(
            syntax,
            scheme,
            (id (id "X", endpoint_var, endpoint_var), lhs, (refl "X", endpoint_var))
        )
    };
    let cancels_y2 = cancels(syntax, "y2", "p2");
    let motive = scheme_term!(
        syntax,
        scheme,
        (lam ("y2": "X") (lam ("p2": (id "X", "x", "y2")) cancels_y2))
    );
    let base = scheme_term!(syntax, scheme, (refl (id "X", "x", "x"), (refl "X", "x")));
    let body = scheme_term!(syntax, scheme, (jelim motive, base, "y", "p"));
    let binders = identity_binders(syntax, scheme);
    let statement = cancels(syntax, "y", "p");
    syntax.theorem(arena, 1, &binders, statement, body)
}

fn prop_is_set_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    syntax.clear();
    let normal = |syntax: &mut SyntaxArena, endpoint_name: &'static str| {
        let endpoint = syntax.v(endpoint_name);
        let sym = scheme_term!(
            syntax,
            scheme,
            (scheme scheme.id_sym, [Level::Parameter(0)], "X", "x", "x", (apps "f", "x", "x"))
        );
        scheme_term!(
            syntax,
            scheme,
            (scheme scheme.id_trans, [Level::Parameter(0)], "X", "x", "x", endpoint, sym, (apps "f", "x", endpoint))
        )
    };
    let norm_y2 = normal(syntax, "y2");
    let path_motive = scheme_term!(
        syntax,
        scheme,
        (lam ("y2": "X") (lam ("p2": (id "X", "x", "y2")) (id (id "X", "x", "y2"), "p2", norm_y2)))
    );
    let norm_x = normal(syntax, "x");
    let cancel_x = scheme_term!(
        syntax,
        scheme,
        (scheme scheme.id_cancel, [Level::Parameter(0)], "X", "x", "x", (apps "f", "x", "x"))
    );
    let path_base = scheme_term!(
        syntax,
        scheme,
        (scheme scheme.id_sym, [Level::Parameter(0)], (id "X", "x", "x"), norm_x, (refl "X", "x"), cancel_x)
    );
    let path_p = scheme_term!(syntax, scheme, (jelim path_motive, path_base, "y", "p"));
    let path_q = scheme_term!(syntax, scheme, (jelim path_motive, path_base, "y", "q"));
    let is_prop =
        scheme_term!(syntax, scheme, (pis [("x2": "X"), ("y2": "X")] (id "X", "x2", "y2")));
    let identity_xy = scheme_term!(syntax, scheme, (id "X", "x", "y"));
    let norm_y = normal(syntax, "y");
    let sym_q = scheme_term!(
        syntax,
        scheme,
        (scheme scheme.id_sym, [Level::Parameter(0)], identity_xy, "q", norm_y, path_q)
    );
    let body = scheme_term!(
        syntax,
        scheme,
        (lams [("x": "X"), ("y": "X"), ("p": identity_xy), ("q": identity_xy)]
            (scheme scheme.id_trans, [Level::Parameter(0)], identity_xy, "p", norm_y, "q", path_p, sym_q))
    );
    let level_zero = syntax.ty(0);
    let binders = [("X", level_zero), ("f", is_prop)];
    let statement = scheme_term!(syntax, scheme, (is_set Level::Parameter(0), "X"));
    syntax.theorem(arena, 1, &binders, statement, body)
}

fn box_prop_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    let _ = scheme;
    syntax.clear();
    let boxed_sort = scheme_term!(syntax, scheme, (boxed "S"));
    let intro_a = scheme_term!(syntax, scheme, (box_intro "S", "a"));
    let inner_motive =
        scheme_term!(syntax, scheme, (lam ("y3": boxed_sort) (id boxed_sort, intro_a, "y3")));
    let outer_motive = scheme_term!(
        syntax,
        scheme,
        (lam ("x2": boxed_sort) (pi ("y2": boxed_sort) (id boxed_sort, "x2", "y2")))
    );
    let case = scheme_term!(
        syntax,
        scheme,
        (lam ("a": "S") (lam ("y2": boxed_sort) (box_eliminate inner_motive, (lam ("b": "S") (refl boxed_sort, intro_a)), "y2")))
    );
    let strict_zero = syntax.strict(0);
    let binders = [("S", strict_zero), ("x", boxed_sort), ("y", boxed_sort)];
    let body = scheme_term!(syntax, scheme, (app (box_eliminate outer_motive, case, "x"), "y"));
    let statement = scheme_term!(syntax, scheme, (id boxed_sort, "x", "y"));
    syntax.theorem(arena, 1, &binders, statement, body)
}

fn ind_prop_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    syntax.clear();
    let quotient = quotient_of(syntax, scheme);
    let boxed_family = scheme_term!(syntax, scheme, (lam ("z2": quotient) (boxed (app "P", "z2"))));
    let sets = scheme_term!(
        syntax,
        scheme,
        (lam ("z3": quotient)
            (scheme scheme.prop_is_set, [Level::Parameter(2)],
                (boxed (app "P", "z3")),
                (scheme scheme.box_prop, [Level::Parameter(2)], (app "P", "z3"))))
    );
    let case = scheme_term!(
        syntax,
        scheme,
        (lam ("a": "A") (box_intro (app "P", (project "a")), (app "d", "a")))
    );
    let transported = scheme_term!(
        syntax,
        scheme,
        (motive_scheme scheme.transport, "A", "R", boxed_family, "a", "b", "r", (app case, "a"))
    );
    let coherence = scheme_term!(
        syntax,
        scheme,
        (related_lams
            (scheme scheme.box_prop, [Level::Parameter(2)],
                (app "P", (project "b")), transported, (app case, "b")))
    );
    let section = scheme_term!(
        syntax,
        scheme,
        (motive_scheme scheme.elim, "A", "R", boxed_family, sets, case, coherence, "z")
    );
    let pz = scheme_term!(syntax, scheme, (app "P", "z"));
    let unboxed = scheme_term!(
        syntax,
        scheme,
        (box_eliminate (lam ("_": (boxed pz)) pz), (lam ("t": pz) "t"), section)
    );
    let predicate_type = scheme_term!(syntax, scheme, (pi ("_": quotient) (strict 2)));
    let case_type = scheme_term!(syntax, scheme, (pi ("a": "A") (app "P", (project "a"))));
    let binders = described(
        syntax,
        &[("P", predicate_type), ("d", case_type), ("z", quotient)],
    );
    syntax.theorem(arena, 3, &binders, pz, unboxed)
}

fn coverage_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    syntax.clear();
    let quotient = quotient_of(syntax, scheme);
    let covered = |syntax: &mut SyntaxArena, anchor_name: &'static str| {
        let anchor = syntax.v(anchor_name);
        scheme_term!(syntax, scheme, (squash (sigma ("a2": "A") (id quotient, (project "a2"), anchor))))
    };
    let witness_a = scheme_term!(
        syntax,
        scheme,
        (sigma ("a2": "A") (id quotient, (project "a2"), (project "a")))
    );
    let case = scheme_term!(
        syntax,
        scheme,
        (lam ("a": "A") (squash_intro witness_a, (pair "a", (refl quotient, (project "a")))))
    );
    let covered_z2 = covered(syntax, "z2");
    let motive = scheme_term!(syntax, scheme, (lam ("z2": quotient) covered_z2));
    let body = scheme_term!(
        syntax,
        scheme,
        (scheme scheme.ind_prop, [Level::Parameter(0), Level::Parameter(1), carrier_level()],
            "A", "R", motive, case, "z")
    );
    let binders = described(syntax, &[("z", quotient)]);
    let statement = covered(syntax, "z");
    syntax.theorem(arena, 2, &binders, statement, body)
}

fn unique_declaration(
    arena: &mut TermArena,
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
) -> Declaration {
    syntax.clear();
    let quotient = quotient_of(syntax, scheme);
    let agree = |syntax: &mut SyntaxArena, at: Syntax| scheme_term!(syntax, scheme, (id (app "P", at), (app "s1", at), (app "s2", at)));
    let var_z2 = syntax.v("z2");
    let agree_z2 = agree(syntax, var_z2);
    let identity_family = scheme_term!(syntax, scheme, (lam ("z2": quotient) agree_z2));
    let var_z3 = syntax.v("z3");
    let agree_z3 = agree(syntax, var_z3);
    let sets = scheme_term!(
        syntax,
        scheme,
        (lam ("z3": quotient)
            (scheme scheme.prop_is_set, [Level::Parameter(2)],
                agree_z3,
                (apps "sets", "z3", (app "s1", "z3"), (app "s2", "z3"))))
    );
    let transported = scheme_term!(
        syntax,
        scheme,
        (motive_scheme scheme.transport, "A", "R", identity_family, "a", "b", "r", (app "h", "a"))
    );
    let coherence = scheme_term!(
        syntax,
        scheme,
        (related_lams
            (apps "sets", (project "b"), (app "s1", (project "b")), (app "s2", (project "b")), transported, (app "h", "b")))
    );
    let section_type = scheme_term!(syntax, scheme, (pi ("z": quotient) (app "P", "z")));
    let sets_type = scheme_term!(
        syntax,
        scheme,
        (pi ("z": quotient) (is_set Level::Parameter(2), (app "P", "z")))
    );
    let proj_a = scheme_term!(syntax, scheme, (project "a"));
    let agree_proj_a = agree(syntax, proj_a);
    let agreement_type = scheme_term!(syntax, scheme, (pi ("a": "A") agree_proj_a));
    let motive_ty = motive_type(syntax, scheme);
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
        scheme,
        (motive_scheme scheme.elim, "A", "R", identity_family, sets, "h", coherence, "z")
    );
    let var_z = syntax.v("z");
    let statement = agree(syntax, var_z);
    syntax.theorem(arena, 3, &binders, statement, body)
}

pub(super) fn quotient_scheme_declarations(
    arena: &mut TermArena,
    scheme: QuotientScheme,
) -> Vec<Declaration> {
    let mut syntax = SyntaxArena::new();
    vec![
        is_set_declaration(arena, &mut syntax, scheme),
        quotient_declaration(arena, &mut syntax),
        project_declaration(arena, &mut syntax, scheme),
        set_quotient_declaration(arena, &mut syntax, scheme),
        sound_declaration(arena, &mut syntax, scheme),
        effective_declaration(arena, &mut syntax, scheme),
        transport_declaration(arena, &mut syntax, scheme),
        elim_declaration(arena, &mut syntax, scheme),
        beta_declaration(arena, &mut syntax, scheme),
        id_trans_declaration(arena, &mut syntax, scheme),
        transport_const_declaration(arena, &mut syntax, scheme),
        lift_declaration(arena, &mut syntax, scheme),
        id_sym_declaration(arena, &mut syntax, scheme),
        id_cancel_declaration(arena, &mut syntax, scheme),
        prop_is_set_declaration(arena, &mut syntax, scheme),
        box_prop_declaration(arena, &mut syntax, scheme),
        ind_prop_declaration(arena, &mut syntax, scheme),
        coverage_declaration(arena, &mut syntax, scheme),
        unique_declaration(arena, &mut syntax, scheme),
        lift_beta_declaration(arena, &mut syntax, scheme),
    ]
}

/// Builds the 20 set-quotient declarations anchored at `base`, returning both
/// the allocated `QuotientScheme` handles and the declarations.
pub fn quotient_scheme_at(
    arena: &mut TermArena,
    base: u32,
) -> Option<(QuotientScheme, Vec<Declaration>)> {
    let scheme = QuotientScheme::at(base)?;
    let declarations = quotient_scheme_declarations(arena, scheme);
    Some((scheme, declarations))
}

/// Builds the 20 set-quotient declarations anchored at slot `0` (for standalone
/// kernel signatures that start with the quotient scheme).
pub fn quotient_scheme(arena: &mut TermArena) -> Vec<Declaration> {
    quotient_scheme_declarations(arena, QuotientScheme::at(0).expect("base 0 fits in u32"))
}
