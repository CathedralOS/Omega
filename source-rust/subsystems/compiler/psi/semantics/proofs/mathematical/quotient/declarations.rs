// Constructs the 20 declarations of the set-quotient scheme (7 primitive assumptions and 13 derived kernel theorems).

use super::*;

fn is_set_declaration(arena: &mut TermArena, syntax_arena: &mut SyntaxArena) -> Declaration {
    syntax_arena.clear();
    let x_ty = syntax_arena.v("X");
    let x = syntax_arena.v("x");
    let y = syntax_arena.v("y");
    let p = syntax_arena.v("p");
    let q = syntax_arena.v("q");
    let identity = syntax_arena.id(x_ty, x, y);
    let statement = syntax_arena.id(identity, p, q);
    let body = syntax_arena.pis(
        [("x", x_ty), ("y", x_ty), ("p", identity), ("q", identity)],
        statement,
    );
    let u0 = syntax_arena.ty(0);
    syntax_arena.theorem(arena, 1, &[("X", u0)], u0, body)
}

fn quotient_declaration(arena: &mut TermArena, syntax_arena: &mut SyntaxArena) -> Declaration {
    syntax_arena.clear();
    let carrier = syntax_arena.sort(carrier_level());
    let statement = pi_description(syntax_arena, carrier);
    syntax_arena.assume(arena, 2, statement)
}

fn project_declaration(arena: &mut TermArena, syntax_arena: &mut SyntaxArena) -> Declaration {
    syntax_arena.clear();
    let a = syntax_arena.v("A");
    let q = quotient_of(syntax_arena);
    let arrow = syntax_arena.pi("_", a, q);
    let statement = pi_description(syntax_arena, arrow);
    syntax_arena.assume(arena, 2, statement)
}

fn set_quotient_declaration(arena: &mut TermArena, syntax_arena: &mut SyntaxArena) -> Declaration {
    syntax_arena.clear();
    let q = quotient_of(syntax_arena);
    let set_q = is_set(syntax_arena, carrier_level(), q);
    let statement = pi_description(syntax_arena, set_q);
    syntax_arena.assume(arena, 2, statement)
}

fn sound_declaration(arena: &mut TermArena, syntax_arena: &mut SyntaxArena) -> Declaration {
    syntax_arena.clear();
    let q = quotient_of(syntax_arena);
    let a = syntax_arena.v("a");
    let b = syntax_arena.v("b");
    let proj_a = project_of(syntax_arena, a);
    let proj_b = project_of(syntax_arena, b);
    let eq = syntax_arena.id(q, proj_a, proj_b);
    let body = related_pis(syntax_arena, "_", eq);
    let statement = pi_description(syntax_arena, body);
    syntax_arena.assume(arena, 2, statement)
}

/// Effectivity is consistent only for a propositional equivalence
/// relation (wiki/spec/proofs/quotients.md#set-quotient-foundation), so
/// the law takes those proofs as explicit hypotheses. Without them, the
/// constant relation `λ_ _. Id Two zero one` would let
/// `effective(x, x, refl)` prove `Id Two zero one`. The quotient type
/// itself stays indexed only by `A` and `R`, as the spec requires.
fn effective_declaration(arena: &mut TermArena, syntax_arena: &mut SyntaxArena) -> Declaration {
    syntax_arena.clear();
    let a_ty = syntax_arena.v("A");
    let a = syntax_arena.v("a");
    let b = syntax_arena.v("b");
    let c = syntax_arena.v("c");
    let r = syntax_arena.v("r");
    let s_var = syntax_arena.v("s");
    let rel_ab = related(syntax_arena, a, b);
    let rel_aa = related(syntax_arena, a, a);
    let rel_ba = related(syntax_arena, b, a);
    let rel_bc = related(syntax_arena, b, c);
    let rel_ac = related(syntax_arena, a, c);
    let rel_eq = syntax_arena.id(rel_ab, r, s_var);
    let propositional = syntax_arena.pis(
        [("a", a_ty), ("b", a_ty), ("r", rel_ab), ("s", rel_ab)],
        rel_eq,
    );
    let reflexive = syntax_arena.pi("a", a_ty, rel_aa);
    let symmetric = related_pis(syntax_arena, "_", rel_ba);
    let transitive = syntax_arena.pis(
        [
            ("a", a_ty),
            ("b", a_ty),
            ("c", a_ty),
            ("_", rel_ab),
            ("_", rel_bc),
        ],
        rel_ac,
    );
    let q = quotient_of(syntax_arena);
    let proj_a = project_of(syntax_arena, a);
    let proj_b = project_of(syntax_arena, b);
    let proj_eq = syntax_arena.id(q, proj_a, proj_b);
    let rest = syntax_arena.pis(
        [
            ("propositional", propositional),
            ("reflexive", reflexive),
            ("symmetric", symmetric),
            ("transitive", transitive),
            ("a", a_ty),
            ("b", a_ty),
            ("_", proj_eq),
        ],
        rel_ab,
    );
    let statement = pi_description(syntax_arena, rest);
    syntax_arena.assume(arena, 2, statement)
}

fn transport_declaration(arena: &mut TermArena, syntax_arena: &mut SyntaxArena) -> Declaration {
    syntax_arena.clear();
    let q = quotient_of(syntax_arena);
    let p_fn = syntax_arena.v("P");
    let a = syntax_arena.v("a");
    let b = syntax_arena.v("b");
    let r = syntax_arena.v("r");
    let y = syntax_arena.v("y");
    let h = syntax_arena.v("h");
    let proj_a = project_of(syntax_arena, a);
    let proj_b = project_of(syntax_arena, b);
    let py = syntax_arena.app(p_fn, y);
    let eq_ay = syntax_arena.id(q, proj_a, y);
    let motive_inner = syntax_arena.lam("_", eq_ay, py);
    let motive = syntax_arena.lam("y", q, motive_inner);
    let m_ty = motive_type(syntax_arena);
    let mut binders = described(syntax_arena, &[("P", m_ty)]);
    binders.extend(related_binders(syntax_arena, "r"));
    let premise = syntax_arena.app(p_fn, proj_a);
    let conclusion = syntax_arena.app(p_fn, proj_b);
    let statement = syntax_arena.pi("_", premise, conclusion);
    let soundness = sound_of(syntax_arena, a, b, r);
    let elim = syntax_arena.jelim(motive, h, proj_b, soundness);
    let body = syntax_arena.lam("h", premise, elim);
    syntax_arena.theorem(arena, 3, &binders, statement, body)
}

fn pi_cases(syntax_arena: &mut SyntaxArena, rest: Syntax) -> Syntax {
    let a_ty = syntax_arena.v("A");
    let r_rel = syntax_arena.v("R");
    let p_fn = syntax_arena.v("P");
    let d_fn = syntax_arena.v("d");
    let a = syntax_arena.v("a");
    let b = syntax_arena.v("b");
    let r = syntax_arena.v("r");
    let z = syntax_arena.v("z");
    let q = quotient_of(syntax_arena);
    let proj_a = project_of(syntax_arena, a);
    let proj_b = project_of(syntax_arena, b);
    let d_a = syntax_arena.app(d_fn, a);
    let d_b = syntax_arena.app(d_fn, b);
    let transport = motive_scheme(syntax_arena, QUOTIENT_TRANSPORT);
    let transported = syntax_arena.apps(transport, [a_ty, r_rel, p_fn, a, b, r, d_a]);
    let pz = syntax_arena.app(p_fn, z);
    let set_pz = is_set(syntax_arena, Level::Parameter(2), pz);
    let sets = syntax_arena.pi("z", q, set_pz);
    let p_proj_b = syntax_arena.app(p_fn, proj_b);
    let respects = syntax_arena.id(p_proj_b, transported, d_b);
    let m_ty = motive_type(syntax_arena);
    let p_proj_a = syntax_arena.app(p_fn, proj_a);
    let d_ty = syntax_arena.pi("a", a_ty, p_proj_a);
    let c_ty = related_pis(syntax_arena, "r", respects);
    syntax_arena.pis(
        [("P", m_ty), ("sets", sets), ("d", d_ty), ("c", c_ty)],
        rest,
    )
}

fn related_binders(
    syntax_arena: &mut SyntaxArena,
    evidence: &'static str,
) -> [(&'static str, Syntax); 3] {
    let a_ty = syntax_arena.v("A");
    let a = syntax_arena.v("a");
    let b = syntax_arena.v("b");
    let rel = related(syntax_arena, a, b);
    [("a", a_ty), ("b", a_ty), (evidence, rel)]
}

fn related_pis(syntax_arena: &mut SyntaxArena, evidence: &'static str, rest: Syntax) -> Syntax {
    let binders = related_binders(syntax_arena, evidence);
    syntax_arena.pis(binders, rest)
}

fn related_lams(syntax_arena: &mut SyntaxArena, rest: Syntax) -> Syntax {
    let binders = related_binders(syntax_arena, "r");
    syntax_arena.lams(binders, rest)
}

fn elim_declaration(arena: &mut TermArena, syntax_arena: &mut SyntaxArena) -> Declaration {
    syntax_arena.clear();
    let q = quotient_of(syntax_arena);
    let p_fn = syntax_arena.v("P");
    let z = syntax_arena.v("z");
    let pz = syntax_arena.app(p_fn, z);
    let target = syntax_arena.pi("z", q, pz);
    let cases = pi_cases(syntax_arena, target);
    let statement = pi_description(syntax_arena, cases);
    syntax_arena.assume(arena, 3, statement)
}

fn beta_declaration(arena: &mut TermArena, syntax_arena: &mut SyntaxArena) -> Declaration {
    syntax_arena.clear();
    let a_ty = syntax_arena.v("A");
    let r_rel = syntax_arena.v("R");
    let p_fn = syntax_arena.v("P");
    let sets = syntax_arena.v("sets");
    let d_fn = syntax_arena.v("d");
    let c = syntax_arena.v("c");
    let a = syntax_arena.v("a");
    let proj_a = project_of(syntax_arena, a);
    let elim = motive_scheme(syntax_arena, QUOTIENT_ELIM);
    let section = syntax_arena.apps(elim, [a_ty, r_rel, p_fn, sets, d_fn, c, proj_a]);
    let p_proj_a = syntax_arena.app(p_fn, proj_a);
    let d_a = syntax_arena.app(d_fn, a);
    let computes = syntax_arena.id(p_proj_a, section, d_a);
    let target = syntax_arena.pi("a", a_ty, computes);
    let cases = pi_cases(syntax_arena, target);
    let statement = pi_description(syntax_arena, cases);
    syntax_arena.assume(arena, 3, statement)
}

fn id_trans_declaration(arena: &mut TermArena, syntax_arena: &mut SyntaxArena) -> Declaration {
    syntax_arena.clear();
    let b_ty = syntax_arena.v("B");
    let x = syntax_arena.v("x");
    let y = syntax_arena.v("y");
    let z = syntax_arena.v("z");
    let z2 = syntax_arena.v("z2");
    let p = syntax_arena.v("p");
    let q = syntax_arena.v("q");
    let eq_yz2 = syntax_arena.id(b_ty, y, z2);
    let eq_xz2 = syntax_arena.id(b_ty, x, z2);
    let motive_inner = syntax_arena.lam("_", eq_yz2, eq_xz2);
    let motive = syntax_arena.lam("z2", b_ty, motive_inner);
    let u0 = syntax_arena.ty(0);
    let eq_xy = syntax_arena.id(b_ty, x, y);
    let eq_yz = syntax_arena.id(b_ty, y, z);
    let eq_xz = syntax_arena.id(b_ty, x, z);
    let binders = [
        ("B", u0),
        ("x", b_ty),
        ("y", b_ty),
        ("z", b_ty),
        ("p", eq_xy),
        ("q", eq_yz),
    ];
    let body = syntax_arena.jelim(motive, p, z, q);
    syntax_arena.theorem(arena, 1, &binders, eq_xz, body)
}

fn transport_const_declaration(
    arena: &mut TermArena,
    syntax_arena: &mut SyntaxArena,
) -> Declaration {
    syntax_arena.clear();
    let a_ty = syntax_arena.v("A");
    let b_ty = syntax_arena.v("B");
    let x = syntax_arena.v("x");
    let y = syntax_arena.v("y");
    let y2 = syntax_arena.v("y2");
    let p = syntax_arena.v("p");
    let p2 = syntax_arena.v("p2");
    let b = syntax_arena.v("b");
    let eq_xy2 = syntax_arena.id(a_ty, x, y2);
    let const_inner = syntax_arena.lam("_", eq_xy2, b_ty);
    let constant_motive = syntax_arena.lam("y2", a_ty, const_inner);
    let inner = syntax_arena.jelim(constant_motive, b, y, p);
    let inner_y2 = syntax_arena.jelim(constant_motive, b, y2, p2);
    let outer_target = syntax_arena.id(b_ty, inner_y2, b);
    let outer_inner = syntax_arena.lam("p2", eq_xy2, outer_target);
    let outer_motive = syntax_arena.lam("y2", a_ty, outer_inner);
    let u0 = syntax_arena.ty(0);
    let u1 = syntax_arena.ty(1);
    let eq_xy = syntax_arena.id(a_ty, x, y);
    let binders = [
        ("A", u0),
        ("B", u1),
        ("x", a_ty),
        ("y", a_ty),
        ("p", eq_xy),
        ("b", b_ty),
    ];
    let base = syntax_arena.refl(b_ty, b);
    let body = syntax_arena.jelim(outer_motive, base, y, p);
    let statement = syntax_arena.id(b_ty, inner, b);
    syntax_arena.theorem(arena, 2, &binders, statement, body)
}

/// The section `lift` takes to `elim` at the constant family `λ_. B`:
/// its case `f`, its fibers' setness `setB`, and the coherence the
/// congruence `respect` gives once transport along a constant family is
/// cancelled. [`lift_beta_declaration`] cites the same three, so its
/// point computation is about exactly the section `lift` defines.
fn lift_section(syntax_arena: &mut SyntaxArena) -> [Syntax; 3] {
    let a_ty = syntax_arena.v("A");
    let r_rel = syntax_arena.v("R");
    let b_ty = syntax_arena.v("B");
    let f_fn = syntax_arena.v("f");
    let set_b = syntax_arena.v("setB");
    let respect = syntax_arena.v("respect");
    let a = syntax_arena.v("a");
    let b = syntax_arena.v("b");
    let r = syntax_arena.v("r");
    let q = quotient_of(syntax_arena);
    let proj_a = project_of(syntax_arena, a);
    let proj_b = project_of(syntax_arena, b);
    let f_a = syntax_arena.app(f_fn, a);
    let f_b = syntax_arena.app(f_fn, b);
    let constant_family = syntax_arena.lam("_", q, b_ty);
    let soundness = sound_of(syntax_arena, a, b, r);
    let transport_const = syntax_arena.scheme_at(
        QUOTIENT_TRANSPORT_CONST,
        [carrier_level(), Level::Parameter(2)],
    );
    let transported_case =
        syntax_arena.apps(transport_const, [q, b_ty, proj_a, proj_b, soundness, f_a]);
    let transport = motive_scheme(syntax_arena, QUOTIENT_TRANSPORT);
    let transported = syntax_arena.apps(transport, [a_ty, r_rel, constant_family, a, b, r, f_a]);
    let id_trans = syntax_arena.scheme_at(QUOTIENT_ID_TRANS, [Level::Parameter(2)]);
    let respect_abr = syntax_arena.apps(respect, [a, b, r]);
    let coherence_body = syntax_arena.apps(
        id_trans,
        [b_ty, transported, f_a, f_b, transported_case, respect_abr],
    );
    let coherence = related_lams(syntax_arena, coherence_body);
    let sets = syntax_arena.lam("_", q, set_b);
    [constant_family, sets, coherence]
}

/// What `lift` and its point computation bind after `A` and `R`: the
/// result set `B`, the operation on representatives and its congruence.
fn lift_binders(syntax_arena: &mut SyntaxArena) -> Vec<(&'static str, Syntax)> {
    let a_ty = syntax_arena.v("A");
    let b_ty = syntax_arena.v("B");
    let f_fn = syntax_arena.v("f");
    let a = syntax_arena.v("a");
    let b = syntax_arena.v("b");
    let u2 = syntax_arena.ty(2);
    let set_b = is_set(syntax_arena, Level::Parameter(2), b_ty);
    let f_ty = syntax_arena.pi("_", a_ty, b_ty);
    let f_a = syntax_arena.app(f_fn, a);
    let f_b = syntax_arena.app(f_fn, b);
    let eq_fa_fb = syntax_arena.id(b_ty, f_a, f_b);
    let respect_type = related_pis(syntax_arena, "_", eq_fa_fb);
    described(
        syntax_arena,
        &[
            ("B", u2),
            ("setB", set_b),
            ("f", f_ty),
            ("respect", respect_type),
        ],
    )
}

fn lift_declaration(arena: &mut TermArena, syntax_arena: &mut SyntaxArena) -> Declaration {
    syntax_arena.clear();
    let [family, sets, coherence] = lift_section(syntax_arena);
    let a_ty = syntax_arena.v("A");
    let r_rel = syntax_arena.v("R");
    let b_ty = syntax_arena.v("B");
    let f_fn = syntax_arena.v("f");
    let z = syntax_arena.v("z");
    let q = quotient_of(syntax_arena);
    let elim = motive_scheme(syntax_arena, QUOTIENT_ELIM);
    let section = syntax_arena.apps(elim, [a_ty, r_rel, family, sets, f_fn, coherence, z]);
    let statement = syntax_arena.pi("_", q, b_ty);
    let binders = lift_binders(syntax_arena);
    let body = syntax_arena.lam("z", q, section);
    syntax_arena.theorem(arena, 3, &binders, statement, body)
}

/// The point computation of `lift`: at the class of `a` it is `f a`.
/// Derived from `beta` at the section `lift` defines, so it adds no
/// assumption and no conversion rule; only the kernel's unfolding of the
/// derived `lift` relates the two.
fn lift_beta_declaration(arena: &mut TermArena, syntax_arena: &mut SyntaxArena) -> Declaration {
    syntax_arena.clear();
    let [family, sets, coherence] = lift_section(syntax_arena);
    let a_ty = syntax_arena.v("A");
    let r_rel = syntax_arena.v("R");
    let b_ty = syntax_arena.v("B");
    let set_b = syntax_arena.v("setB");
    let f_fn = syntax_arena.v("f");
    let respect = syntax_arena.v("respect");
    let a = syntax_arena.v("a");
    let proj_a = project_of(syntax_arena, a);
    let lift = motive_scheme(syntax_arena, QUOTIENT_LIFT);
    let lifted = syntax_arena.apps(lift, [a_ty, r_rel, b_ty, set_b, f_fn, respect, proj_a]);
    let f_a = syntax_arena.app(f_fn, a);
    let statement = syntax_arena.id(b_ty, lifted, f_a);
    let beta = motive_scheme(syntax_arena, QUOTIENT_BETA);
    let body = syntax_arena.apps(beta, [a_ty, r_rel, family, sets, f_fn, coherence, a]);
    let mut binders = lift_binders(syntax_arena);
    binders.push(("a", a_ty));
    syntax_arena.theorem(arena, 3, &binders, statement, body)
}

fn identity_binders(syntax_arena: &mut SyntaxArena) -> [(&'static str, Syntax); 4] {
    let u0 = syntax_arena.ty(0);
    let x_ty = syntax_arena.v("X");
    let x = syntax_arena.v("x");
    let y = syntax_arena.v("y");
    let eq_xy = syntax_arena.id(x_ty, x, y);
    [("X", u0), ("x", x_ty), ("y", x_ty), ("p", eq_xy)]
}

fn id_sym_declaration(arena: &mut TermArena, syntax_arena: &mut SyntaxArena) -> Declaration {
    syntax_arena.clear();
    let x_ty = syntax_arena.v("X");
    let x = syntax_arena.v("x");
    let y = syntax_arena.v("y");
    let y2 = syntax_arena.v("y2");
    let p = syntax_arena.v("p");
    let eq_xy2 = syntax_arena.id(x_ty, x, y2);
    let eq_y2x = syntax_arena.id(x_ty, y2, x);
    let motive_inner = syntax_arena.lam("_", eq_xy2, eq_y2x);
    let motive = syntax_arena.lam("y2", x_ty, motive_inner);
    let base = syntax_arena.refl(x_ty, x);
    let body = syntax_arena.jelim(motive, base, y, p);
    let binders = identity_binders(syntax_arena);
    let statement = syntax_arena.id(x_ty, y, x);
    syntax_arena.theorem(arena, 1, &binders, statement, body)
}

fn cancelled(
    syntax_arena: &mut SyntaxArena,
    endpoint: &'static str,
    proof: &'static str,
) -> Syntax {
    let x_ty = syntax_arena.v("X");
    let x = syntax_arena.v("x");
    let end = syntax_arena.v(endpoint);
    let prf = syntax_arena.v(proof);
    let id_sym = syntax_arena.scheme_at(QUOTIENT_ID_SYM, [Level::Parameter(0)]);
    let reversed_identity_proof = syntax_arena.apps(id_sym, [x_ty, x, end, prf]);
    let id_trans = syntax_arena.scheme_at(QUOTIENT_ID_TRANS, [Level::Parameter(0)]);
    syntax_arena.apps(id_trans, [x_ty, end, x, end, reversed_identity_proof, prf])
}

fn id_cancel_declaration(arena: &mut TermArena, s: &mut SyntaxArena) -> Declaration {
    s.clear();
    let cancels = |s: &mut SyntaxArena, endpoint: &'static str, proof: &'static str| {
        let x_ty = s.v("X");
        let end = s.v(endpoint);
        let id_ee = s.id(x_ty, end, end);
        let left_term = cancelled(s, endpoint, proof);
        let right_term = s.refl(x_ty, end);
        s.id(id_ee, left_term, right_term)
    };
    let x_ty = s.v("X");
    let x = s.v("x");
    let y = s.v("y");
    let y2 = s.v("y2");
    let p = s.v("p");
    let eq_xy2 = s.id(x_ty, x, y2);
    let cancels_y2 = cancels(s, "y2", "p2");
    let motive_inner = s.lam("p2", eq_xy2, cancels_y2);
    let motive = s.lam("y2", x_ty, motive_inner);
    let eq_xx = s.id(x_ty, x, x);
    let refl_x = s.refl(x_ty, x);
    let base = s.refl(eq_xx, refl_x);
    let body = s.jelim(motive, base, y, p);
    let binders = identity_binders(s);
    let statement = cancels(s, "y", "p");
    s.theorem(arena, 1, &binders, statement, body)
}

fn prop_is_set_declaration(arena: &mut TermArena, s: &mut SyntaxArena) -> Declaration {
    s.clear();
    let x_ty = s.v("X");
    let f_fn = s.v("f");
    let x = s.v("x");
    let y = s.v("y");
    let y2 = s.v("y2");
    let x2 = s.v("x2");
    let p = s.v("p");
    let q = s.v("q");
    let p2 = s.v("p2");
    let prop = |s: &mut SyntaxArena, endpoint: Syntax| s.apps(f_fn, [x, endpoint]);
    let normal = |s: &mut SyntaxArena, endpoint: Syntax| {
        let id_sym = s.scheme_at(QUOTIENT_ID_SYM, [Level::Parameter(0)]);
        let prop_x = prop(s, x);
        let reversed_identity_proof = s.apps(id_sym, [x_ty, x, x, prop_x]);
        let prop_end = prop(s, endpoint);
        let id_trans = s.scheme_at(QUOTIENT_ID_TRANS, [Level::Parameter(0)]);
        s.apps(
            id_trans,
            [x_ty, x, x, endpoint, reversed_identity_proof, prop_end],
        )
    };
    let eq_xy2 = s.id(x_ty, x, y2);
    let norm_y2 = normal(s, y2);
    let path_target = s.id(eq_xy2, p2, norm_y2);
    let path_motive_inner = s.lam("p2", eq_xy2, path_target);
    let path_motive = s.lam("y2", x_ty, path_motive_inner);
    let eq_xx = s.id(x_ty, x, x);
    let norm_x = normal(s, x);
    let refl_x = s.refl(x_ty, x);
    let prop_x = prop(s, x);
    let id_cancel = s.scheme_at(QUOTIENT_ID_CANCEL, [Level::Parameter(0)]);
    let cancel_x = s.apps(id_cancel, [x_ty, x, x, prop_x]);
    let id_sym_base = s.scheme_at(QUOTIENT_ID_SYM, [Level::Parameter(0)]);
    let path_base = s.apps(id_sym_base, [eq_xx, norm_x, refl_x, cancel_x]);
    let path_p = s.jelim(path_motive, path_base, y, p);
    let path_q = s.jelim(path_motive, path_base, y, q);
    let eq_x2y2 = s.id(x_ty, x2, y2);
    let is_prop_inner = s.pi("y2", x_ty, eq_x2y2);
    let is_prop = s.pi("x2", x_ty, is_prop_inner);
    let identity_xy = s.id(x_ty, x, y);
    let norm_y = normal(s, y);
    let id_sym_q = s.scheme_at(QUOTIENT_ID_SYM, [Level::Parameter(0)]);
    let sym_q = s.apps(id_sym_q, [identity_xy, q, norm_y, path_q]);
    let id_trans_pq = s.scheme_at(QUOTIENT_ID_TRANS, [Level::Parameter(0)]);
    let body_inner = s.apps(id_trans_pq, [identity_xy, p, norm_y, q, path_p, sym_q]);
    let body = s.lams(
        [
            ("x", x_ty),
            ("y", x_ty),
            ("p", identity_xy),
            ("q", identity_xy),
        ],
        body_inner,
    );
    let u0 = s.ty(0);
    let binders = [("X", u0), ("f", is_prop)];
    let statement = is_set(s, Level::Parameter(0), x_ty);
    s.theorem(arena, 1, &binders, statement, body)
}

fn box_prop_declaration(arena: &mut TermArena, syntax_arena: &mut SyntaxArena) -> Declaration {
    syntax_arena.clear();
    let s_ty = syntax_arena.v("S");
    let a = syntax_arena.v("a");
    let x = syntax_arena.v("x");
    let y = syntax_arena.v("y");
    let x2 = syntax_arena.v("x2");
    let y2 = syntax_arena.v("y2");
    let y3 = syntax_arena.v("y3");
    let boxed_s = syntax_arena.boxed(s_ty);
    let intro_a = syntax_arena.box_intro(s_ty, a);
    let inner_target = syntax_arena.id(boxed_s, intro_a, y3);
    let inner_motive = syntax_arena.lam("y3", boxed_s, inner_target);
    let outer_eq = syntax_arena.id(boxed_s, x2, y2);
    let outer_pi = syntax_arena.pi("y2", boxed_s, outer_eq);
    let outer_motive = syntax_arena.lam("x2", boxed_s, outer_pi);
    let refl_intro_a = syntax_arena.refl(boxed_s, intro_a);
    let inner_case = syntax_arena.lam("b", s_ty, refl_intro_a);
    let inner_elim = syntax_arena.box_elim(inner_motive, inner_case, y2);
    let case_y2 = syntax_arena.lam("y2", boxed_s, inner_elim);
    let case = syntax_arena.lam("a", s_ty, case_y2);
    let s0 = syntax_arena.strict(0);
    let binders = [("S", s0), ("x", boxed_s), ("y", boxed_s)];
    let outer_elim = syntax_arena.box_elim(outer_motive, case, x);
    let body = syntax_arena.app(outer_elim, y);
    let statement = syntax_arena.id(boxed_s, x, y);
    syntax_arena.theorem(arena, 1, &binders, statement, body)
}

fn ind_prop_declaration(arena: &mut TermArena, syntax_arena: &mut SyntaxArena) -> Declaration {
    syntax_arena.clear();
    let a_ty = syntax_arena.v("A");
    let r_rel = syntax_arena.v("R");
    let p_fn = syntax_arena.v("P");
    let d_fn = syntax_arena.v("d");
    let a = syntax_arena.v("a");
    let b = syntax_arena.v("b");
    let r = syntax_arena.v("r");
    let z = syntax_arena.v("z");
    let z2 = syntax_arena.v("z2");
    let z3 = syntax_arena.v("z3");
    let t = syntax_arena.v("t");
    let q = quotient_of(syntax_arena);
    let proj_a = project_of(syntax_arena, a);
    let proj_b = project_of(syntax_arena, b);
    let pz2 = syntax_arena.app(p_fn, z2);
    let boxed_pz2 = syntax_arena.boxed(pz2);
    let boxed_family = syntax_arena.lam("z2", q, boxed_pz2);
    let pz3 = syntax_arena.app(p_fn, z3);
    let boxed_pz3 = syntax_arena.boxed(pz3);
    let box_prop_z3 = syntax_arena.scheme_at(QUOTIENT_BOX_PROP, [Level::Parameter(2)]);
    let box_prop_app = syntax_arena.apps(box_prop_z3, [pz3]);
    let prop_is_set = syntax_arena.scheme_at(QUOTIENT_PROP_IS_SET, [Level::Parameter(2)]);
    let sets_body = syntax_arena.apps(prop_is_set, [boxed_pz3, box_prop_app]);
    let sets = syntax_arena.lam("z3", q, sets_body);
    let p_proj_a = syntax_arena.app(p_fn, proj_a);
    let d_a = syntax_arena.app(d_fn, a);
    let intro_a = syntax_arena.box_intro(p_proj_a, d_a);
    let case = syntax_arena.lam("a", a_ty, intro_a);
    let p_proj_b = syntax_arena.app(p_fn, proj_b);
    let case_a = syntax_arena.app(case, a);
    let case_b = syntax_arena.app(case, b);
    let transport = motive_scheme(syntax_arena, QUOTIENT_TRANSPORT);
    let transported = syntax_arena.apps(transport, [a_ty, r_rel, boxed_family, a, b, r, case_a]);
    let box_prop_coh = syntax_arena.scheme_at(QUOTIENT_BOX_PROP, [Level::Parameter(2)]);
    let coherence_body = syntax_arena.apps(box_prop_coh, [p_proj_b, transported, case_b]);
    let coherence = related_lams(syntax_arena, coherence_body);
    let elim = motive_scheme(syntax_arena, QUOTIENT_ELIM);
    let section = syntax_arena.apps(elim, [a_ty, r_rel, boxed_family, sets, case, coherence, z]);
    let pz = syntax_arena.app(p_fn, z);
    let boxed_pz = syntax_arena.boxed(pz);
    let unbox_motive = syntax_arena.lam("_", boxed_pz, pz);
    let unbox_body = syntax_arena.lam("t", pz, t);
    let unboxed = syntax_arena.box_elim(unbox_motive, unbox_body, section);
    let s2 = syntax_arena.strict(2);
    let p_ty = syntax_arena.pi("_", q, s2);
    let d_ty = syntax_arena.pi("a", a_ty, p_proj_a);
    let binders = described(syntax_arena, &[("P", p_ty), ("d", d_ty), ("z", q)]);
    syntax_arena.theorem(arena, 3, &binders, pz, unboxed)
}

fn coverage_declaration(arena: &mut TermArena, s: &mut SyntaxArena) -> Declaration {
    s.clear();
    let a_ty = s.v("A");
    let r_rel = s.v("R");
    let a = s.v("a");
    let a2 = s.v("a2");
    let z = s.v("z");
    let z2 = s.v("z2");
    let q = quotient_of(s);
    let proj_a = project_of(s, a);
    let proj_a2 = project_of(s, a2);
    let covered = |s: &mut SyntaxArena, anchor: Syntax| {
        let eq = s.id(q, proj_a2, anchor);
        let witness = s.sigma("a2", a_ty, eq);
        s.squash(witness)
    };
    let eq_a2_a = s.id(q, proj_a2, proj_a);
    let witness_a = s.sigma("a2", a_ty, eq_a2_a);
    let refl_a = s.refl(q, proj_a);
    let pair_a = s.pair(a, refl_a);
    let intro_a = s.squash_intro(witness_a, pair_a);
    let case = s.lam("a", a_ty, intro_a);
    let covered_z2 = covered(s, z2);
    let motive = s.lam("z2", q, covered_z2);
    let ind_prop = s.scheme_at(
        QUOTIENT_IND_PROP,
        [Level::Parameter(0), Level::Parameter(1), carrier_level()],
    );
    let body = s.apps(ind_prop, [a_ty, r_rel, motive, case, z]);
    let binders = described(s, &[("z", q)]);
    let statement = covered(s, z);
    s.theorem(arena, 2, &binders, statement, body)
}

fn unique_declaration(arena: &mut TermArena, s: &mut SyntaxArena) -> Declaration {
    s.clear();
    let a_ty = s.v("A");
    let r_rel = s.v("R");
    let p_fn = s.v("P");
    let sets_v = s.v("sets");
    let s1 = s.v("s1");
    let s2 = s.v("s2");
    let h_fn = s.v("h");
    let a = s.v("a");
    let b = s.v("b");
    let r = s.v("r");
    let z = s.v("z");
    let z2 = s.v("z2");
    let z3 = s.v("z3");
    let q = quotient_of(s);
    let proj_a = project_of(s, a);
    let proj_b = project_of(s, b);
    let agree = |s: &mut SyntaxArena, at: Syntax| {
        let p_at = s.app(p_fn, at);
        let s1_at = s.app(s1, at);
        let s2_at = s.app(s2, at);
        s.id(p_at, s1_at, s2_at)
    };
    let agree_z2 = agree(s, z2);
    let identity_family = s.lam("z2", q, agree_z2);
    let agree_z3 = agree(s, z3);
    let s1_z3 = s.app(s1, z3);
    let s2_z3 = s.app(s2, z3);
    let sets_z3 = s.apps(sets_v, [z3, s1_z3, s2_z3]);
    let prop_is_set = s.scheme_at(QUOTIENT_PROP_IS_SET, [Level::Parameter(2)]);
    let sets_body = s.apps(prop_is_set, [agree_z3, sets_z3]);
    let sets = s.lam("z3", q, sets_body);
    let s1_proj_b = s.app(s1, proj_b);
    let s2_proj_b = s.app(s2, proj_b);
    let h_a = s.app(h_fn, a);
    let h_b = s.app(h_fn, b);
    let transport = motive_scheme(s, QUOTIENT_TRANSPORT);
    let transported = s.apps(transport, [a_ty, r_rel, identity_family, a, b, r, h_a]);
    let coherence_body = s.apps(sets_v, [proj_b, s1_proj_b, s2_proj_b, transported, h_b]);
    let coherence = related_lams(s, coherence_body);
    let pz = s.app(p_fn, z);
    let section_type = s.pi("z", q, pz);
    let m_ty = motive_type(s);
    let set_pz = is_set(s, Level::Parameter(2), pz);
    let sets_type = s.pi("z", q, set_pz);
    let agree_proj_a = agree(s, proj_a);
    let h_ty = s.pi("a", a_ty, agree_proj_a);
    let binders = described(
        s,
        &[
            ("P", m_ty),
            ("sets", sets_type),
            ("s1", section_type),
            ("s2", section_type),
            ("h", h_ty),
            ("z", q),
        ],
    );
    let elim = motive_scheme(s, QUOTIENT_ELIM);
    let body = s.apps(
        elim,
        [a_ty, r_rel, identity_family, sets, h_fn, coherence, z],
    );
    let statement = agree(s, z);
    s.theorem(arena, 3, &binders, statement, body)
}

pub fn quotient_scheme(arena: &mut TermArena) -> Vec<Declaration> {
    let mut dsl = SyntaxArena::new();
    vec![
        is_set_declaration(arena, &mut dsl),
        quotient_declaration(arena, &mut dsl),
        project_declaration(arena, &mut dsl),
        set_quotient_declaration(arena, &mut dsl),
        sound_declaration(arena, &mut dsl),
        effective_declaration(arena, &mut dsl),
        transport_declaration(arena, &mut dsl),
        elim_declaration(arena, &mut dsl),
        beta_declaration(arena, &mut dsl),
        id_trans_declaration(arena, &mut dsl),
        transport_const_declaration(arena, &mut dsl),
        lift_declaration(arena, &mut dsl),
        id_sym_declaration(arena, &mut dsl),
        id_cancel_declaration(arena, &mut dsl),
        prop_is_set_declaration(arena, &mut dsl),
        box_prop_declaration(arena, &mut dsl),
        ind_prop_declaration(arena, &mut dsl),
        coverage_declaration(arena, &mut dsl),
        unique_declaration(arena, &mut dsl),
        lift_beta_declaration(arena, &mut dsl),
    ]
}
