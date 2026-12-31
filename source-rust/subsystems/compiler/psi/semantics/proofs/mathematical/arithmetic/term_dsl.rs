// Declarative zero-closure term and theorem DSL over `Builder`.
//
// Every form compiles directly to flat `Builder` operations (`enter_binder` /
// `finish_*` / `app1` / `app2` / `app_decl` / `id` / `trans` / `cong` / ...)
// with zero closure monomorphization, zero intermediate syntax trees, and
// bit-for-bit identical `TermArena` kernel declarations.

/// Converts a DSL binder token (`name`, `_`, or `"name'"`) into its `&'static str` binder label.
macro_rules! binder_name {
    (_) => {
        "_"
    };
    ($name:ident) => {
        stringify!($name)
    };
    ($name:literal) => {
        $name
    };
}

/// Constructs a `TermHandle` using declarative named-binder syntax over a `&Builder`.
macro_rules! kernel_term {
    ($builder:expr, (var $name:tt)) => {
        $builder.var(binder_name!($name))
    };
    ($builder:expr, (decl $head:ident $(. $field:ident)*)) => {
        $builder.c0($head $(. $field)*)
    };
    ($builder:expr, (decl_level $head:ident $(. $field:ident)*, $level:expr $(,)?)) => {
        $builder.c_level($head $(. $field)*, $level)
    };
    ($builder:expr, (call $head:ident $(. $field:ident)*, $argument:tt $(,)?)) => {
        $builder.app1($head $(. $field)*, kernel_term!($builder, $argument))
    };
    ($builder:expr, (call $head:ident $(. $field:ident)*, $first:tt, $second:tt $(,)?)) => {
        $builder.app2(
            $head $(. $field)*,
            kernel_term!($builder, $first),
            kernel_term!($builder, $second),
        )
    };
    ($builder:expr, (call $head:ident $(. $field:ident)*, $($argument:tt),+ $(,)?)) => {
        $builder.app_decl($head $(. $field)*, &[$(kernel_term!($builder, $argument)),+])
    };
    ($builder:expr, (apply $head:tt, $($argument:tt),+ $(,)?)) => {
        $builder.apps(
            kernel_term!($builder, $head),
            &[$(kernel_term!($builder, $argument)),+],
        )
    };
    ($builder:expr, (pi [$($name:tt : $domain:tt),+ $(,)?] $body:tt)) => {{
        let binder_domains = [
            $({
                let domain_term = kernel_term!($builder, $domain);
                $builder.enter_binder(binder_name!($name));
                domain_term
            }),+
        ];
        let mut codomain_term = kernel_term!($builder, $body);
        for domain_term in binder_domains.into_iter().rev() {
            codomain_term = $builder.finish_pi(domain_term, codomain_term);
        }
        codomain_term
    }};
    ($builder:expr, (lam [$($name:tt : $domain:tt),+ $(,)?] $body:tt)) => {{
        let binder_domains = [
            $({
                let domain_term = kernel_term!($builder, $domain);
                $builder.enter_binder(binder_name!($name));
                domain_term
            }),+
        ];
        let mut body_term = kernel_term!($builder, $body);
        for domain_term in binder_domains.into_iter().rev() {
            body_term = $builder.finish_lambda(domain_term, body_term);
        }
        body_term
    }};
    ($builder:expr, (sigma [$($name:tt : $domain:tt),+ $(,)?] $body:tt)) => {{
        let binder_domains = [
            $({
                let domain_term = kernel_term!($builder, $domain);
                $builder.enter_binder(binder_name!($name));
                domain_term
            }),+
        ];
        let mut codomain_term = kernel_term!($builder, $body);
        for domain_term in binder_domains.into_iter().rev() {
            codomain_term = $builder.finish_sigma(domain_term, codomain_term);
        }
        codomain_term
    }};
    ($builder:expr, (arrow $domain:tt, $codomain:tt $(,)?)) => {
        $builder.arrow(
            kernel_term!($builder, $domain),
            kernel_term!($builder, $codomain),
        )
    };
    ($builder:expr, (arrow $first_domain:tt, $($rest:tt),+ $(,)?)) => {
        $builder.arrow(
            kernel_term!($builder, $first_domain),
            kernel_term!($builder, (arrow $($rest),+)),
        )
    };
    ($builder:expr, (id $type_term:tt, $left:tt, $right:tt $(,)?)) => {
        $builder.id(
            kernel_term!($builder, $type_term),
            kernel_term!($builder, $left),
            kernel_term!($builder, $right),
        )
    };
    ($builder:expr, (refl $type_term:tt, $value:tt $(,)?)) => {
        $builder.refl(
            kernel_term!($builder, $type_term),
            kernel_term!($builder, $value),
        )
    };
    ($builder:expr, (sym $type_term:tt, $left:tt, $right:tt, $equality:tt $(,)?)) => {
        $builder.sym(
            kernel_term!($builder, $type_term),
            kernel_term!($builder, $left),
            kernel_term!($builder, $right),
            kernel_term!($builder, $equality),
        )
    };
    ($builder:expr, (trans $type_term:tt, $first:tt, $second:tt, $third:tt, $eq_ab:tt, $eq_bc:tt $(,)?)) => {
        $builder.trans(
            kernel_term!($builder, $type_term),
            kernel_term!($builder, $first),
            kernel_term!($builder, $second),
            kernel_term!($builder, $third),
            kernel_term!($builder, $eq_ab),
            kernel_term!($builder, $eq_bc),
        )
    };
    ($builder:expr, (trans_chain $type_term:tt, $start:tt, $([$next:tt, $step:tt]),+ $(,)?)) => {
        $builder.trans_chain(
            kernel_term!($builder, $type_term),
            kernel_term!($builder, $start),
            &[$((kernel_term!($builder, $next), kernel_term!($builder, $step))),+],
        )
    };
    ($builder:expr, (cong $arg_type:tt, $res_type:tt, $function:tt, $from:tt, $to:tt, $equality:tt $(,)?)) => {
        $builder.cong(
            kernel_term!($builder, $arg_type),
            kernel_term!($builder, $res_type),
            kernel_term!($builder, $function),
            kernel_term!($builder, $from),
            kernel_term!($builder, $to),
            kernel_term!($builder, $equality),
        )
    };
    ($builder:expr, (transport $type_term:tt, $predicate:tt, $from:tt, $to:tt, $equality:tt, $value:tt $(,)?)) => {
        $builder.transport(
            kernel_term!($builder, $type_term),
            kernel_term!($builder, $predicate),
            kernel_term!($builder, $from),
            kernel_term!($builder, $to),
            kernel_term!($builder, $equality),
            kernel_term!($builder, $value),
        )
    };
    ($builder:expr, (id_eliminate $motive:tt, $base:tt, $endpoint:tt, $proof:tt $(,)?)) => {
        $builder.id_eliminate(
            kernel_term!($builder, $motive),
            kernel_term!($builder, $base),
            kernel_term!($builder, $endpoint),
            kernel_term!($builder, $proof),
        )
    };
    ($builder:expr, (pair $first:tt, $second:tt $(,)?)) => {
        $builder.pair(
            kernel_term!($builder, $first),
            kernel_term!($builder, $second),
        )
    };
    ($builder:expr, (fst $pair:tt $(,)?)) => {
        $builder.fst(kernel_term!($builder, $pair))
    };
    ($builder:expr, (snd $pair:tt $(,)?)) => {
        $builder.snd(kernel_term!($builder, $pair))
    };
    ($builder:expr, (ascribe $type_term:tt, $term:tt $(,)?)) => {
        $builder.ascribe(
            kernel_term!($builder, $type_term),
            kernel_term!($builder, $term),
        )
    };
    ($builder:expr, (two)) => {
        $builder.two()
    };
    ($builder:expr, (two_zero)) => {
        $builder.two_zero()
    };
    ($builder:expr, (two_one)) => {
        $builder.two_one()
    };
    ($builder:expr, (case_two $motive:tt, $zero_branch:tt, $one_branch:tt, $scrutinee:tt $(,)?)) => {
        $builder.case_two(
            kernel_term!($builder, $motive),
            kernel_term!($builder, $zero_branch),
            kernel_term!($builder, $one_branch),
            kernel_term!($builder, $scrutinee),
        )
    };
    ($builder:expr, (two_disc $left_is_one:expr, $goal:tt, $equality:tt $(,)?)) => {
        $builder.two_disc(
            $left_is_one,
            kernel_term!($builder, $goal),
            kernel_term!($builder, $equality),
        )
    };
    ($builder:expr, (empty)) => {
        $builder.empty()
    };
    ($builder:expr, (empty_eliminate $type_term:tt, $scrutinee:tt $(,)?)) => {
        $builder.empty_eliminate(
            kernel_term!($builder, $type_term),
            kernel_term!($builder, $scrutinee),
        )
    };
    ($builder:expr, (boxed $type_term:tt $(,)?)) => {
        $builder.boxed(kernel_term!($builder, $type_term))
    };
    ($builder:expr, (box_eliminate $motive:tt, $body:tt, $scrutinee:tt $(,)?)) => {
        $builder.box_eliminate(
            kernel_term!($builder, $motive),
            kernel_term!($builder, $body),
            kernel_term!($builder, $scrutinee),
        )
    };
    ($builder:expr, (type_sort $level:expr $(,)?)) => {
        $builder.type_n($level)
    };
    ($builder:expr, (tagged_sum $zero_branch:tt, $one_branch:tt $(,)?)) => {
        $builder.tagged_sum(
            kernel_term!($builder, $zero_branch),
            kernel_term!($builder, $one_branch),
        )
    };
    ($builder:expr, (shift $term:tt, $cutoff:expr, $amount:expr $(,)?)) => {
        $builder.shift(kernel_term!($builder, $term), $cutoff, $amount)
    };
    ($builder:expr, (expr $rust_expr:expr)) => {
        $rust_expr
    };
    // Match 4 let-bindings at a time to keep macro recursion depth tiny on long proof blocks.
    ($builder:expr, {
        let $l1:ident = $r1:tt;
        let $l2:ident = $r2:tt;
        let $l3:ident = $r3:tt;
        let $l4:ident = $r4:tt;
        $($rest:tt)+
    }) => {{
        let $l1 = kernel_term!($builder, $r1);
        let $l2 = kernel_term!($builder, $r2);
        let $l3 = kernel_term!($builder, $r3);
        let $l4 = kernel_term!($builder, $r4);
        kernel_term!($builder, { $($rest)+ })
    }};
    ($builder:expr, { let _ = $rhs:tt; $($rest:tt)+ }) => {{
        let _ = kernel_term!($builder, $rhs);
        kernel_term!($builder, { $($rest)+ })
    }};
    ($builder:expr, { let $local:ident = $rhs:tt; $($rest:tt)+ }) => {{
        let $local = kernel_term!($builder, $rhs);
        kernel_term!($builder, { $($rest)+ })
    }};
    ($builder:expr, { $body:tt }) => {
        kernel_term!($builder, $body)
    };
    ($builder:expr, $local:ident) => {
        $local
    };
}

/// Emits a closed kernel definition whose outermost Pi and Lambda binders coincide,
/// building each shared binder domain once and wrapping type and body together.
macro_rules! define_theorem {
    (
        $arena:expr,
        $declarations:expr,
        |$builder:ident|
        $(let $local:ident = $rhs:tt;)*
        [$($name:tt : $domain:tt),+ $(,)?]
        => $goal:tt
        := $body:tt
    ) => {{
        let (theorem_type, theorem_body) = {
            let $builder = &Builder::new($arena);
            $(let $local = kernel_term!($builder, $rhs);)*
            let binder_domains = [
                $({
                    let domain_term = kernel_term!($builder, $domain);
                    $builder.enter_binder(binder_name!($name));
                    domain_term
                }),+
            ];
            let mut theorem_type = kernel_term!($builder, $goal);
            let mut theorem_body = kernel_term!($builder, $body);
            for domain_term in binder_domains.into_iter().rev() {
                (theorem_type, theorem_body) =
                    $builder.finish_pi_and_lambda(domain_term, theorem_type, theorem_body);
            }
            $builder.assert_empty_scope();
            (theorem_type, theorem_body)
        };
        push_checked_definition($declarations, theorem_type, theorem_body)
    }};
    (
        $arena:expr,
        $declarations:expr,
        $(let $local:ident = $rhs:tt;)*
        [$($name:tt : $domain:tt),+ $(,)?]
        => $goal:tt
        := $body:tt
    ) => {
        define_theorem!(
            $arena,
            $declarations,
            |builder|
            $(let $local = $rhs;)*
            [$($name : $domain),+]
            => $goal
            := $body
        )
    };
}

/// Emits a closed kernel definition with explicit type and body DSL terms.
macro_rules! define_term {
    (@inner $builder:ident, let $l1:ident = $r1:tt; let $l2:ident = $r2:tt; let $l3:ident = $r3:tt; let $l4:ident = $r4:tt; $($rest:tt)+) => {{
        let $l1 = kernel_term!($builder, $r1);
        let $l2 = kernel_term!($builder, $r2);
        let $l3 = kernel_term!($builder, $r3);
        let $l4 = kernel_term!($builder, $r4);
        define_term!(@inner $builder, $($rest)+)
    }};
    (@inner $builder:ident, let $local:ident = $rhs:tt; $($rest:tt)+) => {{
        let $local = kernel_term!($builder, $rhs);
        define_term!(@inner $builder, $($rest)+)
    }};
    (@inner $builder:ident, $type_term:tt := $body:tt) => {{
        let definition_type = kernel_term!($builder, $type_term);
        $builder.assert_empty_scope();
        let definition_body = kernel_term!($builder, $body);
        $builder.assert_empty_scope();
        (definition_type, definition_body)
    }};
    (
        $arena:expr,
        $declarations:expr,
        |$builder:ident|
        $($rest:tt)+
    ) => {{
        let (definition_type, definition_body) = {
            let $builder = &Builder::new($arena);
            define_term!(@inner $builder, $($rest)+)
        };
        push_checked_definition($declarations, definition_type, definition_body)
    }};
    (
        $arena:expr,
        $declarations:expr,
        $($rest:tt)+
    ) => {
        define_term!($arena, $declarations, |builder| $($rest)+)
    };
}
