// End-to-end tests for Track #19 Wave 19D (`PSIMEX\0\0` named mathematical
// exports): emitting saved `.psi` artifacts via `omega --emit-psi` (both with
// and without `--omit-proof-certificates`) and independently verifying them in
// a fresh `mathematical_kernel` context via `verify_named_mathematical_exports_from_bytes`.

use super::program::observations::project;
use mathematical_kernel::{Budget, Level, Sort, Term, TermArena, TermHandle};
use std::fs;
use terminal_codec::{
    CanonicalTerminalArtifact, EncodedPsiSections, ExpectedMathematicalExport,
    ExpectedMathematicalStatement, NamedMathematicalAssumptionIdentity,
    NamedMathematicalExportVerificationError, PsiLoadLimits,
    SavedNamedMathematicalExportsVerificationError, encode_named_mathematical_exports,
    verify_named_mathematical_exports, verify_named_mathematical_exports_from_bytes,
};

/// Builds the independent receiver's expected kernel type for Cantor's diagonal
/// theorem:
///   `∀(u: Level)(A: Type u)(family: A -> A -> Strict 0)(witness: A)`
///   `  (forward: family witness witness -> (family witness witness -> Empty))`
///   `  (backward: (family witness witness -> Empty) -> family witness witness)`
///   `  . Empty`
///
/// Notice this statement never mentions the package's private `neg` helper; the
/// fresh kernel must prove convertibility by delta-unfolding `neg` in the
/// artifact's checked signature.
fn expected_cantor_diagonal_statement() -> ExpectedMathematicalStatement {
    let mut arena = TermArena::new();
    let type_u = arena.insert(Term::Sort(Sort::Type(Level::Parameter(0))));
    let strict0 = arena.insert(Term::Sort(Sort::Strict(Level::Constant(0))));
    let empty = arena.insert(Term::Empty);
    let var0 = arena.insert(Term::Variable(0));
    let var1 = arena.insert(Term::Variable(1));
    let var2 = arena.insert(Term::Variable(2));
    let var3 = arena.insert(Term::Variable(3));

    // Under `[A]`: `A -> (A -> Strict 0)`
    let inner_family = arena.insert(Term::Pi {
        domain: var1,
        codomain: strict0,
    });
    let family_ty = arena.insert(Term::Pi {
        domain: var0,
        codomain: inner_family,
    });

    // Under `[A, family, witness]`: `p0 = family(witness)(witness)`
    let fw0 = arena.insert(Term::Apply {
        function: var1,
        argument: var0,
    });
    let p0 = arena.insert(Term::Apply {
        function: fw0,
        argument: var0,
    });

    // Under `[A, family, witness, _]`: `p1 = family(witness)(witness)` shifted by 1
    let fw1 = arena.insert(Term::Apply {
        function: var2,
        argument: var1,
    });
    let p1 = arena.insert(Term::Apply {
        function: fw1,
        argument: var1,
    });

    // Under `[A, family, witness, forward, _]`: `p2 = family(witness)(witness)` shifted by 2
    let fw2 = arena.insert(Term::Apply {
        function: var3,
        argument: var2,
    });
    let p2 = arena.insert(Term::Apply {
        function: fw2,
        argument: var2,
    });

    // `neg(p1) = p1 -> Empty` (under depth 4)
    let neg_p1 = arena.insert(Term::Pi {
        domain: p1,
        codomain: empty,
    });
    // `forward_ty = p0 -> (p1 -> Empty)` (under depth 3)
    let forward_ty = arena.insert(Term::Pi {
        domain: p0,
        codomain: neg_p1,
    });
    // `backward_ty = (p1 -> Empty) -> p2` (under depth 4)
    let backward_ty = arena.insert(Term::Pi {
        domain: neg_p1,
        codomain: p2,
    });

    let after_backward = arena.insert(Term::Pi {
        domain: backward_ty,
        codomain: empty,
    });
    let after_forward = arena.insert(Term::Pi {
        domain: forward_ty,
        codomain: after_backward,
    });
    let after_witness = arena.insert(Term::Pi {
        domain: var1,
        codomain: after_forward,
    });
    let after_family = arena.insert(Term::Pi {
        domain: family_ty,
        codomain: after_witness,
    });
    let full = arena.insert(Term::Pi {
        domain: type_u,
        codomain: after_family,
    });

    ExpectedMathematicalStatement::Term { arena, ty: full }
}

/// Builds `∀(u: Level)(A: Type u). A -> A`.
fn expected_poly_identity_statement() -> ExpectedMathematicalStatement {
    let mut arena = TermArena::new();
    let type_u = arena.insert(Term::Sort(Sort::Type(Level::Parameter(0))));
    let var0 = arena.insert(Term::Variable(0));
    let var1 = arena.insert(Term::Variable(1));
    let a_to_a = arena.insert(Term::Pi {
        domain: var0,
        codomain: var1,
    });
    let full = arena.insert(Term::Pi {
        domain: type_u,
        codomain: a_to_a,
    });
    ExpectedMathematicalStatement::Term { arena, ty: full }
}

/// Builds `∀(u: Level)(A: Type u). A -> A -> A` (a different statement for negative twins).
fn expected_poly_binary_statement() -> ExpectedMathematicalStatement {
    let mut arena = TermArena::new();
    let type_u = arena.insert(Term::Sort(Sort::Type(Level::Parameter(0))));
    let var0 = arena.insert(Term::Variable(0));
    let var1 = arena.insert(Term::Variable(1));
    let var2 = arena.insert(Term::Variable(2));
    let inner = arena.insert(Term::Pi {
        domain: var1,
        codomain: var2,
    });
    let mid = arena.insert(Term::Pi {
        domain: var0,
        codomain: inner,
    });
    let full = arena.insert(Term::Pi {
        domain: type_u,
        codomain: mid,
    });
    ExpectedMathematicalStatement::Term { arena, ty: full }
}

/// Builds `Squash Two -> Two` or `Two -> Two` or `Two -> Squash Two -> Two`.
fn expected_two_to_two() -> ExpectedMathematicalStatement {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let ty = arena.insert(Term::Pi {
        domain: two,
        codomain: two,
    });
    ExpectedMathematicalStatement::Term { arena, ty }
}

fn expected_squash_two_to_two() -> ExpectedMathematicalStatement {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let squash = arena.insert(Term::Squash { ty: two });
    let ty = arena.insert(Term::Pi {
        domain: squash,
        codomain: two,
    });
    ExpectedMathematicalStatement::Term { arena, ty }
}

fn expected_two_squash_two_to_two() -> ExpectedMathematicalStatement {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let squash = arena.insert(Term::Squash { ty: two });
    let inner = arena.insert(Term::Pi {
        domain: squash,
        codomain: two,
    });
    let ty = arena.insert(Term::Pi {
        domain: two,
        codomain: inner,
    });
    ExpectedMathematicalStatement::Term { arena, ty }
}

fn expected_stmt_only_choice(choose_decl: u32) -> ExpectedMathematicalStatement {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let squash = arena.insert(Term::Squash { ty: two });
    let var0 = arena.insert(Term::Variable(0));
    let var1 = arena.insert(Term::Variable(1));
    let choose = arena.insert(Term::Constant {
        declaration: choose_decl,
        levels: Vec::new(),
    });
    let choose_p0 = arena.insert(Term::Apply {
        function: choose,
        argument: var0,
    });
    let choose_p1 = arena.insert(Term::Apply {
        function: choose,
        argument: var1,
    });
    let id0 = arena.insert(Term::Id {
        ty: two,
        left: choose_p0,
        right: choose_p0,
    });
    let id1 = arena.insert(Term::Id {
        ty: two,
        left: choose_p1,
        right: choose_p1,
    });
    let inner = arena.insert(Term::Pi {
        domain: id0,
        codomain: id1,
    });
    let ty: TermHandle = arena.insert(Term::Pi {
        domain: squash,
        codomain: inner,
    });
    ExpectedMathematicalStatement::Term { arena, ty }
}

#[test]
fn cantor_diagonal_math_only_package_emits_and_verifies_in_fresh_kernel() {
    const CANTOR_BUILD: &str = r#"use cantor.omg as cantor;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "cantor" };
    Build::export_mathematics::<|cantor|::diagonal>(builder);
}
"#;
    const CANTOR_SOURCE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

let neg(prop: |proof|::Strict<0>): |proof|::Strict<0> =
    (witness: prop) -> |proof|::Empty;

let absurd_from_self(
    prop: |proof|::Strict<0>,
    forward: prop -> neg(prop),
    proof_of_p: prop
): |proof|::Empty =
    forward(proof_of_p)(proof_of_p);

public let diagonal<u: |proof|::Level, A: |proof|::Type<u>>(
    family: A -> (A -> |proof|::Strict<0>),
    witness: A,
    forward: family(witness)(witness) -> neg(family(witness)(witness)),
    backward: neg(family(witness)(witness)) -> family(witness)(witness)
): |proof|::Empty =
    absurd_from_self(
        family(witness)(witness),
        forward,
        backward(absurd_from_self(family(witness)(witness), forward))
    );
"#;

    let scratch = project::stage(
        "cantor-math-exports",
        &[("build.omg", CANTOR_BUILD), ("cantor.omg", CANTOR_SOURCE)],
    );
    let dir = scratch.path();

    // 1. Emit with default proof ledger (Section 6 present) and verify.
    let emit_full = project::omega(dir, &["--emit-psi", "cantor_full.psi", "build.omg"]);
    assert!(
        emit_full.status.success(),
        "cantor --emit-psi failed: stdout={} stderr={}",
        String::from_utf8_lossy(&emit_full.stdout),
        String::from_utf8_lossy(&emit_full.stderr),
    );
    let full_bytes = fs::read(dir.join("cantor_full.psi")).unwrap();

    // 2. Emit with `--omit-proof-certificates` (Section 6 stripped) and verify.
    let emit_stripped = project::omega(
        dir,
        &[
            "--emit-psi",
            "cantor_stripped.psi",
            "--omit-proof-certificates",
            "build.omg",
        ],
    );
    assert!(
        emit_stripped.status.success(),
        "cantor --emit-psi --omit-proof-certificates failed: stdout={} stderr={}",
        String::from_utf8_lossy(&emit_stripped.stdout),
        String::from_utf8_lossy(&emit_stripped.stderr),
    );
    let stripped_bytes = fs::read(dir.join("cantor_stripped.psi")).unwrap();
    let stripped_sections =
        EncodedPsiSections::parse(&stripped_bytes, PsiLoadLimits::default()).unwrap();
    assert!(stripped_sections.ledger().is_empty());
    assert!(stripped_sections.named_mathematical_exports().is_some());

    // Inspect the root identity metadata once so the independent receiver
    // supplies the exact `(package_identity, module_path, canonical_name)`.
    let decoded_artifact = CanonicalTerminalArtifact::from_bytes(&stripped_bytes).unwrap();
    assert!(decoded_artifact.semantic_module().machines.is_empty());
    assert!(decoded_artifact.semantic_module().entry.is_none());
    let exports = decoded_artifact
        .named_mathematical_exports()
        .expect("PSIMEX section must be present");
    assert_eq!(exports.roots.len(), 1);
    let root_meta = &exports.roots[0];
    assert_eq!(root_meta.canonical_name.as_ref(), "diagonal");
    // Private helpers `neg` and `absurd_from_self` are disclosed in the shared
    // signature without becoming selectable roots.
    assert!(
        exports.declarations.len() >= 3,
        "expected private helpers + diagonal in shared signature, got {}",
        exports.declarations.len()
    );

    let make_expected = || {
        vec![ExpectedMathematicalExport {
            package_identity: root_meta.package_identity,
            module_path: root_meta.module_path.clone(),
            canonical_name: Box::from("diagonal"),
            expected_level_arity: 1,
            expected_statement: expected_cantor_diagonal_statement(),
            allowed_assumptions: Box::new([]),
        }]
    };

    // Independent fresh-kernel verification MUST succeed BOTH with and without
    // Section 6 `PSIALN\0\0`, yielding identical manifests and verified roots.
    let (full_manifest, full_verified) = verify_named_mathematical_exports_from_bytes(
        &full_bytes,
        PsiLoadLimits::default(),
        &make_expected(),
        &mut Budget::default(),
    )
    .expect("fresh-kernel verification with proof ledger must succeed");

    let (stripped_manifest, stripped_verified) = verify_named_mathematical_exports_from_bytes(
        &stripped_bytes,
        PsiLoadLimits::default(),
        &make_expected(),
        &mut Budget::default(),
    )
    .expect("fresh-kernel verification without proof ledger must succeed");

    assert_eq!(full_manifest, stripped_manifest);
    assert_eq!(full_verified, stripped_verified);
    assert_eq!(full_verified.roots.len(), 1);
    assert!(full_verified.roots[0].assumptions.is_empty());

    // Negative twin 1: tampered byte in saved `.psi` fails closed.
    let mut tampered = stripped_bytes.clone();
    let flip_index = tampered.len() - 1;
    tampered[flip_index] ^= 0x01;
    let tampered_err = verify_named_mathematical_exports_from_bytes(
        &tampered,
        PsiLoadLimits::default(),
        &make_expected(),
        &mut Budget::default(),
    )
    .expect_err("tampered saved .psi bytes must fail closed");
    assert!(
        matches!(
            tampered_err,
            SavedNamedMathematicalExportsVerificationError::Envelope(_)
        ),
        "{tampered_err:?}"
    );

    // Negative twin 2: wrong expected statement fails closed.
    let wrong_stmt_err = verify_named_mathematical_exports_from_bytes(
        &stripped_bytes,
        PsiLoadLimits::default(),
        &[ExpectedMathematicalExport {
            package_identity: root_meta.package_identity,
            module_path: root_meta.module_path.clone(),
            canonical_name: Box::from("diagonal"),
            expected_level_arity: 1,
            expected_statement: expected_poly_identity_statement(),
            allowed_assumptions: Box::new([]),
        }],
        &mut Budget::default(),
    )
    .expect_err("wrong expected statement must fail closed");
    assert!(
        matches!(
            wrong_stmt_err,
            SavedNamedMathematicalExportsVerificationError::Verification(
                NamedMathematicalExportVerificationError::StatementMismatch { .. }
            )
        ),
        "{wrong_stmt_err:?}"
    );

    // Negative twin 3: exhausted input byte limit (`--max-psi-input-bytes`) fails closed.
    let tight_limits = PsiLoadLimits {
        max_input_bytes: Some((stripped_bytes.len() - 1) as u64),
        ..PsiLoadLimits::default()
    };
    let input_limit_err = verify_named_mathematical_exports_from_bytes(
        &stripped_bytes,
        tight_limits,
        &make_expected(),
        &mut Budget::default(),
    )
    .expect_err("exceeding max_input_bytes must fail closed");
    assert!(
        matches!(
            input_limit_err,
            SavedNamedMathematicalExportsVerificationError::Envelope(_)
        ),
        "{input_limit_err:?}"
    );

    // Negative twin 4: exhausted `--max-psi-output-bytes` CLI flag fails closed.
    let output_limit_arg = (stripped_bytes.len() - 1).to_string();
    let emit_tiny = project::omega(
        dir,
        &[
            "--emit-psi",
            "cantor_tiny.psi",
            "--omit-proof-certificates",
            "--max-psi-output-bytes",
            &output_limit_arg,
            "build.omg",
        ],
    );
    assert!(
        !emit_tiny.status.success(),
        "exhausted --max-psi-output-bytes must fail closed"
    );
    assert!(!dir.join("cantor_tiny.psi").exists());

    // Negative twin 5: exhausted kernel `Budget` fails closed (zero steps cannot
    // delta-unfold `neg` during signature/statement checking).
    let budget_err = verify_named_mathematical_exports_from_bytes(
        &stripped_bytes,
        PsiLoadLimits::default(),
        &make_expected(),
        &mut Budget::new(0),
    )
    .expect_err("exhausted kernel budget must fail closed");
    assert!(
        matches!(
            budget_err,
            SavedNamedMathematicalExportsVerificationError::Verification(
                NamedMathematicalExportVerificationError::KernelSignature(_)
                    | NamedMathematicalExportVerificationError::KernelStatement { .. }
            )
        ),
        "{budget_err:?}"
    );
}

#[test]
fn distinct_roots_with_identical_type_imported_private_helper_and_excluded_defs() {
    const HELPER_BUILD: &str = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "helper_pkg" };
}
"#;
    const HELPER_SOURCE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

let private_imported_step<u: |proof|::Level, A: |proof|::Type<u>>(value: A): A = value;

public let imported_wrap<u: |proof|::Level, A: |proof|::Type<u>>(value: A): A =
    private_imported_step::<u, A>(value);

public let unrelated_imported<u: |proof|::Level, A: |proof|::Type<u>>(value: A): A = value;
"#;
    const MAIN_BUILD: &str = r#"use {omega}/build/dependency.omg;
use main_math.omg as math;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "main_pkg" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "helper_pkg" }));
    Build::export_mathematics::<|math|::left_id>(builder);
    Build::export_mathematics::<|math|::right_id>(builder);
}
"#;
    const MAIN_SOURCE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {helper_pkg}/helper.omg as helper;

public let left_id<u: |proof|::Level, A: |proof|::Type<u>>(value: A): A =
    |helper|::imported_wrap::<u, A>(value);

public let right_id<u: |proof|::Level, A: |proof|::Type<u>>(value: A): A =
    value;

public let unrelated_local<u: |proof|::Level, A: |proof|::Type<u>>(value: A): A = value;
"#;

    let scratch = project::stage(
        "math-exports-roots-and-helpers",
        &[
            ("helper_pkg/build.omg", HELPER_BUILD),
            ("helper_pkg/helper.omg", HELPER_SOURCE),
            ("build.omg", MAIN_BUILD),
            ("main_math.omg", MAIN_SOURCE),
        ],
    );
    let dir = scratch.path();

    let emit = project::omega(
        dir,
        &[
            "--emit-psi",
            "exports.psi",
            "--omit-proof-certificates",
            "build.omg",
        ],
    );
    assert!(
        emit.status.success(),
        "emit-psi failed: stdout={} stderr={}",
        String::from_utf8_lossy(&emit.stdout),
        String::from_utf8_lossy(&emit.stderr),
    );
    let bytes = fs::read(dir.join("exports.psi")).unwrap();
    let artifact = CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let exports = artifact
        .named_mathematical_exports()
        .expect("PSIMEX section must be present");

    // Exactly two selectable roots (`left_id` and `right_id`), even though both
    // have identical types and `left_id` pulls in `imported_wrap` + `private_imported_step`.
    assert_eq!(exports.roots.len(), 2);
    let names: Vec<&str> = exports
        .roots
        .iter()
        .map(|root| root.canonical_name.as_ref())
        .collect();
    assert_eq!(names, vec!["left_id", "right_id"]);
    // Shared signature contains `private_imported_step`, `imported_wrap`, `left_id`, `right_id`
    // (4 declarations) and excludes `unrelated_imported` and `unrelated_local`!
    assert_eq!(
        exports.declarations.len(),
        4,
        "unrelated defs must be excluded from shared signature"
    );

    let left_meta = &exports.roots[0];
    let right_meta = &exports.roots[1];
    assert_ne!(left_meta.declaration_index, right_meta.declaration_index);

    // Independently verify both identically-typed roots in a fresh kernel context.
    let (_, verified) = verify_named_mathematical_exports_from_bytes(
        &bytes,
        PsiLoadLimits::default(),
        &[
            ExpectedMathematicalExport {
                package_identity: left_meta.package_identity,
                module_path: left_meta.module_path.clone(),
                canonical_name: Box::from("left_id"),
                expected_level_arity: 1,
                expected_statement: expected_poly_identity_statement(),
                allowed_assumptions: Box::new([]),
            },
            ExpectedMathematicalExport {
                package_identity: right_meta.package_identity,
                module_path: right_meta.module_path.clone(),
                canonical_name: Box::from("right_id"),
                expected_level_arity: 1,
                expected_statement: expected_poly_identity_statement(),
                allowed_assumptions: Box::new([]),
            },
        ],
        &mut Budget::default(),
    )
    .expect("both identically-typed roots must verify independently");
    assert_eq!(verified.roots.len(), 2);

    // Negative twin: requesting an imported private helper or excluded unrelated
    // def as a root fails closed with `MissingRoot`.
    for absent_name in ["private_imported_step", "imported_wrap", "unrelated_local"] {
        let missing = verify_named_mathematical_exports_from_bytes(
            &bytes,
            PsiLoadLimits::default(),
            &[ExpectedMathematicalExport {
                package_identity: left_meta.package_identity,
                module_path: left_meta.module_path.clone(),
                canonical_name: Box::from(absent_name),
                expected_level_arity: 1,
                expected_statement: expected_poly_identity_statement(),
                allowed_assumptions: Box::new([]),
            }],
            &mut Budget::default(),
        )
        .expect_err("private helper or unrelated def must not be a selectable root");
        assert!(
            matches!(
                missing,
                SavedNamedMathematicalExportsVerificationError::Verification(
                    NamedMathematicalExportVerificationError::MissingRoot { .. }
                )
            ),
            "expected MissingRoot for {absent_name}, got {missing:?}"
        );
    }

    // Negative twin: wrong expected statement on `right_id` fails closed even
    // when `left_id` matches.
    let mismatch = verify_named_mathematical_exports_from_bytes(
        &bytes,
        PsiLoadLimits::default(),
        &[
            ExpectedMathematicalExport {
                package_identity: left_meta.package_identity,
                module_path: left_meta.module_path.clone(),
                canonical_name: Box::from("left_id"),
                expected_level_arity: 1,
                expected_statement: expected_poly_identity_statement(),
                allowed_assumptions: Box::new([]),
            },
            ExpectedMathematicalExport {
                package_identity: right_meta.package_identity,
                module_path: right_meta.module_path.clone(),
                canonical_name: Box::from("right_id"),
                expected_level_arity: 1,
                expected_statement: expected_poly_binary_statement(),
                allowed_assumptions: Box::new([]),
            },
        ],
        &mut Budget::default(),
    )
    .expect_err("mismatched statement on second root must fail closed");
    assert!(
        matches!(
            mismatch,
            SavedNamedMathematicalExportsVerificationError::Verification(
                NamedMathematicalExportVerificationError::StatementMismatch { .. }
            )
        ),
        "{mismatch:?}"
    );
}

#[test]
fn assumption_closures_recover_alias_stmt_only_normalized_away_and_enforce_per_root_grants() {
    const BUILD_SOURCE: &str = r#"use assumptions_case.omg as cases;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "assumptions_pkg" };
    Build::export_mathematics::<|cases|::pure_id>(builder);
    Build::export_mathematics::<|cases|::direct_a>(builder);
    Build::export_mathematics::<|cases|::alias_a>(builder);
    Build::export_mathematics::<|cases|::stmt_only_a>(builder);
    Build::export_mathematics::<|cases|::normalized_away_a>(builder);
    Build::export_mathematics::<|cases|::uses_b>(builder);
}
"#;
    const CASES_SOURCE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;

boundary let choose_a(present: |proof|::Squash<bool>): bool;
boundary let choose_b(present: |proof|::Squash<bool>): bool;

let helper_a(present: |proof|::Squash<bool>): bool = choose_a(present);

let first_of_two(first: bool, second: bool): bool = first;

public let pure_id(value: bool): bool = value;

public let direct_a(present: |proof|::Squash<bool>): bool = choose_a(present);

public let alias_a(present: |proof|::Squash<bool>): bool = helper_a(present);

public let stmt_only_a(
    present: |proof|::Squash<bool>,
    eq: |proof|::Identity::<bool>(choose_a(present), choose_a(present))
): |proof|::Identity::<bool>(choose_a(present), choose_a(present)) = eq;

public let normalized_away_a(
    witness: bool,
    present: |proof|::Squash<bool>
): bool = first_of_two(witness, choose_a(present));

public let uses_b(present: |proof|::Squash<bool>): bool = choose_b(present);
"#;

    let scratch = project::stage(
        "math-exports-assumptions",
        &[
            ("build.omg", BUILD_SOURCE),
            ("assumptions_case.omg", CASES_SOURCE),
        ],
    );
    let dir = scratch.path();

    let emit = project::omega(
        dir,
        &[
            "--emit-psi",
            "assumptions.psi",
            "--omit-proof-certificates",
            "build.omg",
        ],
    );
    assert!(
        emit.status.success(),
        "emit-psi failed: stdout={} stderr={}",
        String::from_utf8_lossy(&emit.stdout),
        String::from_utf8_lossy(&emit.stderr),
    );
    let bytes = fs::read(dir.join("assumptions.psi")).unwrap();
    let artifact = CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let exports = artifact
        .named_mathematical_exports()
        .expect("PSIMEX section must be present");

    assert_eq!(exports.roots.len(), 6);
    assert_eq!(exports.assumptions.len(), 2);

    let find_assumption = |name: &str| -> (u32, NamedMathematicalAssumptionIdentity) {
        let row = exports
            .assumptions
            .iter()
            .find(|row| match &row.identity {
                NamedMathematicalAssumptionIdentity::Declared { canonical_name, .. } => {
                    canonical_name.as_ref() == name
                }
                NamedMathematicalAssumptionIdentity::QuotientScheme(_) => false,
            })
            .unwrap_or_else(|| panic!("missing assumption {name}"));
        (row.declaration_index, row.identity.clone())
    };
    let (choose_a_decl, choose_a_id) = find_assumption("choose_a");
    let (_choose_b_decl, choose_b_id) = find_assumption("choose_b");

    let pkg = exports.roots[0].package_identity;
    let module_path = exports.roots[0].module_path.clone();

    // 1. Per-root independent grant: `pure_id` succeeds with NO grants even
    //    though `choose_a` and `choose_b` are used by other roots in the same
    //    artifact; `uses_b` succeeds when only `choose_b` is granted!
    let (_, verified_independent) = verify_named_mathematical_exports_from_bytes(
        &bytes,
        PsiLoadLimits::default(),
        &[
            ExpectedMathematicalExport {
                package_identity: pkg,
                module_path: module_path.clone(),
                canonical_name: Box::from("pure_id"),
                expected_level_arity: 0,
                expected_statement: expected_two_to_two(),
                allowed_assumptions: Box::new([]),
            },
            ExpectedMathematicalExport {
                package_identity: pkg,
                module_path: module_path.clone(),
                canonical_name: Box::from("uses_b"),
                expected_level_arity: 0,
                expected_statement: expected_squash_two_to_two(),
                allowed_assumptions: Box::new([choose_b_id.clone()]),
            },
        ],
        &mut Budget::default(),
    )
    .expect("independent roots must not require grants for unrelated assumptions");
    assert!(verified_independent.roots[0].assumptions.is_empty());
    assert_eq!(
        verified_independent.roots[1].assumptions.as_ref(),
        std::slice::from_ref(&choose_b_id)
    );

    // 2. Every `choose_a`-dependent root (direct, alias, statement-only,
    //    normalized-away) MUST be rejected when `choose_a` is not granted (even
    //    if `choose_b` is granted) and MUST be accepted when `choose_a` is granted.
    let choose_a_cases: [(&str, fn(u32) -> ExpectedMathematicalStatement); 4] = [
        ("direct_a", |_| expected_squash_two_to_two()),
        ("alias_a", |_| expected_squash_two_to_two()),
        ("stmt_only_a", expected_stmt_only_choice),
        ("normalized_away_a", |_| expected_two_squash_two_to_two()),
    ];
    for (name, build_statement) in choose_a_cases {
        let refused = verify_named_mathematical_exports_from_bytes(
            &bytes,
            PsiLoadLimits::default(),
            &[ExpectedMathematicalExport {
                package_identity: pkg,
                module_path: module_path.clone(),
                canonical_name: Box::from(name),
                expected_level_arity: 0,
                expected_statement: build_statement(choose_a_decl),
                allowed_assumptions: Box::new([choose_b_id.clone()]),
            }],
            &mut Budget::default(),
        )
        .expect_err("ungranted assumption must fail closed");
        assert!(
            matches!(
                refused,
                SavedNamedMathematicalExportsVerificationError::Verification(
                    NamedMathematicalExportVerificationError::UngrantedAssumptions { .. }
                )
            ),
            "expected UngrantedAssumptions for {name}, got {refused:?}"
        );

        let (_, admitted) = verify_named_mathematical_exports_from_bytes(
            &bytes,
            PsiLoadLimits::default(),
            &[ExpectedMathematicalExport {
                package_identity: pkg,
                module_path: module_path.clone(),
                canonical_name: Box::from(name),
                expected_level_arity: 0,
                expected_statement: build_statement(choose_a_decl),
                allowed_assumptions: Box::new([choose_a_id.clone()]),
            }],
            &mut Budget::default(),
        )
        .unwrap_or_else(|error| panic!("{name} must succeed when choose_a is granted: {error:?}"));
        assert_eq!(
            admitted.roots[0].assumptions.as_ref(),
            std::slice::from_ref(&choose_a_id),
            "{name} must record exact assumption choose_a"
        );
    }

    // 3. Negative twin: forged/stripped assumption table on `normalized_away_a`
    //    is caught by fresh-kernel closure recomputation even if the caller
    //    granted `choose_a`.
    let mut forged = exports.as_ref().clone();
    let target_root = forged
        .roots
        .iter_mut()
        .find(|root| root.canonical_name.as_ref() == "normalized_away_a")
        .unwrap();
    target_root.assumption_indices = Box::new([]);
    let forged_wire = encode_named_mathematical_exports(&forged).unwrap();
    let decoded_forged = terminal_codec::decode_named_mathematical_exports(&forged_wire).unwrap();
    let forged_err = verify_named_mathematical_exports(
        &decoded_forged,
        &[ExpectedMathematicalExport {
            package_identity: pkg,
            module_path,
            canonical_name: Box::from("normalized_away_a"),
            expected_level_arity: 0,
            expected_statement: expected_two_squash_two_to_two(),
            allowed_assumptions: Box::new([choose_a_id]),
        }],
        &mut Budget::default(),
    )
    .expect_err("forged stripped assumption table must fail closed");
    assert!(
        matches!(
            forged_err,
            NamedMathematicalExportVerificationError::AssumptionClosureMismatch { .. }
        ),
        "{forged_err:?}"
    );
}

#[test]
fn transparent_machine_equation_exports_and_rejects_private_braced_and_assumption_roots() {
    let math_module = r#"use {omega}/language/core/proof/foundation.omg as proof;

machine private_id<u: |proof|::Level, A: |proof|::Type<u>>(x: A) -> A = x;

public machine poly_id<u: |proof|::Level, A: |proof|::Type<u>>(x: A) -> A =
    private_id::<u, A>(x);

public machine braced_id(x: u32) -> u32 {
    x
}

public boundary machine assumed_id<u: |proof|::Level, A: |proof|::Type<u>>(x: A) -> A;
"#;
    let valid_build = r#"use math.omg as math;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "equation_export_pkg" };
    Build::export_mathematics::<|math|::poly_id>(builder);
}
"#;
    let scratch = project::stage(
        "equation-math-export",
        &[("math.omg", math_module), ("build.omg", valid_build)],
    );
    let dir = scratch.path();
    let emit = project::omega(
        dir,
        &[
            "--emit-psi",
            dir.join("eq_export.psi").to_str().unwrap(),
            "build.omg",
        ],
    );
    assert!(
        emit.status.success(),
        "emit-psi for transparent machine equation failed: stdout={} stderr={}",
        String::from_utf8_lossy(&emit.stdout),
        String::from_utf8_lossy(&emit.stderr),
    );
    let bytes = fs::read(dir.join("eq_export.psi")).unwrap();
    let artifact = CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let exports = artifact
        .named_mathematical_exports()
        .expect("PSIMEX section must be present for transparent public machine equation");
    assert_eq!(exports.roots.len(), 1);
    assert_eq!(exports.roots[0].canonical_name.as_ref(), "poly_id");
    let (_, verified) = verify_named_mathematical_exports_from_bytes(
        &bytes,
        PsiLoadLimits::default(),
        &[ExpectedMathematicalExport {
            package_identity: exports.roots[0].package_identity,
            module_path: exports.roots[0].module_path.clone(),
            canonical_name: Box::from("poly_id"),
            expected_level_arity: 1,
            expected_statement: expected_poly_identity_statement(),
            allowed_assumptions: Box::new([]),
        }],
        &mut Budget::default(),
    )
    .expect("fresh kernel must verify exported transparent public machine equation");
    assert!(verified.roots[0].assumptions.is_empty());

    // Negative twins: private equation, braced machine, and assumption roots must all be rejected.
    for (label, bad_root) in [
        ("private-equation", "|math|::private_id"),
        ("braced-machine", "|math|::braced_id"),
        ("assumption-root", "|math|::assumed_id"),
    ] {
        let bad_build = valid_build.replace("|math|::poly_id", bad_root);
        let bad_scratch = project::stage(
            &format!("equation-math-export-bad-{label}"),
            &[("math.omg", math_module), ("build.omg", &bad_build)],
        );
        let bad_dir = bad_scratch.path();
        let bad_emit = project::omega(
            bad_dir,
            &[
                "--emit-psi",
                bad_dir.join("bad.psi").to_str().unwrap(),
                "build.omg",
            ],
        );
        assert!(
            !bad_emit.status.success(),
            "expected Build::export_mathematics::<{bad_root}> ({label}) to be rejected"
        );
    }
}
