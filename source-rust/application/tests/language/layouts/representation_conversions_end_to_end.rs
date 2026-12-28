// We verify that `TryFrom`/`From` representation conversions, transparent `CLayout` aliases, and
// `LayoutStorage` conversions agree across Psi and native execution while refusing unproved
// totality, policy mismatches, and cyclic aliases.

#[path = "../../support/project.rs"]
mod project;

use std::path::Path;
use target::TargetProfile;

fn run_psi(project: &Path, library: &Path) -> std::process::Output {
    project::observe_command(
        std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["run", "build.omg"])
            .current_dir(project)
            .env("OMEGA_LIBRARY_ROOT", library),
    )
}

fn build_and_run_native(project: &Path, library: &Path) -> project::BuiltProgram {
    project::build_and_run_command(
        std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["build", "build.omg"])
            .current_dir(project)
            .env("OMEGA_LIBRARY_ROOT", library),
    )
}

#[test]
fn representation_conversions_aliases_and_c_layout_agree_on_psi_and_native() {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    let target = TargetProfile::host().target_name();

    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "representation_conversions_e2e" }};
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
}}
"#
    );

    let positive = r#"use {omega}/language/core/memory/c_layout.omg;
use {omega}/language/core/types/conversion.omg;
use {omega}/language/core/memory/layout.omg;

data Pair [copy] {
    first: u8;
    second: u64;
}

// Transparent type alias over LayoutStorage via CLayout.
data CPair = |c_layout|::CLayout<Pair>;

data Frame [copy] {
    tag: u8;
    first: u8;
    second: u64;
}

data Failure [copy] {
    case InvalidTag;
}

OtherPolicy satisfies |layout|::Layout<Pair> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        |c_layout|::CAbiPolicy::<Pair>::plan(schema, target)
    }
}

// Proved-total encoding helper shared by both TryFrom and From.
machine encode_frame(source: Pair) -> |conversion|::Result<Frame, Failure>
reaches none
ensures result in |conversion|::Result::Ok
{
    |conversion|::Result::Ok {
        value: Frame { tag: 165u8, first: source.first, second: source.second }
    }
}

// Proved-total encoding from Pair to Frame.
EncodeFrame satisfies |conversion|::TryFrom<Pair, Frame, Failure> {
    machine try_from(source: Pair) -> |conversion|::Result<Frame, Failure>
    reaches none
    ensures result in |conversion|::Result::Ok
    {
        encode_frame(source)
    }
}

// Fallible decoding from Frame back to Pair.
machine decode_frame(source: Frame) -> |conversion|::Result<Pair, Failure>
reaches none
{
    transition source.tag == 165u8 {
        true -> |conversion|::Result::Ok {
            value: Pair { first: source.first, second: source.second }
        },
        false -> |conversion|::Result::Err { error: Failure::InvalidTag }
    }
}

DecodeFrame satisfies |conversion|::TryFrom<Frame, Pair, Failure> {
    machine try_from(source: Frame) -> |conversion|::Result<Pair, Failure>
    reaches none
    {
        decode_frame(source)
    }
}

// Proved-total encoding helper from Pair to CLayout<Pair>.
machine encode_c_pair(source: Pair) -> |conversion|::Result<CPair, Failure>
reaches none
ensures result in |conversion|::Result::Ok
{
    mutable storage: CPair;
    storage.first = source.first;
    storage.second = source.second;
    |conversion|::Result::Ok { value: storage }
}

EncodeCPair satisfies |conversion|::TryFrom<Pair, CPair, Failure> {
    machine try_from(source: Pair) -> |conversion|::Result<CPair, Failure>
    reaches none
    ensures result in |conversion|::Result::Ok
    {
        encode_c_pair(source)
    }
}

// Infallible From convenience delegating to the same proved-total implementation.
FrameFromPair satisfies |conversion|::From<Pair, Frame> {
    machine from(source: Pair) -> Frame reaches none {
        let outcome: |conversion|::Result<Frame, Failure> = encode_frame(source);
        outcome.value
    }
}

// Proved-total From convenience into CLayout<Pair>.
CPairFromPair satisfies |conversion|::From<Pair, CPair> {
    machine from(source: Pair) -> CPair reaches none {
        let outcome: |conversion|::Result<CPair, Failure> = encode_c_pair(source);
        outcome.value
    }
}

machine identity_storage(
    value: CPair
) -> |layout|::LayoutStorage<Pair, |c_layout|::CAbiPolicy<Pair>> {
    value
}

machine main() crashes? Trap {
    let original: Pair = Pair { first: 17u8, second: 42u64 };

    // 1. Infallible From convenience delegating to proved-total TryFrom.
    let frame: Frame = |conversion|::into::<Pair, Frame, FrameFromPair>(original);

    // 2. Fallible TryFrom decode of valid and malformed frames.
    let decoded: |conversion|::Result<Pair, Failure> = DecodeFrame::try_from(frame);
    let decoded_ok: bool8 = match decoded {
        |conversion|::Result::Ok { value as pair } -> pair.first == 17u8 && pair.second == 42u64,
        |conversion|::Result::Err { error as _ } -> false
    };

    let malformed: Frame = Frame { tag: 0u8, first: 17u8, second: 42u64 };
    let rejected: |conversion|::Result<Pair, Failure> = DecodeFrame::try_from(malformed);
    let rejected_ok: bool8 = match rejected {
        |conversion|::Result::Err { error as _ } -> true,
        |conversion|::Result::Ok { value as _ } -> false
    };

    // 3. Cross-representation conversion through semantic Pair into CLayout<Pair>.
    let c_pair: CPair = match DecodeFrame::try_from(frame) {
        |conversion|::Result::Ok { value as pair } ->
            |conversion|::into::<Pair, CPair, CPairFromPair>(pair),
        |conversion|::Result::Err { error as _ } ->
            |conversion|::into::<Pair, CPair, CPairFromPair>(Pair { first: 0u8, second: 0u64 })
    };
    let widened: |layout|::LayoutStorage<Pair, |c_layout|::CAbiPolicy<Pair>> =
        identity_storage(c_pair);
    let composed_ok: bool8 = widened.first == 17u8 && widened.second == 42u64;

    let geometry_ok: bool8 =
        size_of::<CPair>() == 16u64
        && align_of::<CPair>() == 8u64
        && size_of::<|c_layout|::CLayout<Pair>>() == 16u64;

    transition decoded_ok && rejected_ok && composed_ok && geometry_ok {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;

    let scratch = project::stage(
        "repr-conversions-positive",
        &[("main.omg", positive), ("build.omg", &build)],
    );
    let psi = run_psi(scratch.path(), &library);
    assert!(
        psi.status.success(),
        "representation conversions Psi run failed: {}",
        String::from_utf8_lossy(&psi.stderr)
    );
    let built = build_and_run_native(scratch.path(), &library);
    assert!(
        built.compiler.status.success(),
        "representation conversions native build failed: {}",
        String::from_utf8_lossy(&built.compiler.stderr)
    );
    let native = built
        .execution
        .expect("representation conversions native build produced an executable");
    assert!(
        native.status.success(),
        "representation conversions native run failed: {}",
        String::from_utf8_lossy(&native.stderr)
    );
    assert_eq!(psi.stdout, native.stdout);
    drop(scratch);

    // Negative twin 1: fallible DecodeFrame does not establish totality, so
    // projecting outcome.value without proving Result::Ok must be refused.
    let negative_unproved_total = positive.replace(
        "let frame: Frame = |conversion|::into::<Pair, Frame, FrameFromPair>(original);",
        "let frame: Frame = |conversion|::into::<Pair, Frame, FrameFromPair>(original);\n    let unproved: |conversion|::Result<Pair, Failure> = DecodeFrame::try_from(frame);\n    let bad_total: Pair = unproved.value;",
    );
    assert_ne!(negative_unproved_total, positive);
    let scratch_negative_total = project::stage(
        "repr-conversions-neg-total",
        &[
            ("main.omg", &negative_unproved_total),
            ("build.omg", &build),
        ],
    );
    let negative_total = run_psi(scratch_negative_total.path(), &library);
    assert!(
        !negative_total.status.success(),
        "FromTotal on a fallible TryFrom without proved totality must be refused"
    );
    drop(scratch_negative_total);

    // Negative twin 2: distinct representation policies cannot implicitly coerce.
    let negative_policy_mismatch = positive.replace(
        "let widened: |layout|::LayoutStorage<Pair, |c_layout|::CAbiPolicy<Pair>> =",
        "let widened: |layout|::LayoutStorage<Pair, OtherPolicy> =",
    );
    assert_ne!(negative_policy_mismatch, positive);
    let scratch_negative_policy = project::stage(
        "repr-conversions-neg-policy",
        &[
            ("main.omg", &negative_policy_mismatch),
            ("build.omg", &build),
        ],
    );
    let negative_policy = run_psi(scratch_negative_policy.path(), &library);
    assert!(
        !negative_policy.status.success(),
        "assigning CLayout<Pair> to LayoutStorage<Pair, OtherPolicy> must be refused"
    );
    drop(scratch_negative_policy);

    // Negative twin 3: cyclic transparent alias must be refused.
    let negative_cyclic_alias = positive.replace(
        "data CPair = |c_layout|::CLayout<Pair>;",
        "data CPair = |c_layout|::CLayout<Pair>;\ndata CycleA = CycleB;\ndata CycleB = CycleA;",
    );
    assert_ne!(negative_cyclic_alias, positive);
    let scratch_negative_cycle = project::stage(
        "repr-conversions-neg-cycle",
        &[("main.omg", &negative_cyclic_alias), ("build.omg", &build)],
    );
    let negative_cycle = run_psi(scratch_negative_cycle.path(), &library);
    assert!(
        !negative_cycle.status.success(),
        "cyclic transparent type aliases must be refused"
    );
    drop(scratch_negative_cycle);
}
