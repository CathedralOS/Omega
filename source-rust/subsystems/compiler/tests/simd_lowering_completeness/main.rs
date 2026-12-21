//! Exercise every public SIMD machine under production Build settings. The
//! callable values keep the wrappers independent of their common caller.
#[path = "../support/native_audit.rs"]
mod harness;
mod ledger;
mod observe;
mod probes;

use platform_custody::temporary_directory::TemporaryDirectory;
use target::{TargetProfile, X86FeatureSet, X86TargetFeature::*};
const TARGETS: [TargetProfile; 2] = [TargetProfile::WindowsX64, TargetProfile::MacosArm64];

const BUILD: &str = r#"use main.omg as app;
use {omega}/language/core/hardware/x86_64.omg as x86;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "audit" };
    let hw: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "hardware" });
    let no_services: [BoundaryServiceReference; 0] = [];
    _ = |dependency|::add(builder, hw, @no_services[..]);
    SETTINGS
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
}"#;

// CPU policies partition source checking. Compile both independent deployments
// concurrently, then compare one deterministic ledger in target order.
#[test]
fn simd_lowering_completeness() {
    let probes = probes::inventory(&harness::repo_root().join("source/library/hardware/simd"));
    let modules = probes
        .chunk_by(|left, right| left.module == right.module)
        .count();
    eprintln!("{modules} SIMD modules audited");
    let source = probes::program(&probes);
    let mut ledger = ledger::Ledger::default();
    std::thread::scope(|scope| {
        let run = |profile| audit(profile, &probes, &source);
        let jobs = TARGETS.map(|profile| scope.spawn(move || run(profile)));
        for job in jobs {
            ledger.extend(job.join().unwrap());
        }
    });
    ledger.verify();
}

fn audit(profile: TargetProfile, probes: &[probes::Probe], source: &str) -> ledger::Ledger {
    let dir = TemporaryDirectory::create("simd-audit", false).unwrap();
    let path = dir.path().join("build.omg");
    let features = [Avx2, Bmi2, Fma3, Avx512f, Avx512bw, Avx512dq, Avx512vl];
    let settings = features
        .iter()
        .enumerate()
        .map(|(index, feature)| {
            let name = feature.source_case();
            format!(
                "builder.cpu_features.windows_x86_64[{index}] = \
                 CpuFeatureSetting::<|x86|::Feature>::Set {{ \
                 feature: |x86|::Feature::{name}, policy: CpuFeaturePolicy::Guaranteed }};"
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    std::fs::write(&path, BUILD.replace("SETTINGS", &settings)).unwrap();
    std::fs::write(dir.path().join("main.omg"), source).unwrap();
    let project = harness::plan_project_product(&path, &TARGETS);
    let stage = project.product_stage(&TARGETS).unwrap();

    let mut ledger = ledger::Ledger::default();

    let (_, program) = stage
        .program(profile, Vec::new())
        .unwrap()
        .check_target(None, &mut Default::default())
        .unwrap()
        .into_complete()
        .unwrap();
    let module = program.semantic_module();
    let machines = probes
        .iter()
        .map(|probe| {
            module
                .machines
                .iter()
                .find(|machine| harness::machine_has_name(module, machine, &probe.wrapper))
                .unwrap_or_else(|| panic!("missing {}", probe.wrapper))
                .id
        })
        .collect::<Vec<_>>();
    let retained =
        native_compiler::test_support::emit_retaining_stages(program).expect("emit SIMD program");
    let plan = &retained
        .root()
        .expect("retained main body")
        .selection
        .optimized;
    let env = register_environment::baseline_target_register_environment(plan.target).unwrap();
    let model = env.physical().model();
    let widths = model
        .classes
        .iter()
        .map(|class| {
            class
                .views
                .iter()
                .map(|&view| model.view(view).unwrap().bits)
                .max()
                .unwrap_or_default()
        })
        .collect::<Vec<_>>();
    let expected = if profile == TargetProfile::WindowsX64 {
        X86FeatureSet::from_slice(&features).with_implied()
    } else {
        X86FeatureSet::EMPTY
    };
    assert_eq!(plan.contracts.x86_deployment_features(), expected);
    let mut gaps = 0;
    for (probe, machine) in probes.iter().zip(machines) {
        assert!(
            plan.function(machine).is_some(),
            "{} missing selected body for {}",
            profile.target_name(),
            probe.wrapper
        );
        let mut evidence = observe::Evidence::default();
        evidence.visit(plan, machine, &mut Vec::new(), &widths, probe);
        if let Some(reason) = evidence.gap(profile, probe) {
            gaps += 1;
            ledger.record(profile.target_name(), &probe.module, &probe.name, &reason);
        }
    }
    eprintln!(
        "{}  {} public machines  {} native  {} gaps",
        profile.target_name(),
        probes.len(),
        probes.len() - gaps,
        gaps
    );
    ledger
}
