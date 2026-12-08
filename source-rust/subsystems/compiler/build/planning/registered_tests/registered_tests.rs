//! Plan, execute, observe, and compare each Build-registered test as a separately published Product.
mod native;
mod observation;
#[path = "plan/plan.rs"]
mod plan;
mod psi;
mod result;
pub mod wasm;

use super::super::ProductStage;
use compiler::{Artifact, CompileRequest, Program};
use diagnostics::Diagnostic;
use installation_conditions::InstallationEnvironmentAssumption;
use product_publication::CompletedProduct;
use source_compiler::registered_tests::{RegisteredTests, TestExpectations, TestInvocationInputs};
use target::TargetProfile;

/// Bound the total retained file bytes independently for each engine.
const TEST_FILE_CAPTURE_BYTES: usize = 64 << 20;

const TEST_PSI_WORK_ALLOWANCE: u64 = 10_000_000;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TestExecution {
    /// Interpret registered tests before interpreting the application entry.
    Interpret,
    /// Run every available engine and require at least one passing execution.
    Available,
    /// Require both engines to pass and produce matching observations.
    Compare,
}

/// The invocation plan owns the exact compiled products it announced.
#[derive(Default)]
pub struct RegisteredTestPlan {
    tests: Vec<plan::PlannedTest>,
    notes: Vec<String>,
}

impl ProductStage<'_> {
    pub fn plan_registered_tests(
        &self,
        profile: TargetProfile,
        assumptions: &[InstallationEnvironmentAssumption],
        execution: TestExecution,
    ) -> Result<RegisteredTestPlan, Vec<Diagnostic>> {
        let target = profile.target_name();
        let disabled = self
            .product
            .evaluated()
            .configuration
            .config
            .settings
            .tests_disabled;
        let mut plan = RegisteredTestPlan::default();
        if let Some(mut suite) = RegisteredTests::discover(self.source(), target, disabled)? {
            let assumptions: Vec<_> = assumptions
                .iter()
                .filter(|a| a.profile() == profile)
                .cloned()
                .collect();
            for root in std::mem::take(&mut suite.roots) {
                plan.tests.push(plan::PlannedTest::prepare(
                    self,
                    &suite,
                    root,
                    profile,
                    &assumptions,
                    execution,
                ));
            }
            plan.notes = suite.notes;
        }
        if execution == TestExecution::Compare && plan.tests.is_empty() {
            plan.notes.insert(
                0,
                format!("0 registered test comparisons (target `{target}`)"),
            );
        }
        Ok(plan)
    }
}

impl RegisteredTestPlan {
    /// Describe the same admitted products that execution will consume.
    pub fn rows(&self) -> impl Iterator<Item = String> + '_ {
        self.tests
            .iter()
            .map(plan::PlannedTest::describe)
            .chain(self.notes.iter().map(|note| format!("test plan: {note}")))
    }

    pub fn execute(self) -> Result<Vec<String>, Vec<Diagnostic>> {
        let mut roster: Vec<_> = self
            .tests
            .into_iter()
            .flat_map(plan::PlannedTest::execute)
            .collect();
        roster.extend(self.notes.into_iter().map(Diagnostic::note));
        if roster.iter().any(Diagnostic::is_error) {
            for row in &mut roster {
                row.build_context =
                    Some(diagnostics::BuildDiagnosticContext::RunningRegisteredTests);
            }
            Err(roster)
        } else {
            Ok(roster.into_iter().map(|row| row.message).collect())
        }
    }
}

fn run_test(
    report: CompletedProduct,
    engines: &plan::Engines,
    inputs: &TestInvocationInputs,
    expected: &TestExpectations,
    profile: TargetProfile,
    execution: TestExecution,
) -> Result<String, String> {
    let interpreted = engines
        .psi
        .run(|| psi::execute(&report, profile, inputs, expected));
    let native = engines
        .native
        .map(|destination| destination.run(|| native::execute(report, inputs, expected, profile)));
    result::assess(interpreted, native, execution, expected)
}

/// Every hosted target receives a fresh finite input pipe, starting at EOF when
/// the Build supplies no stdin bytes. Each invocation owns its own read cursor.
fn standard_input(inputs: &TestInvocationInputs, target: TargetProfile) -> Option<&[u8]> {
    inputs.stdin.as_deref().or_else(|| {
        matches!(
            target,
            TargetProfile::LinuxX64
                | TargetProfile::LinuxArm64
                | TargetProfile::MacosArm64
                | TargetProfile::MacosX64
                | TargetProfile::WindowsX64
                | TargetProfile::WindowsArm64
                | TargetProfile::Wasm32Wasi
                | TargetProfile::Wasm64Wasi
                | TargetProfile::Wasm32WasiP2
        )
        .then_some(&[])
    })
}
