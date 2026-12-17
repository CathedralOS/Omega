// Pre-effect semantic and package admission for the `Build` program (`checking`,
// `program`, `provider_execution`).

pub(crate) mod checking;
pub(crate) mod provider_execution;

/*
Bind the exact accepted invocation source and selected Build entry to the actual
host filesystem scope before authored code runs. The source-owned selection,
structural protocol rows and independently admitted host grants each retain
separate authority; an old checked result cannot replace any of them.
*/

#[allow(unused_imports)]
use build_model::accounting::BuildEvaluationSponsor;
#[allow(unused_imports)]
use package_compilation::BuildMachineFilesystemScope;
#[allow(unused_imports)]
use package_compilation::build_execution::RestrictedBuildRequest;
#[allow(unused_imports)]
use package_compilation::build_execution::SelectedBuildMachine;
