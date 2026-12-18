// We perform pre-effect semantic, package, and host-grant admission for the
// `Build` program before any authored code runs. `provider_execution` binds
// interpreted providers, host boundary adapters, awaited provider readiness
// slots, and network/diagnostic/filesystem grants against the package graph's
// execution-reach policy; `checking` verifies that rejoined Build constant
// reads match the frozen syntax declarations and values of the new context.
//
// Scope boundary: source-owned selections, structural protocol rows, and
// independently admitted host grants each keep separate authority; a previously
// checked result can never substitute for re-admitting any of them.

pub(crate) mod checking;
pub(crate) mod provider_execution;
