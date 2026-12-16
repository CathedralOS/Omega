//! Library entry points for running ordinary Omega project builds from Rust callers.
//!
//! Callers run the same project preparation, package resolution and review,
//! Build admission, target selection, checking, and staged artifact publication
//! as the `omega` CLI (`wiki/spec/build/declarations.md#releases-with-independent-products`).

#![forbid(unsafe_code)]

#[path = "project_build/project_build.rs"]
pub mod build;

#[path = "execution/observation.rs"]
pub mod observation;
