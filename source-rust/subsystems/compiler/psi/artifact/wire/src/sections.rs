/*
Companion artifact section codecs for `TerminalArtifactManifest` (`artifact_manifest`),
`TerminalDebugMap` (`debug_map`), and `OptimizationExecutionReceipt`
(`optimization_execution`), plus re-export of `semantic_module`.
*/

pub(crate) use crate::semantic_module;

pub(crate) mod artifact_manifest;
pub(crate) mod debug_map;
mod debug_map_records;
pub(crate) mod optimization_execution;
