/*
Companion artifact section codecs for `TerminalArtifactManifest` (`artifact_manifest`),
`TerminalDebugMap` (`debug_map`), `InterfaceSummarySection` (`interface_summary`), and
`OptimizationExecutionReceipt` (`optimization_execution`), plus re-export of `semantic_module`.
*/

pub(crate) use crate::semantic_module;

pub(crate) mod artifact_manifest;
pub(crate) mod debug_map;
mod debug_map_records;
pub(crate) mod interface_summary;
pub(crate) mod optimization_execution;

pub(crate) fn write_hex_32(
    formatter: &mut std::fmt::Formatter<'_>,
    bytes: &[u8; 32],
) -> std::fmt::Result {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut hex_bytes = [0u8; 64];
    for (byte_index, &byte) in bytes.iter().enumerate() {
        hex_bytes[byte_index * 2] = HEX[usize::from(byte >> 4)];
        hex_bytes[byte_index * 2 + 1] = HEX[usize::from(byte & 0x0f)];
    }
    let hex_text = std::str::from_utf8(&hex_bytes).expect("hex table produces valid ASCII");
    formatter.write_str(hex_text)
}
