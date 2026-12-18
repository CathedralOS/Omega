// Companion artifact section codecs alongside the core `semantic_module` wire format.
//
// We group the four auxiliary artifact sections here — `artifact_manifest`
// (`TerminalArtifactManifest`), `debug_map` (`PSIDBG\0\0` / `TerminalDebugMap`),
// `interface_summary` (`PSISUM\0\0`, `PSIMOD\0\0`, `PSIALN\0\0` / `InterfaceSummarySection`),
// and `optimization_execution` (`PSIOEXE\0` / `PsiOptimizationExecutionRecord`) —
// re-export `semantic_module`, and share the stack-allocated `write_hex_32`
// formatter used by every 32-byte section digest type.

// Scope boundary: each section codec here validates only its own wire framing,
// canonical ordering, and internal digest consistency. Host trust and execution
// admission decisions live at the receiving-host boundary (`stage_trust.md`)
// rather than inside section decoders.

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
