// Retains and validates an emitted WebAssembly module or WASI P2 component (`WasmNativeArtifact`) alongside its content-addressed identity.

use std::sync::Arc;

use super::NativeImageProviders;

const WASM_NATIVE_ARTIFACT_IDENTITY_DOMAIN: &[u8] = b"omega.wasm-native-artifact.blake3.v1\0";

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WasmNativeArtifactIdentity([u8; 32]);

impl WasmNativeArtifactIdentity {
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl std::fmt::Debug for WasmNativeArtifactIdentity {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "WasmNativeArtifactIdentity(")?;
        for byte in &self.0[..6] {
            write!(formatter, "{byte:02x}")?;
        }
        write!(formatter, "..)")
    }
}

impl std::fmt::Display for WasmNativeArtifactIdentity {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for byte in &self.0 {
            write!(formatter, "{byte:02x}")?;
        }
        Ok(())
    }
}

pub struct WasmArtifactInput {
    pub psi: Arc<terminal_codec::CanonicalTerminalArtifact>,
    pub target_profile: target::TargetProfile,
    pub target: target::NativeTarget,
    pub file_name: Arc<str>,
    pub wasm_bytes: Vec<u8>,
    pub wit_text: Option<Arc<str>>,
    pub exported_symbols: Vec<Arc<str>>,
    pub is_memory64: bool,
    pub providers: NativeImageProviders,
}

/// Authority-distinct emitted WebAssembly binary module retained after lowering.
#[derive(Debug)]
pub struct WasmNativeArtifact(RetainedWasmArtifact);

pub struct RetainedWasmArtifact {
    psi: Arc<terminal_codec::CanonicalTerminalArtifact>,
    target_profile: target::TargetProfile, // Must satisfy `is_wasm()`; selects the expected `\0asm` version header.
    target: target::NativeTarget,
    file_name: Arc<str>, // Must be non-empty; bound into `identity`.
    wasm_bytes: Vec<u8>, // Must start with `\0asm\x0d\0\x01\0` for WASI P2 components or `\0asm\x01\0\0\0` for core modules.
    wit_text: Option<Arc<str>>,
    exported_symbols: Vec<Arc<str>>,
    is_memory64: bool,
    providers: NativeImageProviders,
    identity: WasmNativeArtifactIdentity, // Domain-separated BLAKE3 over target name, file name, and `wasm_bytes`.
}

impl std::fmt::Debug for RetainedWasmArtifact {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("RetainedWasmArtifact")
            .field("target_profile", &self.target_profile)
            .field("file_name", &self.file_name)
            .field("wasm_bytes_len", &self.wasm_bytes.len())
            .field("exported_symbols", &self.exported_symbols)
            .field("is_memory64", &self.is_memory64)
            .field("identity", &self.identity)
            .finish()
    }
}

impl std::ops::Deref for WasmNativeArtifact {
    type Target = RetainedWasmArtifact;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl WasmNativeArtifact {
    pub fn from_emitted(input: WasmArtifactInput) -> Result<Self, &'static str> {
        let mut retained = RetainedWasmArtifact {
            psi: input.psi,
            target_profile: input.target_profile,
            target: input.target,
            file_name: input.file_name,
            wasm_bytes: input.wasm_bytes,
            wit_text: input.wit_text,
            exported_symbols: input.exported_symbols,
            is_memory64: input.is_memory64,
            providers: input.providers,
            identity: WasmNativeArtifactIdentity([0; 32]),
        };
        retained.validate_contents()?;
        retained.identity = retained.recomputed_identity();
        Ok(Self(retained))
    }

    pub fn into_retained(self) -> RetainedWasmArtifact {
        self.0
    }
}

impl RetainedWasmArtifact {
    fn validate_contents(&self) -> Result<(), &'static str> {
        if !self.target_profile.is_wasm() {
            return Err("wasm artifact does not name a WebAssembly target profile");
        }
        if self.target_profile == target::TargetProfile::Wasm32WasiP2 {
            if self.wasm_bytes.len() < 8 || &self.wasm_bytes[0..8] != b"\0asm\x0d\0\x01\0" {
                return Err(
                    "wasm32_wasi_p2 artifact lacks valid \\0asm\\x0d\\0\\x01\\0 component header",
                );
            }
        } else if self.wasm_bytes.len() < 8 || &self.wasm_bytes[0..8] != b"\0asm\x01\0\0\0" {
            return Err("wasm artifact lacks valid \\0asm\\x01\\0\\0\\0 binary header");
        }
        if self.file_name.is_empty() {
            return Err("wasm artifact lacks a publication file name");
        }
        Ok(())
    }

    pub fn validate(&self) -> Result<(), &'static str> {
        self.validate_contents()?;
        if self.identity != self.recomputed_identity() {
            return Err("wasm artifact identity digest mismatch");
        }
        Ok(())
    }

    fn recomputed_identity(&self) -> WasmNativeArtifactIdentity {
        let mut digest =
            wire::digest_encoder::DomainDigestEncoder::new(WASM_NATIVE_ARTIFACT_IDENTITY_DOMAIN);
        digest.bytes(self.target_profile.target_name().as_bytes());
        digest.bytes(self.file_name.as_bytes());
        digest.bytes(&self.wasm_bytes);
        WasmNativeArtifactIdentity(digest.finish())
    }

    pub fn psi_artifact(&self) -> &terminal_codec::CanonicalTerminalArtifact {
        &self.psi
    }

    pub fn psi_arc(&self) -> Arc<terminal_codec::CanonicalTerminalArtifact> {
        Arc::clone(&self.psi)
    }

    pub const fn target_profile(&self) -> target::TargetProfile {
        self.target_profile
    }

    pub const fn target(&self) -> &target::NativeTarget {
        &self.target
    }

    pub fn file_name(&self) -> &str {
        &self.file_name
    }

    pub fn wasm_bytes(&self) -> &[u8] {
        &self.wasm_bytes
    }

    pub fn wit_text(&self) -> Option<&str> {
        self.wit_text.as_deref()
    }

    pub fn exported_symbols(&self) -> &[Arc<str>] {
        &self.exported_symbols
    }

    pub const fn is_memory64(&self) -> bool {
        self.is_memory64
    }

    pub const fn providers(&self) -> &NativeImageProviders {
        &self.providers
    }

    pub const fn identity(&self) -> WasmNativeArtifactIdentity {
        self.identity
    }
}
