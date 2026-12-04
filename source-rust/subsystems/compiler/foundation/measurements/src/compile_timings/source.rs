//! Timing labels for acquiring source and producing Psi.
use super::StageMeta;

pub const LOAD_FILES: StageMeta =
    StageMeta::new("Source acquisition", "SourcePaths", "SourceFiles");
pub const LEX_FILES: StageMeta = StageMeta::new("Psi 00", "SourceFiles", "TokenStreams");
pub const PARSE_FILES: StageMeta = StageMeta::new("Psi 01", "TokenStreams", "SyntaxTrees");
pub const RESOLVE: StageMeta = StageMeta::new("Psi 02", "SyntaxTrees", "SymbolResolvedTrees");
pub const TYPE: StageMeta = StageMeta::new("Psi 03", "SymbolResolvedTrees", "TypedTrees");
pub const PREPARE: StageMeta = StageMeta::new(
    "typed-source-preparation",
    "TypedTrees",
    "PreparedTypedTrees",
);
pub const LOWER: StageMeta = StageMeta::new("Psi 05", "PreparedTypedTrees", "LoweredProgram");
pub const CHECK: StageMeta = StageMeta::new("Psi 06", "LoweredProgram", "CheckedProgram");
pub const ACCEPT: StageMeta = StageMeta::new(
    "source acceptance",
    "CheckedProgram",
    "AcceptedTerminalSource",
);
pub const PROVIDER_SETTLEMENT: StageMeta =
    StageMeta::new("provider settlement", "SourcePublication", "ProviderWork");
pub const CHECK_SELECTIONS: StageMeta = StageMeta::new(
    "selection admission",
    "SourceSelections",
    "AdmittedSelections",
);
pub const ADVISORIES: StageMeta =
    StageMeta::new("advisories", "AcceptedTerminalSource", "Diagnostics");
/// Materialize the portable or invocation artifact from the accepted module.
pub const PUBLISH: StageMeta = StageMeta::new(
    "terminal-production/publication",
    "CheckedPublicationModule",
    "TerminalProgramProduct",
);
pub const RESOLVE_SOURCE: StageMeta =
    StageMeta::new("Product/resolve", "StageSource", "SourceTypingCheckpoint");
pub const JUDGE_SOURCE: StageMeta = StageMeta::new(
    "Product/judge",
    "SourceTypingCheckpoint",
    "CompletedProductSource",
);
pub const EMIT_PSI: StageMeta =
    StageMeta::new("Product/publish", "CompletedProductSource", "PublishedPsi");
pub const PREPARE_PROVIDERS: StageMeta = StageMeta::new(
    "Product/providers",
    "PublishedPsi",
    "PublishedTargetProgram",
);
pub const RELEASE_SOURCE: StageMeta = StageMeta::new(
    "Product/release",
    "CompletedProductSource",
    "ReleasedSource",
);
pub const COMPLETE_SOURCE: StageMeta = StageMeta::new(
    "Product/complete source",
    "SourceTypingCheckpoint",
    "CompletedSource",
);
pub const ADMIT_POLICY: StageMeta = StageMeta::new(
    "Product/admit policy",
    "ProductPolicyInputs",
    "AdmittedProductPolicy",
);
pub const RESOLVE_NATIVE: StageMeta = StageMeta::new(
    "Product/native selections",
    "NativeBindingInputs",
    "NativeBuildSupplies",
);
pub const OBSERVE_USAGE: StageMeta = StageMeta::new(
    "Product/declaration usage",
    "CompletedProductSource",
    "DeclarationUsageAdvisories",
);
pub const PREPARE_TARGET: StageMeta =
    StageMeta::new("Native/prepare inputs", "Program", "NativeProgram");
pub const EMIT_TARGET: StageMeta = StageMeta::new("Native/emit", "NativeProgram", "EmittedImage");
