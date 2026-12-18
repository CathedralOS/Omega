// We own the `omega_lock 4` text envelope and its per-section byte ceilings,
// coordinating canonical serialization (`writer.rs`), bounded recovery
// (`reader.rs`), acceptance rows (`acceptance.rs`), accepted compilation inputs
// (`compilation.rs`), shared resource accounting (`budget.rs`), and lockfile
// framing errors (`framing.rs`).

// Scope boundary: this module frames and bounds the textual wire envelope while
// delegating source-closure, policy-membership, and historical-decision
// semantics to their owning modules.

pub(super) mod acceptance;
mod budget;
mod compilation;
mod framing;
mod reader;
mod writer;

const HEADER: &str = "omega_lock 4\n";
const MAXIMUM_SOURCE_BYTES: usize = 64 * 1024 * 1024;
const MAXIMUM_POLICY_TEXT_BYTES: usize = 32 * 1024 * 1024;
const MAXIMUM_DECISION_BYTES: usize = 8 * 1024 * 1024;
