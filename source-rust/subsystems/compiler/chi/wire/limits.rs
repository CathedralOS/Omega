//! Checked resource ceilings enforced before decoding or allocating from wire lengths.

/// Hard resource ceilings checked before allocating during [`crate::decode_chi`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiDecodeLimits {
    pub max_input_bytes: usize,
    pub max_strings: u32,
    pub max_string_bytes: u32,
    pub max_total_string_bytes: usize,
    pub max_types: u32,
    pub max_local_nominals: u32,
    pub max_imported_nominals: u32,
    pub max_imported_machines: u32,
    pub max_terms: u32,
    pub max_props: u32,
    pub max_exprs: u32,
    pub max_stmts: u32,
    pub max_machines: u32,
    pub max_list_items: u32,
}

impl Default for ChiDecodeLimits {
    fn default() -> Self {
        Self {
            max_input_bytes: 64 * 1024 * 1024,
            max_strings: 1_000_000,
            max_string_bytes: 1024 * 1024,
            max_total_string_bytes: 32 * 1024 * 1024,
            max_types: 1_000_000,
            max_local_nominals: 250_000,
            max_imported_nominals: 250_000,
            max_imported_machines: 250_000,
            max_terms: 2_000_000,
            max_props: 2_000_000,
            max_exprs: 4_000_000,
            max_stmts: 4_000_000,
            max_machines: 250_000,
            max_list_items: 65_536,
        }
    }
}
