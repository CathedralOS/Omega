//! Test-only access to internal Stage 11 adapter and entry-bridge encoders for
//! cross-target byte verification and ABI tests.

pub use crate::entries::adapters::encode_instructions;
pub use crate::entries::hosted_entry::encode_hosted_entry;
pub use crate::entries::imports::encode_import_program;
pub use crate::entries::native_entry_bridge::{NativeEntryBridge, encode_native_entry_bridge};
pub use crate::entries::native_foreign_bridge::{
    NativeForeignBridge, encode_native_foreign_bridge,
};
pub use crate::entries::physical_stack_switch::encode as encode_physical_stack_switch;
pub use crate::entries::windows_internet::encode_windows_internet_provider;
