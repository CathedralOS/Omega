// We re-export internal stage 11 adapter, entry-bridge, import, stack-switch,
// and Windows-internet encoders for cross-target byte verification and ABI tests.

pub use crate::encoding::entries::adapters::encode_instructions;
pub use crate::encoding::entries::hosted_entry::encode_hosted_entry;
pub use crate::encoding::entries::imports::encode_import_program;
pub use crate::encoding::entries::native_entry_bridge::{
    NativeEntryBridge, encode_native_entry_bridge,
};
pub use crate::encoding::entries::native_foreign_bridge::{
    NativeForeignBridge, encode_native_foreign_bridge,
};
pub use crate::encoding::entries::physical_stack_switch::encode as encode_physical_stack_switch;
pub use crate::encoding::entries::windows_internet::encode_windows_internet_provider;
