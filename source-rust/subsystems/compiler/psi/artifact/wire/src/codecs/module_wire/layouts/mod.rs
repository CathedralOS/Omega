// Wire codecs for layout and representation `TerminalModule` sections: native layout catalogs,
// target-specific layout realizations, and opaque representation selections. Each submodule maps
// its layout records onto `wire_fields` primitives and is re-exported by `module_wire`.

pub(crate) mod native_layout_wire;
pub(crate) mod opaque_representation_wire;
pub(crate) mod target_layout_wire;
