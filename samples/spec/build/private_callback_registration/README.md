# PrivateCallbackSlot registration

A `SharedLibrary` exports an immutable `LayoutStorage` descriptor carrying a `PrivateCallbackSlot` placed by its `FixedLayout` plan, and binds the slot in `build.omg` with `Build::bind`.

- [`valid/`](valid/): `plugin_init` explicitly declares `satisfies PluginInit::init`, so `Build::bind(builder, InitSlot, plugin_init)` admits the callback registration across all six hosted targets (`windows_x86_64`, `windows_arm64`, `linux_x86_64`, `linux_arm64`, `macos_arm64`, `macos_x86_64`).
- [`invalid/`](invalid/): `plugin_init` matches the signature structurally but omits `satisfies PluginInit::init`; `Build::bind` rejects structural signature coincidence.

Specifications:
- [Private callback realization](../../../../wiki/spec/build/private_callbacks.md)
- [Foreign shared-library exports](../../../../wiki/spec/build/foreign_bindings.md#foreign-shared-library-exports)
