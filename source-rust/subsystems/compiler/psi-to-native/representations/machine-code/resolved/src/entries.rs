//! Issued entry call-field and fixup resolutions produced by stage 12 and
//! consumed by stage 14.
use function_identity::MachineFunctionIdentity;
use machine_code::{
    hosted_entry::EncodedHostedEntry, import_code::EncodedImportProgram, layout::AdapterCallField,
};
use physical_recipes::{
    callable_entry::CallableContext,
    native_entry_bridge::NativeEntryBridgeCode,
    native_foreign_bridge::{ForeignAdapterParts, NativeForeignBridgeCode},
    physical_stack_switch::StackSwitch,
};
use resolved_layout_issuer::LayoutIssuer;

/// A resolved bridge carrying its checked unresolved body call field.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedBridge<Code> {
    code: Code,
    call: AdapterCallField,
}

pub type ResolvedNativeEntryBridge = ResolvedBridge<NativeEntryBridgeCode>;
pub type ResolvedNativeForeignBridge = ResolvedBridge<NativeForeignBridgeCode>;

impl<Code> ResolvedBridge<Code> {
    pub fn from_resolution(_issuer: LayoutIssuer, code: Code, call: AdapterCallField) -> Self {
        Self { code, call }
    }

    pub fn into_parts(self) -> (Code, AdapterCallField) {
        (self.code, self.call)
    }
}

pub struct ResolvedForeignAdapter(
    ForeignAdapterParts<ResolvedNativeForeignBridge, EncodedImportProgram>,
);

impl ResolvedForeignAdapter {
    pub fn from_resolution(
        _issuer: LayoutIssuer,
        parts: ForeignAdapterParts<ResolvedNativeForeignBridge, EncodedImportProgram>,
    ) -> Self {
        Self(parts)
    }

    pub fn into_parts(
        self,
    ) -> ForeignAdapterParts<ResolvedNativeForeignBridge, EncodedImportProgram> {
        self.0
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedCallableEntry {
    context: CallableContext,
    bridge: Option<ResolvedNativeEntryBridge>,
}

impl ResolvedCallableEntry {
    pub fn from_resolution(
        _issuer: LayoutIssuer,
        context: CallableContext,
        bridge: Option<ResolvedNativeEntryBridge>,
    ) -> Self {
        Self { context, bridge }
    }

    pub fn into_parts(self) -> (CallableContext, Option<ResolvedNativeEntryBridge>) {
        (self.context, self.bridge)
    }
}

pub struct ResolvedPrivateEntry {
    identity: MachineFunctionIdentity,
    transport: ResolvedCallableEntry,
}

impl ResolvedPrivateEntry {
    pub fn from_resolution(
        _issuer: LayoutIssuer,
        identity: MachineFunctionIdentity,
        transport: ResolvedCallableEntry,
    ) -> Self {
        Self {
            identity,
            transport,
        }
    }

    pub fn into_parts(self) -> (MachineFunctionIdentity, ResolvedCallableEntry) {
        (self.identity, self.transport)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedHostedProgram<Context> {
    context: Context,
    entry: EncodedHostedEntry,
    imports: EncodedImportProgram,
}

impl<Context> ResolvedHostedProgram<Context> {
    pub fn from_resolution(
        _issuer: LayoutIssuer,
        context: Context,
        entry: EncodedHostedEntry,
        imports: EncodedImportProgram,
    ) -> Self {
        Self {
            context,
            entry,
            imports,
        }
    }

    pub fn into_parts(self) -> (Context, EncodedHostedEntry, EncodedImportProgram) {
        (self.context, self.entry, self.imports)
    }
}

pub struct ResolvedPhysicalProgram<Context> {
    context: Context,
    bridge: ResolvedNativeEntryBridge,
    switch: StackSwitch,
}

impl<Context> ResolvedPhysicalProgram<Context> {
    pub fn from_resolution(
        _issuer: LayoutIssuer,
        context: Context,
        bridge: ResolvedNativeEntryBridge,
        switch: StackSwitch,
    ) -> Self {
        Self {
            context,
            bridge,
            switch,
        }
    }

    pub fn into_parts(self) -> (Context, ResolvedNativeEntryBridge, StackSwitch) {
        (self.context, self.bridge, self.switch)
    }
}
