// Issued entry, private-callable, hosted/physical program, and foreign-adapter object records.

use crate::issuer::ObjectPublisher;
use machine_code::{
    hosted_entry::{EncodedHostedEntry, EntryFixup},
    import_code::EncodedImportProgram,
};
use native_object::{ObjectPlan, RelocationKind, RelocationPlan};
use physical_recipes::{
    callable_entry::CallableContext, native_entry_bridge::NativeEntryBridgeCode,
    native_foreign_bridge::NativeForeignBridgeCode, physical_stack_switch::StackSwitch,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BridgeCallRelocation {
    pub offset: usize, // Byte offset of the call relocation field within the bridge code.
    pub kind: RelocationKind, // Architecture-specific relocation encoding expected by image emission.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeBridgeObject<Code> {
    code: Code,
    relocation: BridgeCallRelocation,
}

impl<Code> NativeBridgeObject<Code> {
    pub fn issue(_: ObjectPublisher, code: Code, relocation: BridgeCallRelocation) -> Self {
        Self { code, relocation }
    }

    #[inline]
    pub const fn call_relocation(&self) -> BridgeCallRelocation {
        self.relocation
    }
}

impl<Code> std::ops::Deref for NativeBridgeObject<Code> {
    type Target = Code;

    fn deref(&self) -> &Code {
        &self.code
    }
}

pub type NativeEntryBridge = NativeBridgeObject<NativeEntryBridgeCode>;
pub type NativeForeignBridge = NativeBridgeObject<NativeForeignBridgeCode>;

/// The object owns the exported function, its normalized import, and the
/// relocation from the placed call field to that import.
pub struct ForeignAdapterObject(ForeignAdapterObjectParts);

pub struct ForeignAdapterObjectParts {
    pub bridge: NativeForeignBridge,
    pub locator: target::NormalizedForeignLocator,
    pub application: [u8; 32],
    pub imports: EncodedImportProgram,
    pub object: ObjectPlan,
    pub relocations: RelocationPlan,
    pub export: std::sync::Arc<str>,
    pub export_commitment: [u8; 32],
}

impl ForeignAdapterObject {
    pub fn issue(_: ObjectPublisher, parts: ForeignAdapterObjectParts) -> Self {
        Self(parts)
    }

    pub fn into_parts(self) -> ForeignAdapterObjectParts {
        self.0
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableEntryTransport {
    context: CallableContext,
    bridge: Option<NativeEntryBridge>,
}

impl CallableEntryTransport {
    pub fn issue(
        _: ObjectPublisher,
        context: CallableContext,
        bridge: Option<NativeEntryBridge>,
    ) -> Self {
        Self { context, bridge }
    }

    pub fn context(&self) -> &CallableContext {
        &self.context
    }

    pub fn bridge(&self) -> Option<&NativeEntryBridge> {
        self.bridge.as_ref()
    }

    pub fn into_parts(self) -> (CallableContext, Option<NativeEntryBridge>) {
        (self.context, self.bridge)
    }
}

pub struct PrivateEntryObject {
    identity: function_identity::MachineFunctionIdentity,
    transport: CallableEntryTransport,
}

impl PrivateEntryObject {
    pub fn issue(
        _: ObjectPublisher,
        identity: function_identity::MachineFunctionIdentity,
        transport: CallableEntryTransport,
    ) -> Self {
        Self {
            identity,
            transport,
        }
    }

    pub fn into_parts(
        self,
    ) -> (
        function_identity::MachineFunctionIdentity,
        CallableEntryTransport,
    ) {
        (self.identity, self.transport)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostedProgramObject<Context> {
    context: Context,
    entry: EncodedHostedEntry,
    imports: EncodedImportProgram,
    relocations: Vec<RelocationKind>, // Parallel 1:1 with `entry.fixups`; zipped by `relocations()`.
}

impl<Context> HostedProgramObject<Context> {
    pub fn issue(
        _: ObjectPublisher,
        context: Context,
        entry: EncodedHostedEntry,
        imports: EncodedImportProgram,
        relocations: Vec<RelocationKind>,
    ) -> Self {
        Self {
            context,
            entry,
            imports,
            relocations,
        }
    }

    pub const fn context(&self) -> &Context {
        &self.context
    }

    pub const fn program(&self) -> &EncodedHostedEntry {
        &self.entry
    }

    pub const fn imports(&self) -> &EncodedImportProgram {
        &self.imports
    }

    pub fn relocations(&self) -> impl ExactSizeIterator<Item = (&EntryFixup, RelocationKind)> {
        self.entry
            .fixups
            .iter()
            .zip(self.relocations.iter().copied())
    }
}

pub struct PhysicalProgramObject<Context> {
    context: Context,
    bridge: NativeEntryBridge,
    switch: StackSwitch,
}

impl<Context> PhysicalProgramObject<Context> {
    pub fn issue(
        _: ObjectPublisher,
        context: Context,
        bridge: NativeEntryBridge,
        switch: StackSwitch,
    ) -> Self {
        Self {
            context,
            bridge,
            switch,
        }
    }

    pub fn into_parts(self) -> (Context, NativeEntryBridge, StackSwitch) {
        (self.context, self.bridge, self.switch)
    }
}
