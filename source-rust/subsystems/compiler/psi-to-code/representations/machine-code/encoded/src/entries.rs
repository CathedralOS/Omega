// Support module defining capability-gated wrappers for stage 11's encoded entry routines and fixed-activation calls consumed by stage 12.
use crate::issuer::EncodingIssuer;
use function_identity::MachineFunctionIdentity;
use machine_code::{
    fixed_activation::EncodedFixedActivationCall, hosted_entry::EncodedHostedEntry,
    import_code::EncodedImportProgram,
};
use physical_recipes::{
    callable_entry::CallableContext,
    native_entry_bridge::NativeEntryBridgeCode,
    native_foreign_bridge::{ForeignAdapterParts, NativeForeignBridgeCode},
    physical_stack_switch::StackSwitch,
};

/// Origin witness for fixed-activation routines issued by stage 11.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EncodingOrigin(());

pub const fn encoding_origin(_issuer: EncodingIssuer) -> EncodingOrigin {
    EncodingOrigin(())
}

/// The immutable local activation routine issued by selected-form encoding.
pub type IssuedFixedActivationCall = EncodedFixedActivationCall<EncodingOrigin>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableEntryTransport {
    context: CallableContext,
    bridge: Option<NativeEntryBridgeCode>,
}

impl CallableEntryTransport {
    pub const fn from_encoding(
        _issuer: EncodingIssuer,
        context: CallableContext,
        bridge: Option<NativeEntryBridgeCode>,
    ) -> Self {
        Self { context, bridge }
    }

    pub const fn context(&self) -> &CallableContext {
        &self.context
    }

    pub const fn bridge(&self) -> Option<&NativeEntryBridgeCode> {
        self.bridge.as_ref()
    }

    pub fn into_parts(self) -> (CallableContext, Option<NativeEntryBridgeCode>) {
        (self.context, self.bridge)
    }
}

pub struct EncodedPrivateEntry {
    identity: MachineFunctionIdentity,
    transport: CallableEntryTransport,
}

impl EncodedPrivateEntry {
    pub const fn from_encoding(
        _issuer: EncodingIssuer,
        identity: MachineFunctionIdentity,
        transport: CallableEntryTransport,
    ) -> Self {
        Self {
            identity,
            transport,
        }
    }

    pub fn into_parts(self) -> (MachineFunctionIdentity, CallableEntryTransport) {
        (self.identity, self.transport)
    }
}

pub struct EncodedForeignAdapter(
    ForeignAdapterParts<NativeForeignBridgeCode, EncodedImportProgram>,
);

impl EncodedForeignAdapter {
    pub const fn from_encoding(
        _issuer: EncodingIssuer,
        parts: ForeignAdapterParts<NativeForeignBridgeCode, EncodedImportProgram>,
    ) -> Self {
        Self(parts)
    }

    pub fn into_parts(self) -> ForeignAdapterParts<NativeForeignBridgeCode, EncodedImportProgram> {
        self.0
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedHostedProgramEntry<Context> {
    context: Context,
    program: EncodedHostedEntry,
    imports: EncodedImportProgram,
}

impl<Context> EncodedHostedProgramEntry<Context> {
    pub const fn from_encoding(
        _issuer: EncodingIssuer,
        context: Context,
        program: EncodedHostedEntry,
        imports: EncodedImportProgram,
    ) -> Self {
        Self {
            context,
            program,
            imports,
        }
    }

    pub fn into_parts(self) -> (Context, EncodedHostedEntry, EncodedImportProgram) {
        (self.context, self.program, self.imports)
    }

    pub const fn context(&self) -> &Context {
        &self.context
    }

    pub const fn program(&self) -> &EncodedHostedEntry {
        &self.program
    }

    pub const fn imports(&self) -> &EncodedImportProgram {
        &self.imports
    }
}

pub struct EncodedPhysicalEntry<Context> {
    context: Context,
    bridge: NativeEntryBridgeCode,
    switch: StackSwitch,
}

impl<Context> EncodedPhysicalEntry<Context> {
    pub const fn from_encoding(
        _issuer: EncodingIssuer,
        context: Context,
        bridge: NativeEntryBridgeCode,
        switch: StackSwitch,
    ) -> Self {
        Self {
            context,
            bridge,
            switch,
        }
    }

    pub fn into_parts(self) -> (Context, NativeEntryBridgeCode, StackSwitch) {
        (self.context, self.bridge, self.switch)
    }
}
