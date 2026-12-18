// We bind execution entry points to sealed `ObjectArtifact` bodies. Each submodule owns one
// entry boundary: `physical_entry` binds incoming CPU and stack-switch requirements,
// `callable_entry_transport` pairs a callable entry bridge with the body's observed CPU
// footprint, `hosted_entry_storage`, `hosted_receiver`, and `hosted_unit_entry` synthesize and
// verify hosted process and receiver entry shims on x86-64 and AArch64, `foreign_adapter` emits
// standalone native foreign-call adapter images, and `private_entry_origin` carries the
// provenance of private function entries.
//
// `ObjectArtifact::original_bss` lives here because multiple hosted entry builders need to
// append an owned entry stack onto the body's existing BSS section. We require at most one BSS
// section so the stack offset and alignment extension are unambiguous.

impl crate::ObjectArtifact {
    fn original_bss(
        &self,
    ) -> Result<
        Option<(arena::Handle<native_object::SectionPlan>, usize, usize)>,
        diagnostics::Diagnostic,
    > {
        let mut sections = self
            .object
            .layout
            .sections
            .iter()
            .filter(|(_, section)| section.kind == native_object::SectionKind::Bss);
        let existing = sections
            .next()
            .map(|(handle, section)| (handle, section.size, section.alignment));
        if sections.next().is_some() {
            return Err(diagnostics::Diagnostic::error(
                "entry stack requires a unique BSS section",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed));
        }
        Ok(existing)
    }

    fn original_bss_bytes(&self) -> Result<u64, diagnostics::Diagnostic> {
        Ok(self.original_bss()?.map_or(0, |(_, size, _)| size as u64))
    }
}

#[path = "callable_entry_transport/callable_entry_transport.rs"]
pub(crate) mod callable_entry_transport;
pub(crate) mod foreign_adapter;
pub(crate) mod hosted_entry_storage;
#[path = "hosted_receiver/hosted_receiver.rs"]
pub(crate) mod hosted_receiver;
#[path = "hosted_unit_entry/hosted_unit_entry.rs"]
pub(crate) mod hosted_unit_entry;
#[path = "physical_entry/physical_entry.rs"]
pub(crate) mod physical_entry;
pub(crate) mod private_entry_origin;
