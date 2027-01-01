// Only the private primitives in the bundled x86 providers denote these
// operations. Ordinary boundary calls still require their selected supply.
use super::*;
use crate::body::DescriptorControlOperation as Control;
use language_core::ReferenceAccess;
use language_core::core_vocabulary::{
    CoreVocabulary, CoreVocabularyCatalog, SegmentSelectorOperation as Segment,
    TaskRegisterOperation as Task,
};
use language_core::descriptor_tables::{SegmentRegister, SegmentReload};
use std::sync::Arc;

impl BodyLowerer<'_, '_> {
    pub(super) fn descriptor_control(
        &mut self,
        handle: ExpressionHandle,
        arguments: &[Expression],
        source: SourceOrigin,
    ) -> Checked<Option<Control>> {
        let call = self.context.syntax.expressions.call(handle);
        let Some(symbol) = self
            .context
            .effective_expression_symbol(self.active_spec, handle)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        self.context
                            .effective_expression_symbol(self.active_spec, call.callee)
                    })
                    .flatten()
            })
        else {
            return Ok(None);
        };
        let Some(item) = self.context.item_for_symbol(symbol.raw()) else {
            return Ok(None);
        };
        let syntax_trees::item::Item::Machine(machine) = self.context.syntax.items.item(item)
        else {
            return Ok(None);
        };
        let origin = machine.name.source_span().source_id;
        let Some(file) = self
            .context
            .sources
            .and_then(|sources| sources.bundled_core_file(origin))
        else {
            return Ok(None);
        };
        let Some(
            primitive @ (CoreVocabulary::SegmentSelector(_) | CoreVocabulary::TaskRegister(_)),
        ) = CoreVocabularyCatalog::classify_bundled(file, machine.name.as_str(self.context.syntax))
        else {
            return Ok(None);
        };
        let caller = self.machine_id;
        let invalid =
            || Unserved::Call("invalid sealed descriptor control invocation").at_machine(caller);
        if !machine.boundary
            || call.target.source_span().source_id != origin
            || call.receiver.is_valid()
            || call.is_runtime_invoke
            || !call.evidence_arguments.is_empty()
            || call
                .operational_acknowledgement
                .has_waiting_acknowledgement()
        {
            return Err(invalid());
        }
        let (source_service, service) =
            super::super::authored_assembly::resolve_single_asm_service(
                self,
                super::super::context::IntrinsicService::MachineControl,
                source,
            )?;
        let read = |register| Control::ReadSegmentSelector {
            register,
            source_service,
            service,
        };
        let op = match (primitive, arguments) {
            (CoreVocabulary::TaskRegister(Task::Read), []) => Control::ReadTaskRegister {
                source_service,
                service,
            },
            (CoreVocabulary::SegmentSelector(Segment::ReadCode), []) => read(SegmentRegister::Code),
            (CoreVocabulary::SegmentSelector(Segment::ReadData), []) => read(SegmentRegister::Data),
            (CoreVocabulary::SegmentSelector(Segment::ReadExtra), []) => {
                read(SegmentRegister::Extra)
            }
            (CoreVocabulary::SegmentSelector(Segment::ReadStack), []) => {
                read(SegmentRegister::Stack)
            }
            (CoreVocabulary::SegmentSelector(Segment::ReadFs), []) => read(SegmentRegister::Fs),
            (CoreVocabulary::SegmentSelector(Segment::ReadGs), []) => read(SegmentRegister::Gs),
            (
                CoreVocabulary::SegmentSelector(kind @ (Segment::ReloadCode | Segment::ReloadData)),
                [gdt, selector, scratch],
            ) => {
                let (gdt, entries) = self.descriptor_gdt(gdt, 1)?;
                let kind = if kind == Segment::ReloadCode {
                    SegmentReload::Code
                } else {
                    SegmentReload::Data
                };
                Control::ReloadSegmentDescriptors {
                    source_service,
                    service,
                    kind,
                    entries,
                    gdt,
                    selector: self.descriptor_selector(selector)?,
                    scratch: self.descriptor_array(scratch, ReferenceAccess::Mutable, 8, 10)?,
                }
            }
            (
                CoreVocabulary::TaskRegister(Task::Activate),
                [gdt, task_state, selector, scratch],
            ) => {
                let (gdt, entries) = self.descriptor_gdt(gdt, 2)?;
                let task_state_access = ReferenceAccess::Shared;
                Control::ActivateTaskRegister {
                    source_service,
                    service,
                    entries,
                    gdt,
                    task_state_access,
                    task_state: self.descriptor_array(task_state, task_state_access, 8, 104)?,
                    selector: self.descriptor_selector(selector)?,
                    scratch: self.descriptor_array(scratch, ReferenceAccess::Mutable, 8, 10)?,
                }
            }
            _ => return Err(invalid()),
        };
        Ok(Some(op))
    }

    fn descriptor_selector(&self, value: &Expression) -> Checked<Arc<Expression>> {
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 16).expect("u16"));
        if value.result.and_then(ValueType::scalar) != Some(ty) {
            return Err(
                Unserved::Call("descriptor selector must be u16").at_machine(self.machine_id)
            );
        }
        Ok(Arc::new(value.clone()))
    }

    fn descriptor_gdt(&self, value: &Expression, min: u64) -> Checked<(Arc<Expression>, u16)> {
        let [(0, entries)] = self.context.active_const_overrides.as_slice() else {
            return Err(
                Unserved::Call("descriptor provider requires a closed GDT extent")
                    .at_machine(self.machine_id),
            );
        };
        if !(min..=8192).contains(entries) {
            return Err(
                Unserved::Call("descriptor GDT extent outside architecture limits")
                    .at_machine(self.machine_id),
            );
        }
        Ok((
            self.descriptor_array(value, ReferenceAccess::Mutable, 64, *entries)?,
            *entries as u16,
        ))
    }

    fn descriptor_array(
        &self,
        value: &Expression,
        required: ReferenceAccess,
        width: u16,
        count: u64,
    ) -> Checked<Arc<Expression>> {
        let invalid = || {
            Unserved::Call("descriptor argument has the wrong array shape or loan")
                .at_machine(self.machine_id)
        };
        let (place, access) = match &value.kind {
            ExpressionKind::Borrow { access, place, .. } => (place.clone(), *access),
            ExpressionKind::Slot(slot) if self.scope.borrowed_access(*slot).is_some() => (
                Arc::new(value.clone()),
                self.scope.borrowed_access(*slot).ok_or_else(invalid)?,
            ),
            _ => {
                let Some(ValueType::Record(id, ..)) = value.result else {
                    return Err(invalid());
                };
                let Some(StorageShape::Reference { access, .. }) =
                    self.context.records.get(id).map(|r| &r.shape)
                else {
                    return Err(invalid());
                };
                let access = match access {
                    terminal_psi::StructuralAccess::SharedBorrow => ReferenceAccess::Shared,
                    terminal_psi::StructuralAccess::MutableBorrow => ReferenceAccess::Mutable,
                    terminal_psi::StructuralAccess::WriteOnlyBorrow
                    | terminal_psi::StructuralAccess::Owned => return Err(invalid()),
                };
                (Arc::new(self.project_record(value.clone(), id).0), access)
            }
        };
        if access != required {
            return Err(invalid());
        }
        let Some(ValueType::Record(id, ..)) = place.result else {
            return Err(invalid());
        };
        let Some(StorageShape::FixedArray {
            element,
            qualification,
            length: terminal_psi::ArrayExtent::Literal(length),
        }) = self.context.records.get(id).map(|r| &r.shape)
        else {
            return Err(invalid());
        };
        let scalar = ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, width).map_err(|_| invalid())?,
        );
        if *length != count
            || super::collections::element_value_type_for_record(
                &self.context,
                *element,
                *qualification,
            ) != Some(ValueType::plain(scalar))
        {
            return Err(invalid());
        }
        Ok(place)
    }
}
