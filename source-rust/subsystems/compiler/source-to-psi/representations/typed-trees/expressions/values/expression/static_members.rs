use super::{Arena, ExpressionTable, StaticMachineApplicationHandle, StaticMachineArgument};
use crate::source_state::remapped;

impl ExpressionTable {
    /// Substitution rewrites member rows as well as the arguments themselves.
    /// Detach those rows before the caller mutates the working arguments.
    pub fn copy_static_machine_arguments_into(
        &mut self,
        application: StaticMachineApplicationHandle,
        destination: &mut Vec<StaticMachineArgument>,
    ) {
        destination.clear();
        destination.extend_from_slice(self.static_machine_application_arguments(application));
        for argument in destination {
            Self::copy_static_argument_members_in_place(
                &mut self.static_machine_arguments,
                None,
                argument,
            );
        }
    }

    pub fn copy_static_argument_from(
        &mut self,
        source: &Self,
        argument: &StaticMachineArgument,
    ) -> StaticMachineArgument {
        self.copy_static_argument_members(Some(source), argument)
    }

    pub fn copy_static_argument_from_self(
        &mut self,
        argument: &StaticMachineArgument,
    ) -> StaticMachineArgument {
        self.copy_static_argument_members(None, argument)
    }

    fn copy_static_argument_members(
        &mut self,
        source: Option<&Self>,
        argument: &StaticMachineArgument,
    ) -> StaticMachineArgument {
        let mut copied = argument.clone();
        Self::copy_static_argument_members_in_place(
            &mut self.static_machine_arguments,
            source.map(|table| &table.static_machine_arguments),
            &mut copied,
        );
        copied
    }

    pub(super) fn copy_static_argument_members_in_place(
        destination: &mut Arena<StaticMachineArgument>,
        source: Option<&Arena<StaticMachineArgument>>,
        argument: &mut StaticMachineArgument,
    ) {
        if let Some(application) = &mut argument.application {
            for nested in &mut application.arguments {
                Self::copy_static_argument_members_in_place(destination, source, nested);
            }
            if application.member.is_valid() {
                let mut copied_member = source
                    .unwrap_or(destination)
                    .try_get(application.member)
                    .expect("qualified static member belongs to its source expression table")
                    .clone();
                Self::copy_static_argument_members_in_place(
                    destination,
                    source,
                    &mut copied_member,
                );
                application.member = destination.insert(copied_member);
            }
        }
    }

    pub fn remap_static_argument_symbols<'scope>(
        &mut self,
        argument: &mut StaticMachineArgument,
        symbols: impl Into<crate::source_state::SymbolRebinding<'scope>>,
    ) {
        let symbols = symbols.into();
        argument.symbol = remapped(argument.symbol, symbols);
        if let Some(binding) = &mut argument.requirement_binding {
            binding.trait_symbol = remapped(binding.trait_symbol, symbols);
            binding.declaring_trait_symbol = remapped(binding.declaring_trait_symbol, symbols);
            binding.requirement_symbol = remapped(binding.requirement_symbol, symbols);
        }
        if let Some(application) = &mut argument.application {
            for argument in application.arguments.iter_mut() {
                self.remap_static_argument_symbols(argument, symbols);
            }
            if application.member.is_valid() {
                let mut member =
                    std::mem::take(self.static_member_mut(application.member).expect(
                        "qualified static member belongs to its receiving expression table",
                    ));
                self.remap_static_argument_symbols(&mut member, symbols);
                *self
                    .static_member_mut(application.member)
                    .expect("qualified static member remains in its receiving expression table") =
                    member;
            }
        }
    }
}

impl ExpressionTable {
    pub fn remap_static_arguments(
        &mut self,
        arguments: arena::HandleSpan<StaticMachineArgument>,
        symbols: crate::source_state::SymbolRebinding<'_>,
    ) {
        if arguments.is_empty() {
            return;
        }
        for handle in arguments.handles() {
            let slot = self.static_machine_arguments.get_mut(handle);
            if slot.application.is_none() {
                slot.symbol = remapped(slot.symbol, symbols);
                if let Some(binding) = &mut slot.requirement_binding {
                    binding.trait_symbol = remapped(binding.trait_symbol, symbols);
                    binding.declaring_trait_symbol =
                        remapped(binding.declaring_trait_symbol, symbols);
                    binding.requirement_symbol = remapped(binding.requirement_symbol, symbols);
                }
                continue;
            }
            let mut argument = std::mem::take(slot);
            self.remap_static_argument_symbols(&mut argument, symbols);
            *self.static_machine_arguments.get_mut(handle) = argument;
        }
    }

    pub fn remap_static_application_operands<'scope>(
        &mut self,
        handle: crate::source_state::static_applications::StaticMachineApplicationHandle,
        symbols: impl Into<crate::source_state::SymbolRebinding<'scope>>,
    ) {
        let symbols = symbols.into();
        let application = self.static_machine_application(handle);
        let arguments = application.arguments;
        let selected = application.selected_machine_arguments;
        if !arguments.is_empty() {
            self.remap_static_arguments(arguments, symbols.authored());
        }
        if !selected.is_empty() {
            self.remap_static_arguments(selected, symbols.execution());
        }
    }

    pub fn remap_static_binding_symbols<'scope>(
        &mut self,
        binding: &mut crate::source_state::static_applications::StaticMachineBinding,
        symbols: impl Into<crate::source_state::SymbolRebinding<'scope>>,
    ) {
        use crate::source_state::static_applications::StaticMachineBindingValue;
        let symbols = symbols.into();
        match &mut binding.value {
            StaticMachineBindingValue::Machine(argument)
            | StaticMachineBindingValue::Proof(argument)
            | StaticMachineBindingValue::Conformance(argument) => {
                self.remap_static_argument_symbols(argument, symbols)
            }
            StaticMachineBindingValue::RuntimeValue { subject, .. } => {
                *subject = remapped(*subject, symbols);
            }
            StaticMachineBindingValue::Type(_) | StaticMachineBindingValue::Const(_) => {}
        }
    }
}

impl super::TableCallExpression {
    pub fn request_static_arguments(&self) -> impl Iterator<Item = &StaticMachineArgument> {
        self.native_code_layout
            .iter()
            .map(|request| &request.operand)
            .chain(
                self.layout_query
                    .iter()
                    .filter_map(|request| request.type_operand()),
            )
            .chain(
                self.private_layout_operation
                    .iter()
                    .map(|request| &request.selected_slot),
            )
            .chain(
                self.installed_interrupt_operation
                    .iter()
                    .flat_map(|request| [&request.registrar, &request.timer_slot]),
            )
            .chain(self.quotient_operation.iter().flat_map(|request| {
                std::iter::once(&request.representative_operation).chain(
                    request
                        .theorem_evidence
                        .iter()
                        .map(|theorem| &theorem.application),
                )
            }))
    }

    pub fn request_static_arguments_mut(
        &mut self,
    ) -> impl Iterator<Item = &mut StaticMachineArgument> {
        if let Some(request) = &mut self.installed_interrupt_operation {
            request.prepared = None;
        }
        self.native_code_layout
            .iter_mut()
            .map(|request| &mut request.operand)
            .chain(
                self.layout_query
                    .iter_mut()
                    .filter_map(|request| request.type_operand_mut()),
            )
            .chain(
                self.private_layout_operation
                    .iter_mut()
                    .map(|request| &mut request.selected_slot),
            )
            .chain(
                self.installed_interrupt_operation
                    .iter_mut()
                    .flat_map(|request| [&mut request.registrar, &mut request.timer_slot]),
            )
            .chain(self.quotient_operation.iter_mut().flat_map(|request| {
                std::iter::once(&mut request.representative_operation).chain(
                    request
                        .theorem_evidence
                        .iter_mut()
                        .map(|theorem| &mut theorem.application),
                )
            }))
    }

    pub(crate) fn visit_static_arguments_mut(
        &mut self,
        mut visit: impl FnMut(&mut StaticMachineArgument),
    ) {
        for argument in &mut self.machine_arguments {
            visit(argument);
        }
        for argument in self.request_static_arguments_mut() {
            visit(argument);
        }
    }
}

impl crate::source_state::statement::TableCall {
    pub fn request_static_arguments(&self) -> impl Iterator<Item = &StaticMachineArgument> {
        self.installed_interrupt_operation
            .iter()
            .flat_map(|request| [&request.registrar, &request.timer_slot])
    }
    pub fn request_static_arguments_mut(
        &mut self,
    ) -> impl Iterator<Item = &mut StaticMachineArgument> {
        if let Some(request) = &mut self.installed_interrupt_operation {
            request.prepared = None;
        }
        self.installed_interrupt_operation
            .iter_mut()
            .flat_map(|request| [&mut request.registrar, &mut request.timer_slot])
    }
}
