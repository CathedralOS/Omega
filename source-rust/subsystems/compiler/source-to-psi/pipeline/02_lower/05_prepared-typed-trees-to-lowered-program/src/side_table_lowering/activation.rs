//! Publish sealed activation applications once the selected workers have checked declarations.
use super::context::SideTableContext;
use application_identity::{
    conformance_identity::MachineApplicationCommitment,
    type_identity::{
        compiler_type_identity,
        encoding::{atom, bare, byte_atom, compound},
        schema_region,
        vocabulary::{IndexForm, Label, NameForm, OwnerForm, TypeForm},
    },
};
use language_core::{
    bundled_files::{BundledFile, core_revision},
    sealed_intrinsics::ActivationOperation,
};
use terminal_psi::{
    BoundaryMachineResult, CheckedBoundaryExecution, CheckedMachineSpecialization,
    ClosedReachArgument as Argument, NominalDeclarationIdentity, StructuralFieldType,
    StructuralTypeShape, TerminalActivationStorage as Storage, TerminalModule,
};

fn storage(context: &SideTableContext<'_>, argument: u32) -> Option<Storage> {
    use syntax_trees::item::{DataMember, Item};
    let symbol = symbol_resolved_trees::side_table::SymbolId::new(
        prepared_source::side_table::decode_spec_symbol(argument)?,
    )?;
    let (owner, ordinal) = context.resolved.variant_owner(symbol)?;
    let syntax = context.syntax;
    let Item::Data(data) = syntax.items.item(context.item_for_symbol(owner.raw())?) else {
        return None;
    };
    if context
        .sources?
        .bundled_core_file(data.name.source_span().source_id)
        != Some(BundledFile::CoreTask)
        || data.name.as_str(syntax) != "ActivationStorage"
    {
        return None;
    }
    let variant = syntax
        .items
        .data_members(data.members)
        .iter()
        .filter_map(|member| match member {
            DataMember::Variant(variant) => Some(variant),
            _ => None,
        })
        .nth(ordinal as usize)?;
    if !syntax.items.data_payload_fields(variant.payload).is_empty() {
        return None;
    }
    match variant.name.as_str(syntax) {
        "Fixed" => Some(Storage::Fixed),
        "Split" => Some(Storage::Split),
        _ => None,
    }
}

fn application(name: &str, arguments: impl IntoIterator<Item = String>) -> String {
    let owner = compound(
        NameForm::Nominal,
        [bare(OwnerForm::Toolchain), atom(Label::Path, name)],
    );
    compound(
        TypeForm::Generic,
        std::iter::once(atom(Label::Name, &owner)).chain(arguments),
    )
}

pub(super) fn publish(
    context: &SideTableContext<'_>,
    module: &mut TerminalModule,
) -> Result<(), &'static str> {
    if context.activation_applications.is_empty() {
        return Ok(());
    }
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    for (boundary_id, arguments) in &context.activation_applications {
        let boundary = module
            .boundary_machine(*boundary_id)
            .ok_or("missing activation boundary")?;
        let checked = boundary
            .declaration
            .as_ref()
            .ok_or("missing activation declaration")?;
        let CheckedBoundaryExecution::OwnedActivation(operation) = checked.execution else {
            return Err("activation boundary changed execution");
        };
        let (name, plan) = match (operation, arguments.as_slice()) {
            (ActivationOperation::Prepare, [_, _, _, storage_argument]) => (
                "prepare",
                storage(context, *storage_argument)
                    .ok_or("activation needs a closed storage plan")?,
            ),
            (ActivationOperation::StepFixedProgress, [_, _, _]) => {
                ("step_fixed_progress", Storage::Fixed)
            }
            (ActivationOperation::StepFixed, [_, _, _]) => ("step_fixed", Storage::Fixed),
            _ => return Err("unexpected activation operands"),
        };
        let worker = context
            .callback_machine(arguments[2], arguments)
            .and_then(|machine| module.machine(machine))
            .and_then(|machine| machine.declaration.as_ref())
            .ok_or("activation needs a selected worker")?;
        let [input] = worker.parameter_types.as_slice() else {
            return Err("activation worker needs one argument");
        };
        let text = |index| identities.text(index).ok_or("missing activation identity");
        let argument = text(*input)?;
        let output = text(worker.result_type)?;
        let entry = compound(
            IndexForm::StaticApplication,
            [
                atom(IndexForm::ConstName, text(worker.machine.identity())?),
                atom(IndexForm::ConstName, text(worker.state.identity())?),
                atom(IndexForm::ConstName, text(worker.callable)?),
            ],
        );
        let value = plan.canonical_value().ok_or("missing activation plan")?;
        let index = value
            .index_identity()
            .ok_or("missing activation storage identity")?;
        let mut commitment = MachineApplicationCommitment::new(text(checked.source.callable)?)?;
        commitment.type_argument(argument)?;
        commitment.type_argument(output)?;
        commitment.machine_argument(text(worker.semantic_declaration)?)?;
        let mut operands = vec![
            Argument::Type(*input),
            Argument::Type(worker.result_type),
            Argument::Machine {
                identity: worker.semantic_declaration,
                contract_commitment: worker.contract,
            },
        ];
        let preparing = operation == ActivationOperation::Prepare;
        let (family, owner_family, field_name, forwarded) = if preparing {
            commitment.const_argument(&value)?;
            (
                "ActivationPreparation",
                "ReadyActivation",
                "toolchain::ActivationPreparation::Ready::owner",
                argument,
            )
        } else {
            (
                "ActivationStep",
                "SuspendedActivation",
                "toolchain::ActivationStep::Parked::owner",
                output,
            )
        };
        let BoundaryMachineResult::Structural(result) = &boundary.result else {
            return Err("activation must return a sum");
        };
        let result_id = result.structural_type;
        let result_type = module
            .structural_type(result_id)
            .ok_or("missing activation result")?;
        let StructuralTypeShape::Sum { cases } = &result_type.shape else {
            return Err("activation result needs cases");
        };
        let owner = cases
            .iter()
            .flat_map(|case| &case.fields)
            .find(|field| identities.text(field.declaration_identity) == Some(field_name))
            .ok_or("activation result lacks owner")?;
        let StructuralFieldType::Structural(owner_id) = owner.field_type else {
            return Err("activation needs structural owner");
        };
        let owner_type = |family| {
            application(
                family,
                [
                    schema_region(0),
                    argument.to_owned(),
                    output.to_owned(),
                    entry.clone(),
                    index.clone(),
                ],
            )
        };
        let owner_carrier = application(
            owner_family,
            [
                argument.to_owned(),
                output.to_owned(),
                entry.clone(),
                index.clone(),
            ],
        );
        let result_carrier = application(family, [forwarded.to_owned(), owner_carrier.clone()]);
        let owner_name = owner_type(owner_family);
        let result_name = application(
            family,
            [schema_region(0), forwarded.to_owned(), owner_name.clone()],
        );
        let parameters = if preparing {
            vec![
                argument.to_owned(),
                compound(
                    TypeForm::MutableReference,
                    [
                        compound(TypeForm::Slice, [compiler_type_identity("u8")]),
                        schema_region(0),
                    ],
                ),
            ]
        } else {
            vec![owner_type("ReadyActivation")]
        };
        if preparing {
            operands.push(Argument::Const(
                identities.intern(
                    &value
                        .application_identity()
                        .ok_or("missing activation application")?,
                ),
            ));
        }
        let mut nominal = |path: &str| {
            NominalDeclarationIdentity::new(identities.intern(&compound(
                NameForm::Nominal,
                [
                    byte_atom(OwnerForm::ToolchainSource, &core_revision::ACTIVATION),
                    atom(Label::Path, path),
                ],
            )))
        };
        let specialization = CheckedMachineSpecialization {
            capture: None,
            template: nominal(name),
            template_entry: nominal(&format!("{name}::entry")),
            template_callable: checked.source.callable,
            template_semantic_declaration: checked.source.semantic_declaration,
            commitment: commitment.finish(),
        };
        for (id, identity) in [(owner_id, &owner_carrier), (result_id, &result_carrier)] {
            let record = module
                .types
                .structural_types
                .iter_mut()
                .find(|record| record.id == id)
                .ok_or("missing activation carrier")?;
            record.identity = identities.intern(identity);
        }
        let checked = module
            .interfaces
            .boundary_machines
            .iter_mut()
            .find(|boundary| boundary.id == *boundary_id)
            .and_then(|boundary| boundary.declaration.as_mut())
            .ok_or("missing activation declaration")?;
        checked.method_arguments = operands;
        checked.source.specialization = Some(specialization);
        checked.source.parameter_types = parameters
            .iter()
            .map(|parameter| identities.intern(parameter))
            .collect();
        checked.source.result_type = identities.intern(&result_name);
    }
    module.identities = identities.build();
    Ok(())
}
