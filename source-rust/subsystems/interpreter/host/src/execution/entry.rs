// Establishes hosted entry inputs from the selected target slot's checked
// private-RAM recipes or the launcher's Linux CLI argument list.

use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use published_runtime_input::RuntimeExecutionProvisions as TerminalRuntimeProvisions;
use terminal_interpreter::{
    TerminalBoundaryStorageValue, TerminalEstablishedErasedField, TerminalProgram,
    TerminalStorageContents, TerminalStructuralContents, TerminalStructuralInputs,
    TerminalStructuralValue,
};

use super::TerminalRuntimeError;

#[derive(Default)]
pub struct EstablishedEntry {
    contents: Vec<TerminalStructuralContents>,
    _staging: Option<EvaluationStorageLease>, // Held for the lifetime of `contents` to charge transient host projection under containment.
    arguments: Vec<TerminalStructuralValue>,
    zero_initialized: Vec<u32>,
    erased_fields: Vec<TerminalEstablishedErasedField>,
    private_entry_ram: Vec<psi_entry_memory::CheckedPrivateEntryRamRecipe>,
    establishments: Vec<terminal_semantics::entry_values::TerminalAccessViewEstablishment>,
}

impl EstablishedEntry {
    pub fn inputs(&self) -> TerminalStructuralInputs<'_> {
        TerminalStructuralInputs {
            arguments: &self.arguments,
            contents: &self.contents,
            zero_initialized_arguments: &self.zero_initialized,
            established_erased_fields: &self.erased_fields,
            private_entry_ram: &self.private_entry_ram,
            access_view_establishments: &self.establishments,
            ..TerminalStructuralInputs::default()
        }
    }
}

pub fn establish<S: AsRef<str>>(
    program: &TerminalProgram,
    installation: &terminal_interpreter::TerminalRuntimeSupplies,
    provisions: Option<&TerminalRuntimeProvisions>,
    guest_arguments: &[S],
    account: Option<&EvaluationInvocationAccount>,
) -> Result<EstablishedEntry, TerminalRuntimeError> {
    let recipes = provisions
        .map(|provisions| provisions.private_entry_ram())
        .unwrap_or_default();
    match provisions.map(|provisions| provisions.target_slot().schema) {
        Some(target::ProgramEntrySchema::LinuxCliApplication) => {
            if !recipes.is_empty() {
                return Err(TerminalRuntimeError::InvalidProvision(
                    "Linux CLI entry has unexpected private RAM recipes",
                ));
            }
            return establish_linux_cli(program, installation, guest_arguments, account);
        }
        None | Some(target::ProgramEntrySchema::HostedApplication) => {}
        Some(_) => {
            return Err(TerminalRuntimeError::missing(
                "program-entry-arrival-values",
                "this isolated runtime establishes hosted application arrivals",
            ));
        }
    }
    establish_private_entry_ram(program, installation, recipes)
}

/// Install a single immutable roster only for the selected Linux CLI entry.
fn establish_linux_cli<S: AsRef<str>>(
    program: &TerminalProgram,
    installation: &terminal_interpreter::TerminalRuntimeSupplies,
    arguments: &[S],
    account: Option<&EvaluationInvocationAccount>,
) -> Result<EstablishedEntry, TerminalRuntimeError> {
    use semantic_vocabulary::CanonicalStructuralPathSegment as Path;
    use terminal_psi::{StructuralAccess, StructuralTypeShape};

    let invalid = TerminalRuntimeError::InvalidProvision(
        "Linux CLI entry requires one shared list of shared byte slices",
    );
    let entry = program
        .entry_installed(installation)
        .map_err(TerminalRuntimeError::Requirements)?;
    let [parameter] = entry.structural_parameters else {
        return Err(invalid);
    };
    let Some(StructuralTypeShape::ElementView {
        element,
        access: None | Some(StructuralAccess::SharedBorrow),
    }) = program
        .structural_type(parameter.structural_type)
        .map(|declaration| &declaration.shape)
    else {
        return Err(invalid);
    };
    if !entry.scalar_parameters.is_empty()
        || entry.access_view_inputs().next().is_some()
        || parameter.access != StructuralAccess::SharedBorrow
        || !program
            .structural_type(*element)
            .is_some_and(|declaration| declaration.shape.is_shared_readable_byte_view())
    {
        return Err(invalid);
    }
    // The contents binder separately charges the guest's retained byte storage
    // and element roster. Reserve the transient host projection before copying.
    let staging = if let Some(account) = account {
        let row_bytes = size_of::<TerminalBoundaryStorageValue>() + size_of::<Path>();
        let bytes = arguments
            .iter()
            .try_fold(0usize, |total, arg| {
                total
                    .checked_add(row_bytes)?
                    .checked_add(arg.as_ref().len())
            })
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or(TerminalRuntimeError::InvalidProvision(
                "Linux CLI argument storage is too large",
            ))?;
        Some(
            account
                .reserve_storage(0, bytes)
                .map_err(terminal_interpreter::TerminalInterpretError::Storage)
                .map_err(TerminalRuntimeError::Requirements)?,
        )
    } else {
        None
    };
    let values = arguments
        .iter()
        .enumerate()
        .map(|(index, text)| TerminalBoundaryStorageValue {
            path: vec![Path::FixedIndex(index as u64)],
            contents: TerminalStorageContents::Bytes(text.as_ref().as_bytes().into()),
        })
        .collect();
    let root = TerminalStructuralValue::minted(
        parameter.place.get(),
        parameter.structural_type,
        Vec::new(),
    );
    Ok(EstablishedEntry {
        arguments: vec![root],
        contents: vec![TerminalStructuralContents {
            argument_index: 0,
            values: vec![TerminalBoundaryStorageValue {
                path: Vec::new(),
                contents: TerminalStorageContents::Elements {
                    length: arguments.len(),
                    values,
                },
            }],
        }],
        _staging: staging,
        ..Default::default()
    })
}

/// Establish host-owned entry backing for an explicitly installed or embedded
/// entry from checked private-RAM recipes.
pub fn establish_private_entry_ram(
    program: &TerminalProgram,
    installation: &terminal_interpreter::TerminalRuntimeSupplies,
    recipes: &[psi_entry_memory::CheckedPrivateEntryRamRecipe],
) -> Result<EstablishedEntry, TerminalRuntimeError> {
    let entry = program
        .entry_installed(installation)
        .map_err(TerminalRuntimeError::Requirements)?;
    if !entry.scalar_parameters.is_empty() || entry.access_view_inputs().count() != recipes.len() {
        return Err(TerminalRuntimeError::missing(
            "program-entry-arrival-values",
            "isolated hosted entry does not supply scalar arguments or borrowed access-view inputs",
        ));
    }
    let parameter_count = entry.structural_parameters.len();
    let mut recipe_index_by_ordinal = vec![None; parameter_count];
    for (recipe_index, recipe) in recipes.iter().enumerate() {
        let ordinal = recipe.input().runtime_position as usize;
        if let Some(slot) = recipe_index_by_ordinal.get_mut(ordinal)
            && slot.is_none()
        {
            *slot = Some(recipe_index);
        }
    }
    let mut arguments = Vec::with_capacity(parameter_count);
    let mut establishments = Vec::with_capacity(parameter_count);
    for (ordinal, parameter) in entry.structural_parameters.iter().enumerate() {
        let recipe_index =
            recipe_index_by_ordinal[ordinal].ok_or(TerminalRuntimeError::InvalidProvision(
                "entry parameter has no checked private RAM construction",
            ))?;
        let recipe = &recipes[recipe_index];
        if recipe.terminal() != program.terminal_psi()
            || recipe.input().machine != entry.machine
            || recipe.correspondence().carrier != parameter.structural_type
        {
            return Err(TerminalRuntimeError::InvalidProvision(
                "private entry RAM recipe differs from its actual invocation",
            ));
        }
        let (original_identity, descriptor_identity) =
            psi_entry_memory::private_entry_ram_identity_pair(program.module(), recipe_index)
                .ok_or(TerminalRuntimeError::InvalidProvision(
                    "private entry RAM identity namespace is exhausted",
                ))?;
        arguments.push(TerminalStructuralValue::minted(
            descriptor_identity,
            parameter.structural_type,
            Vec::new(),
        ));
        establishments.push(
            terminal_semantics::entry_values::TerminalAccessViewEstablishment {
                input: recipe.input().clone(),
                referent: TerminalStructuralValue::minted(
                    original_identity,
                    recipe.schema(),
                    Vec::new(),
                ),
            },
        );
    }
    Ok(EstablishedEntry {
        arguments,
        establishments,
        private_entry_ram: recipes.to_vec(),
        ..Default::default()
    })
}
