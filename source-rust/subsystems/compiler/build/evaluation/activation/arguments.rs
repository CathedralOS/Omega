// Projects caller-supplied CLI arguments into initial immutable byte-view storage on `BuildPlan.arguments`.
use semantic_vocabulary::{CanonicalStructuralPathSegment as Path, StructuralTypeId};
use terminal_interpreter::{
    TerminalBoundaryStorageValue, TerminalProgram, TerminalStorageContents,
    TerminalStructuralContents,
};
use terminal_psi::StructuralTypeShape;

pub(super) fn initial_values(
    program: &TerminalProgram<'_>,
    receiver: StructuralTypeId,
    arguments: &[std::sync::Arc<str>],
) -> Result<Option<TerminalStructuralContents>, String> {
    if arguments.is_empty() {
        return Ok(None);
    }
    let Some(StructuralTypeShape::Record { fields, .. }) = program
        .structural_type(receiver)
        .map(|record| &record.shape)
    else {
        return Err("Build receiver is not a record".into());
    };
    let mut argument_fields = fields
        .iter()
        .filter(|field| program.module().identities.text(field.identity) == Some("arguments"));
    let Some(field) = argument_fields.next() else {
        return Err("Build receiver has no arguments field".into());
    };
    if argument_fields.next().is_some() {
        return Err("Build receiver has ambiguous `arguments` fields".into());
    }
    if field.relevance.is_erased() {
        return Err("Build receiver cannot carry an erased `arguments` field".into());
    }
    let mut values = Vec::with_capacity(arguments.len());
    for (index, argument) in arguments.iter().enumerate() {
        if argument.contains('\0') {
            return Err(format!("Build argument {index} cannot contain NUL"));
        }
        values.push(TerminalBoundaryStorageValue {
            path: vec![Path::FixedIndex(index as u64)],
            contents: TerminalStorageContents::Bytes(argument.as_bytes().into()),
        });
    }
    Ok(Some(TerminalStructuralContents {
        argument_index: 0,
        values: vec![TerminalBoundaryStorageValue {
            path: vec![Path::Field(field.id)],
            contents: TerminalStorageContents::Elements {
                length: values.len(),
                values: values.into(),
            },
        }],
    }))
}
