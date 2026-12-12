//! Supply plain, immutable contents. Psi validates the declared views and
//! charges the retained backing to the Build invocation.
use semantic_vocabulary::{CanonicalStructuralPathSegment as Path, StructuralTypeId};
use terminal_interpreter::{
    TerminalBoundaryStorageValue, TerminalProgram, TerminalStorageContents,
    TerminalStructuralContents,
};
use terminal_psi::StructuralTypeShape;

pub(super) fn initial_values(
    program: &TerminalProgram<'_>,
    receiver: StructuralTypeId,
    arguments: &[String],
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
    let field = fields
        .iter()
        .find(|field| program.module().identities.text(field.identity) == Some("arguments"))
        .ok_or("Build receiver has no arguments field")?;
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
