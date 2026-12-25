// Computes and verifies the canonical packed marshalling layout for task
// activation arguments.

use super::{TaskPlanDiagnostic, validate_alignment};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct TaskArgumentExtent {
    offset: u64, // Aligned byte offset within the marshalled argument image.
    bytes: u64,
    alignment: u64, // Nonzero power of two, bounded by `MAX_TASK_ARGUMENT_ALIGNMENT`.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct TaskArgumentLayout {
    bytes: u64, // Total bytes of the marshalled image, including interior and trailing padding.
    alignment: u64, // Widest field alignment, or 1 for an empty bundle.
    fields: Vec<TaskArgumentExtent>, // Per-argument placement in source parameter order.
}

impl TaskArgumentLayout {
    pub(super) fn try_new<E>(
        arguments: impl Iterator<Item = Result<(u64, u64), E>>,
        map_error: impl Fn(TaskPlanDiagnostic) -> E,
    ) -> Result<Self, E> {
        let (fields, bytes, alignment) = try_pack_task_argument_fields(arguments, map_error)?;
        Ok(Self {
            bytes,
            alignment,
            fields,
        })
    }

    pub(super) fn is_canonical(&self) -> Result<bool, TaskPlanDiagnostic> {
        let mut cursor = 0u64;
        let mut image_alignment = 1u64;
        for (index, field) in self.fields.iter().enumerate() {
            validate_alignment(field.alignment, &format!("task argument field {index}"))?;
            if field.alignment > MAX_TASK_ARGUMENT_ALIGNMENT {
                return Err(TaskPlanDiagnostic::new(format!(
                    "task argument field {index} alignment {} exceeds the marshalling \
                     bound {MAX_TASK_ARGUMENT_ALIGNMENT}",
                    field.alignment
                )));
            }
            image_alignment = image_alignment.max(field.alignment);
            // Bitmask rounding relies on `validate_alignment` ensuring a nonzero
            // power of two, while `checked_add` prevents wraparound near `u64::MAX`.
            let offset = cursor
                .checked_add(field.alignment - 1)
                .map(|padded| padded & !(field.alignment - 1))
                .ok_or_else(|| {
                    TaskPlanDiagnostic::new(format!(
                        "task argument field {index} offset overflows the marshalling image"
                    ))
                })?;
            if field.offset != offset {
                return Ok(false);
            }
            cursor = offset.checked_add(field.bytes).ok_or_else(|| {
                TaskPlanDiagnostic::new(format!(
                    "task argument field {index} extent overflows the marshalling image"
                ))
            })?;
        }
        let bytes = cursor
            .checked_add(image_alignment - 1)
            .map(|padded| padded & !(image_alignment - 1))
            .ok_or_else(|| TaskPlanDiagnostic("task argument image extent overflows".into()))?;
        Ok(self.bytes == bytes && self.alignment == image_alignment)
    }
}

const MAX_TASK_ARGUMENT_ALIGNMENT: u64 = 1 << 16;

fn try_pack_task_argument_fields<E>(
    arguments: impl Iterator<Item = Result<(u64, u64), E>>,
    map_error: impl Fn(TaskPlanDiagnostic) -> E,
) -> Result<(Vec<TaskArgumentExtent>, u64, u64), E> {
    let mut fields = Vec::with_capacity(arguments.size_hint().0);
    let mut cursor = 0u64;
    let mut image_alignment = 1u64;
    for (index, shape) in arguments.enumerate() {
        let (bytes, alignment) = shape?;
        validate_alignment(alignment, &format!("task argument field {index}"))
            .map_err(&map_error)?;
        if alignment > MAX_TASK_ARGUMENT_ALIGNMENT {
            return Err(map_error(TaskPlanDiagnostic::new(format!(
                "task argument field {index} alignment {alignment} exceeds the marshalling \
                 bound {MAX_TASK_ARGUMENT_ALIGNMENT}"
            ))));
        }
        image_alignment = image_alignment.max(alignment);
        let offset = cursor
            .checked_add(alignment - 1)
            .map(|padded| padded & !(alignment - 1))
            .ok_or_else(|| {
                map_error(TaskPlanDiagnostic::new(format!(
                    "task argument field {index} offset overflows the marshalling image"
                )))
            })?;
        fields.push(TaskArgumentExtent {
            offset,
            bytes,
            alignment,
        });
        cursor = offset.checked_add(bytes).ok_or_else(|| {
            map_error(TaskPlanDiagnostic::new(format!(
                "task argument field {index} extent overflows the marshalling image"
            )))
        })?;
    }
    let bytes = cursor
        .checked_add(image_alignment - 1)
        .map(|padded| padded & !(image_alignment - 1))
        .ok_or_else(|| {
            map_error(TaskPlanDiagnostic(
                "task argument image extent overflows".into(),
            ))
        })?;
    Ok((fields, bytes, image_alignment))
}
