/*
We represent immutable structured values (`BuildTimeValue`) exchanged across the
compile-time argument and result boundaries, together with exact recursive cell
and text-payload retained-size calculations (`retained_cell_count`,
`retained_text_byte_count`). Every value contributes one root cell, while struct
fields, case payloads, and array elements contribute their recursively retained
cells and text bytes.
*/

/*
Compile-time evaluation admission and result elaboration need a representation
that preserves deterministic field order and descriptor labels without coupling
to source program IRs, execution engines, host services, or backend layouts.
Keeping retained-size accounting on `BuildTimeValue` lets us measure result
custody in value cells and payload bytes directly, while keeping terminal work
metering inside the shared interpreter.
*/

/*
We depend only on the scalar vocabulary, `layout_plans`, and `record_storage`. Field and
variant labels remain pure result descriptors that issue no nominal identity or
host authority; source-bound callers join actual declaration handles before
admitting or executing these values.
*/

use semantic_vocabulary::{IeeeFloatFormat, IeeeFloatValue};

#[derive(Debug, Clone, PartialEq, record_storage::Record)]
pub enum BuildTimeValue {
    Unit,
    LayoutTarget(layout_plans::LayoutTargetFacts), // Compiler-issued opaque context; ordinary source constructors cannot issue it.
    Int(i64),
    Bool(bool),
    Float(IeeeFloatValue),
    UndeterminedNaN(IeeeFloatFormat), // Evaluation may transport this meaning, but cannot publish its bits.
    Text(Vec<u8>), // Text/byte content (Omega text is bytes that are only UTF-8 at domain boundaries).
    Struct {
        type_name: String,
        fields: Vec<(String, BuildTimeValue)>,
    },
    Case {
        variant: String,
        payload: Vec<(String, BuildTimeValue)>,
    },
    Array(Vec<BuildTimeValue>),
    /// An exact static machine selection: the selected declaration's owner,
    /// callable, and optional bound-requirement identities. It grants no
    /// execution authority; the receiving source owner resolves it to the one
    /// declaration it names.
    StaticCallable {
        owner: String,
        callable: String,
        requirement: Option<String>,
    },
}

impl BuildTimeValue {
    /// Computes `(retained_cell_count, retained_text_byte_count)` in a single
    /// iterative pass over the value tree without recursion stack growth.
    pub fn retained_counts(&self) -> Option<(u64, u64)> {
        let mut cells = 0u64;
        let mut text_bytes = 0u64;
        let mut stack = vec![self];
        while let Some(value) = stack.pop() {
            cells = cells.checked_add(1)?;
            match value {
                Self::Text(bytes) => {
                    text_bytes = text_bytes.checked_add(u64::try_from(bytes.len()).ok()?)?;
                }
                Self::StaticCallable {
                    owner,
                    callable,
                    requirement,
                } => {
                    let bytes = owner
                        .len()
                        .checked_add(callable.len())?
                        .checked_add(requirement.as_deref().map_or(0, str::len))?;
                    text_bytes = text_bytes.checked_add(u64::try_from(bytes).ok()?)?;
                }
                Self::LayoutTarget(facts) => {
                    text_bytes =
                        text_bytes.checked_add(u64::try_from(facts.profile.len()).ok()?)?;
                }
                Self::Struct { fields, .. }
                | Self::Case {
                    payload: fields, ..
                } => {
                    stack.reserve(fields.len());
                    for (_, child) in fields {
                        stack.push(child);
                    }
                }
                Self::Array(elements) => {
                    stack.extend(elements.iter());
                }
                Self::Unit
                | Self::Int(_)
                | Self::Bool(_)
                | Self::Float(_)
                | Self::UndeterminedNaN(_) => {}
            }
        }
        Some((cells, text_bytes))
    }

    pub fn retained_cell_count(&self) -> Option<u64> {
        let mut cells = 0u64;
        let mut stack = vec![self];
        while let Some(value) = stack.pop() {
            cells = cells.checked_add(1)?;
            match value {
                Self::Struct { fields, .. }
                | Self::Case {
                    payload: fields, ..
                } => {
                    stack.reserve(fields.len());
                    for (_, child) in fields {
                        stack.push(child);
                    }
                }
                Self::Array(elements) => {
                    stack.extend(elements.iter());
                }
                Self::LayoutTarget(_)
                | Self::Unit
                | Self::Int(_)
                | Self::Bool(_)
                | Self::Float(_)
                | Self::UndeterminedNaN(_)
                | Self::Text(_)
                | Self::StaticCallable { .. } => {}
            }
        }
        Some(cells)
    }

    pub fn retained_text_byte_count(&self) -> Option<u64> {
        let mut text_bytes = 0u64;
        let mut stack = vec![self];
        while let Some(value) = stack.pop() {
            match value {
                Self::Text(bytes) => {
                    text_bytes = text_bytes.checked_add(u64::try_from(bytes.len()).ok()?)?;
                }
                Self::StaticCallable {
                    owner,
                    callable,
                    requirement,
                } => {
                    let bytes = owner
                        .len()
                        .checked_add(callable.len())?
                        .checked_add(requirement.as_deref().map_or(0, str::len))?;
                    text_bytes = text_bytes.checked_add(u64::try_from(bytes).ok()?)?;
                }
                Self::LayoutTarget(facts) => {
                    text_bytes =
                        text_bytes.checked_add(u64::try_from(facts.profile.len()).ok()?)?;
                }
                Self::Struct { fields, .. }
                | Self::Case {
                    payload: fields, ..
                } => {
                    stack.reserve(fields.len());
                    for (_, child) in fields {
                        stack.push(child);
                    }
                }
                Self::Array(elements) => {
                    stack.extend(elements.iter());
                }
                Self::Unit
                | Self::Int(_)
                | Self::Bool(_)
                | Self::Float(_)
                | Self::UndeterminedNaN(_) => {}
            }
        }
        Some(text_bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::BuildTimeValue;
    use record_storage::{RecordLimits, decode, encode};

    #[test]
    fn structured_values_keep_their_cells_and_payload_bytes_through_storage() {
        let value = BuildTimeValue::Case {
            variant: "Settings".into(),
            payload: vec![(
                "rows".into(),
                BuildTimeValue::Array(vec![
                    BuildTimeValue::Text(vec![0, 0xff]),
                    BuildTimeValue::UndeterminedNaN(semantic_vocabulary::IeeeFloatFormat::Binary32),
                    BuildTimeValue::LayoutTarget(layout_plans::LayoutTargetFacts {
                        profile: "example".into(),
                        pointer_size: 8,
                        pointer_alignment: 8,
                        case_tag_size: 1,
                        case_tag_alignment: 1,
                        little_endian: true,
                    }),
                ]),
            )],
        };
        let encoded = encode(&value, RecordLimits::default()).unwrap();
        let restored: BuildTimeValue = decode(&encoded, RecordLimits::default()).unwrap();
        assert_eq!(restored, value);
        assert_eq!(restored.retained_cell_count(), Some(5));
        assert_eq!(restored.retained_text_byte_count(), Some(9));
        assert_eq!(restored.retained_counts(), Some((5, 9)));
    }
}
