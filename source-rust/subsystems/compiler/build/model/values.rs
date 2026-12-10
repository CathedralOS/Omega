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
    fn leaf_text_bytes(&self) -> Option<u64> {
        match self {
            Self::Text(bytes) => u64::try_from(bytes.len()).ok(),
            Self::StaticCallable {
                owner,
                callable,
                requirement,
            } => {
                let bytes = owner
                    .len()
                    .checked_add(callable.len())?
                    .checked_add(requirement.as_deref().map_or(0, str::len))?;
                u64::try_from(bytes).ok()
            }
            Self::LayoutTarget(facts) => u64::try_from(facts.profile.len()).ok(),
            Self::Unit
            | Self::Int(_)
            | Self::Bool(_)
            | Self::Float(_)
            | Self::UndeterminedNaN(_)
            | Self::Struct { .. }
            | Self::Case { .. }
            | Self::Array(_) => Some(0),
        }
    }

    fn seed_children(&self) -> Option<Vec<&Self>> {
        match self {
            Self::Struct { fields, .. }
            | Self::Case {
                payload: fields, ..
            } if !fields.is_empty() => {
                let mut stack = Vec::with_capacity(fields.len());
                for (_, child) in fields {
                    stack.push(child);
                }
                Some(stack)
            }
            Self::Array(elements) if !elements.is_empty() => Some(elements.iter().collect()),
            _ => None,
        }
    }

    /// Computes `(retained_cell_count, retained_text_byte_count)` without heap
    /// allocation for trees up to depth 32, falling back to an explicit stack
    /// for deeper trees.
    #[inline]
    pub fn retained_counts(&self) -> Option<(u64, u64)> {
        const INLINE_VALUE_DEPTH: u8 = 32;

        #[cold]
        fn counts_iterative(root: &BuildTimeValue) -> Option<(u64, u64)> {
            let Some(mut stack) = root.seed_children() else {
                return Some((1, root.leaf_text_bytes()?));
            };
            let mut cells = 1u64;
            let mut text_bytes = 0u64;
            while let Some(value) = stack.pop() {
                cells = cells.checked_add(1)?;
                match value {
                    BuildTimeValue::Struct { fields, .. }
                    | BuildTimeValue::Case {
                        payload: fields, ..
                    } => {
                        stack.reserve(fields.len());
                        for (_, child) in fields {
                            stack.push(child);
                        }
                    }
                    BuildTimeValue::Array(elements) => {
                        stack.extend(elements.iter());
                    }
                    leaf => {
                        text_bytes = text_bytes.checked_add(leaf.leaf_text_bytes()?)?;
                    }
                }
            }
            Some((cells, text_bytes))
        }

        fn counts_bounded(value: &BuildTimeValue, depth: u8) -> Option<(u64, u64)> {
            if depth == 0 {
                return counts_iterative(value);
            }
            let next_depth = depth - 1;
            match value {
                BuildTimeValue::Struct { fields, .. }
                | BuildTimeValue::Case {
                    payload: fields, ..
                } => {
                    let mut cells = 1u64;
                    let mut text_bytes = 0u64;
                    for (_, child) in fields {
                        let (child_cells, child_bytes) = counts_bounded(child, next_depth)?;
                        cells = cells.checked_add(child_cells)?;
                        text_bytes = text_bytes.checked_add(child_bytes)?;
                    }
                    Some((cells, text_bytes))
                }
                BuildTimeValue::Array(elements) => {
                    let mut cells = 1u64;
                    let mut text_bytes = 0u64;
                    for child in elements {
                        let (child_cells, child_bytes) = counts_bounded(child, next_depth)?;
                        cells = cells.checked_add(child_cells)?;
                        text_bytes = text_bytes.checked_add(child_bytes)?;
                    }
                    Some((cells, text_bytes))
                }
                leaf => Some((1, leaf.leaf_text_bytes()?)),
            }
        }

        counts_bounded(self, INLINE_VALUE_DEPTH)
    }

    #[inline]
    pub fn retained_cell_count(&self) -> Option<u64> {
        const INLINE_VALUE_DEPTH: u8 = 32;

        #[cold]
        fn cells_iterative(root: &BuildTimeValue) -> Option<u64> {
            let Some(mut stack) = root.seed_children() else {
                return Some(1);
            };
            let mut cells = 1u64;
            while let Some(value) = stack.pop() {
                cells = cells.checked_add(1)?;
                match value {
                    BuildTimeValue::Struct { fields, .. }
                    | BuildTimeValue::Case {
                        payload: fields, ..
                    } => {
                        stack.reserve(fields.len());
                        for (_, child) in fields {
                            stack.push(child);
                        }
                    }
                    BuildTimeValue::Array(elements) => {
                        stack.extend(elements.iter());
                    }
                    BuildTimeValue::LayoutTarget(_)
                    | BuildTimeValue::Unit
                    | BuildTimeValue::Int(_)
                    | BuildTimeValue::Bool(_)
                    | BuildTimeValue::Float(_)
                    | BuildTimeValue::UndeterminedNaN(_)
                    | BuildTimeValue::Text(_)
                    | BuildTimeValue::StaticCallable { .. } => {}
                }
            }
            Some(cells)
        }

        fn cells_bounded(value: &BuildTimeValue, depth: u8) -> Option<u64> {
            if depth == 0 {
                return cells_iterative(value);
            }
            let next_depth = depth - 1;
            match value {
                BuildTimeValue::Struct { fields, .. }
                | BuildTimeValue::Case {
                    payload: fields, ..
                } => {
                    let mut cells = 1u64;
                    for (_, child) in fields {
                        cells = cells.checked_add(cells_bounded(child, next_depth)?)?;
                    }
                    Some(cells)
                }
                BuildTimeValue::Array(elements) => {
                    let mut cells = 1u64;
                    for child in elements {
                        cells = cells.checked_add(cells_bounded(child, next_depth)?)?;
                    }
                    Some(cells)
                }
                _ => Some(1),
            }
        }

        cells_bounded(self, INLINE_VALUE_DEPTH)
    }

    #[inline]
    pub fn retained_text_byte_count(&self) -> Option<u64> {
        const INLINE_VALUE_DEPTH: u8 = 32;

        #[cold]
        fn text_bytes_iterative(root: &BuildTimeValue) -> Option<u64> {
            let Some(mut stack) = root.seed_children() else {
                return root.leaf_text_bytes();
            };
            let mut text_bytes = 0u64;
            while let Some(value) = stack.pop() {
                match value {
                    BuildTimeValue::Struct { fields, .. }
                    | BuildTimeValue::Case {
                        payload: fields, ..
                    } => {
                        stack.reserve(fields.len());
                        for (_, child) in fields {
                            stack.push(child);
                        }
                    }
                    BuildTimeValue::Array(elements) => {
                        stack.extend(elements.iter());
                    }
                    leaf => {
                        text_bytes = text_bytes.checked_add(leaf.leaf_text_bytes()?)?;
                    }
                }
            }
            Some(text_bytes)
        }

        fn text_bytes_bounded(value: &BuildTimeValue, depth: u8) -> Option<u64> {
            if depth == 0 {
                return text_bytes_iterative(value);
            }
            let next_depth = depth - 1;
            match value {
                BuildTimeValue::Struct { fields, .. }
                | BuildTimeValue::Case {
                    payload: fields, ..
                } => {
                    let mut text_bytes = 0u64;
                    for (_, child) in fields {
                        text_bytes =
                            text_bytes.checked_add(text_bytes_bounded(child, next_depth)?)?;
                    }
                    Some(text_bytes)
                }
                BuildTimeValue::Array(elements) => {
                    let mut text_bytes = 0u64;
                    for child in elements {
                        text_bytes =
                            text_bytes.checked_add(text_bytes_bounded(child, next_depth)?)?;
                    }
                    Some(text_bytes)
                }
                leaf => leaf.leaf_text_bytes(),
            }
        }

        text_bytes_bounded(self, INLINE_VALUE_DEPTH)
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

    #[test]
    fn deep_nested_build_time_values_count_cells_and_bytes_across_inline_and_iterative_paths() {
        let mut value = BuildTimeValue::Text(b"leaf".to_vec());
        for depth in 0..80 {
            value = if depth % 2 == 0 {
                BuildTimeValue::Array(vec![value, BuildTimeValue::Text(b"ab".to_vec())])
            } else {
                BuildTimeValue::Struct {
                    type_name: "Node".into(),
                    fields: vec![("child".into(), value)],
                }
            };
        }
        // 1 root leaf + 80 wrappers + 40 sibling Text("ab") leaves = 121 cells.
        // 4 bytes ("leaf") + 40 * 2 bytes ("ab") = 84 bytes.
        assert_eq!(value.retained_cell_count(), Some(121));
        assert_eq!(value.retained_text_byte_count(), Some(84));
        assert_eq!(value.retained_counts(), Some((121, 84)));
    }
}
