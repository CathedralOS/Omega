// Native locator commitment for prepared Build native-binding and native-export
// requests.
//
// When a Build machine commits `bind_native` or `export_native`, we authenticate
// the owned structural locator snapshot against its checked carrier schema,
// verify that observed snapshot paths are strictly ordered (so `ValueRef` can
// binary-search them), and validate the activation ticket against the original
// prepared source request. Before decoding into `NativeBindingLocator` or
// `ForeignExportCandidate`, we reserve retained storage and charge result
// custody against the invocation's evaluation account.

mod function_field;
mod locator;
use locator::{
    NativeLocatorCase, NativeLocatorValue, decode_foreign_export_locator, decode_native_locator,
};

use super::{TerminalBuildBindingAdapter, activation_ticket, lock_state};
use semantic_vocabulary::source_selections::ProductTarget;
use semantic_vocabulary::{CanonicalStructuralPathSegment as Path, IntegerSign, IntegerValue};
use source_compiler::publication::{
    TerminalBuildBindingOperation, TerminalBuildNativeLocatorKind, TerminalBuildValueShape,
};
use source_compiler::representations::declaration_selection::BuildOperation;
use source_compiler::representations::declaration_selection::BuildSelectionRequest;
use source_compiler::representations::declaration_selection::ExecutedBuildSelection;
use source_compiler::representations::declaration_selection::ExecutedNativeBinding;
use source_compiler::representations::declaration_selection::ExecutedNativeExport;
use terminal_interpreter::{
    TerminalBoundaryStorageBuffer, TerminalBoundaryStorageValue, TerminalEffect,
    TerminalEffectRejection, TerminalEffectResult, TerminalScalarValue, TerminalStorageContents,
};

impl TerminalBuildBindingAdapter {
    pub(super) fn commit_native(
        &self,
        effect: &TerminalEffect,
        buffers: &[TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        crate::build_execution::host::require_effect_owner(effect, &self.host.artifact)?;
        let refuse = TerminalEffectRejection::new;
        let TerminalEffect::BoundaryCall {
            arguments,
            structural_arguments,
            ..
        } = effect
        else {
            return Err(refuse("not a native Build effect"));
        };
        let call = self
            .host
            .calls
            .iter()
            .find(|call| {
                crate::build_execution::host::is_call_at(effect, call.site)
                    && matches!(
                        call.action,
                        TerminalBuildBindingOperation::BindNative
                            | TerminalBuildBindingOperation::ExportNative
                    )
            })
            .ok_or_else(|| refuse("native Build call has no exact source-issued context"))?;
        let BuildSelectionRequest::Declaration(request) = &call.request else {
            return Err(refuse("native Build call has no designated requirement"));
        };
        let is_export = call.action == TerminalBuildBindingOperation::ExportNative;
        let expected_operation = if is_export {
            BuildOperation::NativeExport
        } else {
            BuildOperation::NativeBinding
        };
        if request.operation != expected_operation {
            return Err(refuse(
                "native Build call disagrees with its designated operation",
            ));
        }
        let Some(source_compiler::publication::TerminalBuildBindingOperand::NativeLocator(schema)) =
            &call.operand
        else {
            return Err(refuse("native Build call lost its checked locator carrier"));
        };
        let snapshot =
            super::owned_binding_value(structural_arguments, buffers, schema.structural_type)?;
        if !snapshot.windows(2).all(|pair| pair[0].path < pair[1].path) {
            return Err(refuse(
                "native locator snapshot paths are duplicated or unordered",
            ));
        }
        let mut state = lock_state(&self.host.state).map_err(refuse)?;
        let (ticket, values) = activation_ticket(arguments, &[], &state, &call.request)?;
        let [
            TerminalScalarValue::Integer {
                value: IntegerValue::Unsigned(code),
                ..
            },
        ] = values
        else {
            return Err(refuse("native Build call needs its checked target value"));
        };
        let target = u64::try_from(*code)
            .ok()
            .and_then(ProductTarget::from_code)
            .ok_or_else(|| refuse("native Build call names an unknown catalog target"))?;
        let selecting_machine = call
            .selecting_machine
            .ok_or_else(|| refuse("native Build call lost its selecting machine"))?;
        let bytes = match schema.kind {
            TerminalBuildNativeLocatorKind::ForeignBinding { widths }
            | TerminalBuildNativeLocatorKind::ForeignExport { widths } => widths
                .into_iter()
                .try_fold(0u64, |total, width| total.checked_add(width)),
            TerminalBuildNativeLocatorKind::FunctionFieldBinding => {
                snapshot
                    .iter()
                    .try_fold(0u64, |total, cell| match &cell.contents {
                        TerminalStorageContents::Bytes(bytes) => {
                            total.checked_add(u64::try_from(bytes.len()).ok()?)
                        }
                        TerminalStorageContents::Scalar { .. }
                        | TerminalStorageContents::Case(_)
                        | TerminalStorageContents::Elements { .. } => Some(total),
                    })
            }
        }
        .ok_or_else(|| refuse("internal compiler error: native locator byte count overflowed"))?;
        let storage = self
            .host
            .account
            .as_ref()
            .map(|account| account.reserve_storage(1, bytes))
            .transpose()
            .map_err(|error| {
                TerminalEffectRejection::new(format!("native locator retained storage: {error}"))
            })?;
        let value = ValueRef {
            shape: &schema.shape,
            values: snapshot,
            path: Vec::new(),
        };
        let executed = match (is_export, &schema.kind) {
            (false, TerminalBuildNativeLocatorKind::ForeignBinding { widths }) => {
                let locator =
                    decode_native_locator(value, *widths).map_err(TerminalEffectRejection::new)?;
                ExecutedBuildSelection::Native(ExecutedNativeBinding {
                    request: request.clone(),
                    target,
                    locator,
                    selecting_machine,
                })
            }
            (false, TerminalBuildNativeLocatorKind::FunctionFieldBinding) => {
                let locator =
                    function_field::decode(&value).map_err(TerminalEffectRejection::new)?;
                ExecutedBuildSelection::Native(ExecutedNativeBinding {
                    request: request.clone(),
                    target,
                    locator,
                    selecting_machine,
                })
            }
            (true, TerminalBuildNativeLocatorKind::ForeignExport { widths }) => {
                let locator = decode_foreign_export_locator(value, *widths)
                    .map_err(TerminalEffectRejection::new)?;
                ExecutedBuildSelection::NativeExport(ExecutedNativeExport {
                    request: request.clone(),
                    target,
                    locator,
                    selecting_machine,
                })
            }
            _ => {
                return Err(refuse(
                    "native Build locator kind disagrees with its binding or export operation",
                ));
            }
        };
        state
            .executed
            .try_reserve(1)
            .map_err(|_| refuse("cannot retain native Build intent"))?;
        if storage.is_some() {
            state
                .native_storage
                .try_reserve(1)
                .map_err(|_| refuse("cannot retain native Build storage account"))?;
        }
        if let Some(account) = &self.host.account {
            account.charge_result_custody(1, bytes).map_err(|error| {
                TerminalEffectRejection::new(format!("native Build result custody: {error}"))
            })?;
        }
        state
            .executed
            .push(super::ActivationSelection::Final(executed));
        if let Some(storage) = storage {
            state.native_storage.push(storage);
        }
        state.pending[ticket] = None;
        Ok(TerminalEffectResult::Unit)
    }
}

#[derive(Clone)]
struct ValueRef<'value> {
    shape: &'value TerminalBuildValueShape,
    values: &'value [TerminalBoundaryStorageValue], // Strictly sorted by `path`, verified in `commit_native`.
    path: Vec<Path>,
}
impl<'value> ValueRef<'value> {
    fn observation(&self) -> Result<&'value TerminalStorageContents, String> {
        lookup_sorted_by(self.values, |value| {
            value.path.as_slice().cmp(self.path.as_slice())
        })
        .map(|index| &self.values[index].contents)
        .ok_or_else(|| "native locator snapshot omitted an actual semantic cell".to_owned())
    }

    fn decode_integer_contents(
        shape: &TerminalBuildValueShape,
        contents: &TerminalStorageContents,
    ) -> Result<i128, String> {
        let TerminalBuildValueShape::Scalar(expected) = shape else {
            return Err(
                "internal compiler error: native locator expected its checked integer type".into(),
            );
        };
        let TerminalStorageContents::Scalar {
            value: TerminalScalarValue::Integer { scalar_type, value },
            stored_scalar,
        } = contents
        else {
            return Err("native locator field did not observe an integer".into());
        };
        if *expected != semantic_vocabulary::ScalarType::Integer(*scalar_type)
            || *stored_scalar != *expected
        {
            return Err("native locator integer carrier drifted from its checked type".into());
        }
        match *value {
            IntegerValue::Signed(value) => Ok(value),
            IntegerValue::Unsigned(value) => i128::try_from(value)
                .map_err(|_| "native locator integer exceeds its semantic carrier".into()),
        }
    }
}
impl NativeLocatorValue for ValueRef<'_> {
    fn case(&self) -> Result<NativeLocatorCase<'_, Self>, String> {
        let shape = self.shape;
        let TerminalBuildValueShape::Sum { cases } = shape else {
            return Err("native locator expected its checked sum shape".into());
        };
        let TerminalStorageContents::Case(selected) = *self.observation()? else {
            return Err("native locator has no observed selected case".into());
        };
        let case = cases.iter().find(|case| case.id == selected).ok_or(
            "internal compiler error: native locator selected a variant outside its checked type",
        )?;
        Ok(NativeLocatorCase {
            name: &case.name,
            fields: case
                .fields
                .iter()
                .map(|field| {
                    let mut path = Vec::with_capacity(self.path.len() + 2);
                    path.extend_from_slice(&self.path);
                    path.push(Path::Case(selected));
                    path.push(Path::Field(field.id));
                    (
                        field.name.as_str(),
                        Self {
                            shape: &field.shape,
                            values: self.values,
                            path,
                        },
                    )
                })
                .collect(),
        })
    }
    fn integer(&self) -> Result<i128, String> {
        Self::decode_integer_contents(self.shape, self.observation()?)
    }
    fn bytes(&self, width: u64, label: &str) -> Result<Vec<u8>, String> {
        let TerminalBuildValueShape::Array { length, element } = self.shape else {
            return Err(format!(
                "internal compiler error: {label} does not have an owned fixed-byte array type"
            ));
        };
        if *length != width
            || !matches!(element.as_ref(), TerminalBuildValueShape::Scalar(semantic_vocabulary::ScalarType::Integer(carrier)) if carrier.bits() == Some(8) && carrier.sign() == IntegerSign::Unsigned && !carrier.is_address())
        {
            return Err(format!(
                "internal compiler error: {label} width or element type differs from its checked native binding"
            ));
        }
        let count =
            usize::try_from(width).map_err(|_| format!("{label} does not fit host storage"))?;
        if count == 0 {
            return Ok(Vec::new());
        }
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(count)
            .map_err(|_| format!("{label} allocation was refused"))?;
        let prefix_len = self.path.len();
        let mut probe_path = Vec::with_capacity(prefix_len + 1);
        probe_path.extend_from_slice(&self.path);
        probe_path.push(Path::FixedIndex(0));
        let first_pos = lookup_sorted_by(self.values, |value| {
            value.path.as_slice().cmp(probe_path.as_slice())
        })
        .ok_or_else(|| "native locator snapshot omitted an actual semantic cell".to_owned())?;
        for index in 0..width {
            let offset = index as usize;
            // Fixed-byte arrays are usually contiguous in the sorted snapshot; probe
            // `first_pos + offset` directly before falling back to binary search.
            let contents = match self.values.get(first_pos + offset) {
                Some(cell)
                    if cell.path.len() == prefix_len + 1
                        && cell.path[..prefix_len] == self.path[..]
                        && cell.path[prefix_len] == Path::FixedIndex(index) =>
                {
                    &cell.contents
                }
                _ => {
                    probe_path[prefix_len] = Path::FixedIndex(index);
                    let pos = lookup_sorted_by(self.values, |value| {
                        value.path.as_slice().cmp(probe_path.as_slice())
                    })
                    .ok_or_else(|| {
                        "native locator snapshot omitted an actual semantic cell".to_owned()
                    })?;
                    &self.values[pos].contents
                }
            };
            let value = Self::decode_integer_contents(element, contents)?;
            bytes.push(
                u8::try_from(value).map_err(|_| format!("{label} contains a value outside u8"))?,
            );
        }
        Ok(bytes)
    }
}

fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = slice.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search_by(compare)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerType, ScalarType, StructuralFieldId};

    #[test]
    fn bytes_extracts_contiguous_u8_array_from_sorted_snapshot() {
        let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let scalar = ScalarType::Integer(u8_ty);
        let field = StructuralFieldId::new(1).unwrap();
        let shape = TerminalBuildValueShape::Array {
            length: 4,
            element: std::sync::Arc::new(TerminalBuildValueShape::Scalar(scalar)),
        };
        let payload = b"exit";
        let values: Vec<_> = payload
            .iter()
            .enumerate()
            .map(|(i, &b)| TerminalBoundaryStorageValue {
                path: vec![Path::Field(field), Path::FixedIndex(i as u64)],
                contents: TerminalStorageContents::Scalar {
                    value: TerminalScalarValue::Integer {
                        scalar_type: u8_ty,
                        value: IntegerValue::Unsigned(u128::from(b)),
                    },
                    stored_scalar: scalar,
                },
            })
            .collect();
        let value_ref = ValueRef {
            shape: &shape,
            values: &values,
            path: vec![Path::Field(field)],
        };
        assert_eq!(value_ref.bytes(4, "symbol").unwrap(), b"exit");
    }
}
