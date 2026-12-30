// Unit tests for packed scalar-array lane ops, live-storage metering, resident
// cell detachment, and wire snapshot serialization.

use super::*;
use crate::boundary::effects::TerminalEffectRejection;
use build_model::accounting::BuildEvaluationSponsor;
use build_model::contracts::{
    BuildEvaluationSponsorLimits, EvaluationAccountingError, EvaluationMeasurementIdentity,
    EvaluationResource, TerminalStorageScheduleIdentity,
};
use record_storage::{RecordLimits, decode, encode};
use semantic_vocabulary::IntegerType;

#[test]
fn packed_integer_lanes_wrap_shift_shuffle_and_clip_independently() {
    use semantic_vocabulary::{PackedIntegerBinaryOperation::*, PackedIntegerUnaryOperation::*};
    let left = [i16::MAX, i16::MIN, -3, -1, 0, 1, 254, 256];
    let right = [1, 1, -3, 2, 4, 8, 16, 32];
    assert_eq!(
        packed_binary_lanes(WrappingAddI16x8, left, right).unwrap(),
        [i16::MIN, -32767, -6, 1, 4, 9, 270, 288]
    );
    assert_eq!(
        packed_binary_lanes(WrappingSubI16x8, left, right).unwrap(),
        [32766, i16::MAX, 0, -3, -4, -7, 238, 224]
    );
    assert_eq!(
        packed_binary_lanes(
            ShuffleI16x8 {
                lanes: [15, 0, 15, 1, 10, 5, 8, 7]
            },
            left,
            right
        )
        .unwrap(),
        [32, i16::MAX, 32, i16::MIN, -3, 1, 1, 256]
    );
    assert!(packed_binary_lanes(ShuffleI16x8 { lanes: [16; 8] }, left, right).is_err());
    assert_eq!(
        packed_unary_lanes(ShiftRightArithmeticI16x8 { count: 1 }, left).unwrap(),
        [16383, -16384, -2, -1, 0, 0, 127, 128]
    );
    assert_eq!(
        packed_unary_lanes(ShiftRightArithmeticI16x8 { count: 15 }, left).unwrap(),
        [0, -1, -1, -1, 0, 0, 0, 0]
    );
    assert!(packed_unary_lanes(ShiftRightArithmeticI16x8 { count: 16 }, left).is_err());
    let bytes = [255, 0, 0, 0, 0, 1, 254, 255];
    assert_eq!(
        packed_unary_lanes(NarrowI16x8ToU8x8Saturating, left).unwrap(),
        bytes
    );
    assert_eq!(packed_unary_lanes(WidenU8x8ToI16x8, bytes).unwrap(), bytes);
    assert_eq!(
        packed_unary_lanes(LoadI16x4ZeroExtend, left).unwrap(),
        [i16::MAX, i16::MIN, -3, -1, 0, 0, 0, 0]
    );
    assert_eq!(
        packed_unary_lanes(WidenU8x4ToI16x8, [10, 200, 255, 0, 99, 99, 99, 99]).unwrap(),
        [10, 200, 255, 0, 0, 0, 0, 0]
    );
    assert_eq!(
        packed_unary_lanes(NarrowI16x8ToU8x4Saturating, left).unwrap(),
        [255, 0, 0, 0, 0, 0, 0, 0]
    );
}

fn sponsor(cells: u64) -> BuildEvaluationSponsor {
    BuildEvaluationSponsor::new_with_measurement(
        BuildEvaluationSponsorLimits::new(100, 8, 2, 2, cells, 100, 100, 100).unwrap(),
        EvaluationMeasurementIdentity::TerminalPsi {
            work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
            storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
        },
    )
    .unwrap()
}

fn funded(
    cells: u64,
) -> (
    BuildEvaluationSponsor,
    build_model::accounting::EvaluationInvocationAccount,
) {
    let sponsor = sponsor(cells);
    let account = sponsor
        .begin_invocation(sponsor.measurement(), 100)
        .unwrap();
    (sponsor, account)
}

fn packed_bools(
    account: Option<&build_model::accounting::EvaluationInvocationAccount>,
) -> PackedScalarArrayValue {
    PackedScalarArrayValue::collect(
        StructuralTypeId::new(1).unwrap(),
        Vec::new(),
        2,
        [
            TerminalScalarValue::BooleanBits(false, semantic_vocabulary::BooleanWidth::BYTE),
            TerminalScalarValue::BooleanBits(false, semantic_vocabulary::BooleanWidth::BYTE),
        ]
        .map(Ok),
        account,
    )
    .unwrap()
}

fn assert_live_storage_exhausted<T>(result: Result<T, TerminalInterpretError>) {
    assert!(matches!(
        result,
        Err(TerminalInterpretError::Storage(
            EvaluationAccountingError::BudgetExhausted(EvaluationResource::LiveStorage)
        ))
    ));
}

#[test]
fn payload_is_funded_before_reading_elements_and_refusal_preserves_inspection() {
    let (sponsor, account) = funded(2);
    let mut value = packed_bools(Some(&account));
    let inspected = value.clone();
    assert_eq!(sponsor.live_storage_cells(), 2);
    assert_live_storage_exhausted(value.set_element(
        0,
        TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE),
    ));
    assert_eq!(value.elements().unwrap(), inspected.elements().unwrap());
    assert_eq!(sponsor.live_storage_cells(), 2);
    assert!(value.snapshot().is_err());
    let consumed = std::cell::Cell::new(false);
    assert!(
        ScalarArrayStorage::collect(
            1,
            std::iter::once_with(|| {
                consumed.set(true);
                Ok(TerminalScalarValue::BooleanBits(
                    true,
                    semantic_vocabulary::BooleanWidth::BYTE,
                ))
            }),
            Some(&account),
        )
        .is_err()
    );
    assert!(
        !consumed.get(),
        "refusal must precede payload evaluation/allocation"
    );
    drop(inspected);
    value
        .set_element(
            0,
            TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE),
        )
        .unwrap();
    assert_eq!(sponsor.live_storage_cells(), 2, "unique writes do not copy");
    drop(value);
    assert_eq!(sponsor.live_storage_cells(), 0);
}

#[test]
fn snapshots_and_detached_writes_own_their_overlap_until_last_observation() {
    let (sponsor, account) = funded(4);
    let mut value = packed_bools(Some(&account));
    value.storage_identity = Some(7);
    let copied = value.snapshot().unwrap();
    assert_eq!(copied.storage_identity, None);
    assert_eq!(copied.elements(), value.elements().unwrap());
    assert_eq!(sponsor.live_storage_cells(), 4);
    drop(copied);
    let inspected = value.clone();
    value
        .set_element(
            0,
            TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE),
        )
        .unwrap();
    assert_eq!(value.storage_identity, Some(7));
    assert_eq!(
        inspected.elements().unwrap(),
        [
            TerminalScalarValue::BooleanBits(false, semantic_vocabulary::BooleanWidth::BYTE),
            TerminalScalarValue::BooleanBits(false, semantic_vocabulary::BooleanWidth::BYTE),
        ]
    );
    assert_eq!(sponsor.live_storage_cells(), 4);
    assert_eq!(sponsor.peak_live_cells(), 4);
    drop(value);
    assert_eq!(sponsor.live_storage_cells(), 2);
    drop(inspected);
    assert_eq!(sponsor.live_storage_cells(), 0);
}

#[test]
fn empty_and_incomplete_payloads_do_not_leak_reservations() {
    let (sponsor, account) = funded(2);
    let empty = ScalarArrayStorage::<TerminalScalarValue>::collect(0, [], Some(&account)).unwrap();
    assert!(empty.elements().is_empty());
    assert_eq!(sponsor.live_storage_cells(), 0);
    assert!(ScalarArrayStorage::<TerminalScalarValue>::collect(2, [], Some(&account)).is_err());
    assert_eq!(sponsor.live_storage_cells(), 0);
    assert!(
        ScalarArrayStorage::collect(
            0,
            [Ok(TerminalScalarValue::BooleanBits(
                false,
                semantic_vocabulary::BooleanWidth::BYTE
            ))],
            Some(&account)
        )
        .is_err()
    );
    assert_eq!(sponsor.live_storage_cells(), 0);
}

#[derive(Debug)]
struct OriginalCell {
    value: std::cell::RefCell<TerminalScalarValue>,
    faulted: std::cell::Cell<bool>,
}

impl crate::storage::scalar_storage::TerminalScalarBacking for OriginalCell {
    fn read(&self) -> Result<TerminalScalarValue, TerminalEffectRejection> {
        if self.faulted.get() {
            return Err(TerminalEffectRejection::new("original cell unavailable"));
        }
        Ok(self.value.borrow().clone())
    }

    fn write(&self, value: TerminalScalarValue) -> Result<(), TerminalEffectRejection> {
        if self.faulted.get() {
            return Err(TerminalEffectRejection::new("original cell unavailable"));
        }
        *self.value.borrow_mut() = value;
        Ok(())
    }
}

fn byte(value: u8) -> TerminalScalarValue {
    TerminalScalarValue::Integer {
        scalar_type: IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8).unwrap(),
        value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(value)),
    }
}

fn original(value: u8) -> std::rc::Rc<OriginalCell> {
    std::rc::Rc::new(OriginalCell {
        value: std::cell::RefCell::new(byte(value)),
        faulted: std::cell::Cell::new(false),
    })
}

fn array_with(
    account: Option<&build_model::accounting::EvaluationInvocationAccount>,
) -> PackedScalarArrayValue {
    PackedScalarArrayValue::collect(
        StructuralTypeId::new(1).unwrap(),
        Vec::new(),
        2,
        [Ok(byte(7)), Ok(byte(1))],
        account,
    )
    .unwrap()
}

fn resident_array() -> (PackedScalarArrayValue, std::rc::Rc<OriginalCell>) {
    let mut value = array_with(None);
    let home = original(7);
    let handle = crate::TerminalScalarBackingHandle::from_external_rc(home.clone());
    value
        .install_resident(0, ScalarCell::resident(byte(7), handle).unwrap())
        .unwrap();
    (value, home)
}

#[test]
fn resident_mutation_detaches_local_cells_but_preserves_the_original_endpoint() {
    let (mut value, home) = resident_array();
    value.storage_identity = Some(19);
    let snapshot = value.snapshot().unwrap();
    let inspected = value.clone();
    value.set_element(0, byte(4)).unwrap();
    value.set_element(1, byte(9)).unwrap();
    assert_eq!(value.storage_identity, Some(19));
    assert_eq!(snapshot.storage_identity, None);
    assert_eq!(snapshot.elements(), [byte(7), byte(1)]);
    assert_eq!(inspected.elements().unwrap(), [byte(4), byte(1)]);
    assert_eq!(value.elements().unwrap(), [byte(4), byte(9)]);
    assert_eq!(value.cell(0), inspected.cell(0));
    home.value.replace(byte(23));
    assert_eq!(value.element(0).unwrap(), Some(byte(23)));
    assert_eq!(inspected.element(0).unwrap(), Some(byte(23)));
    assert_eq!(snapshot.elements()[0], byte(7));
    assert_eq!(value.element(2).unwrap(), None);
    assert!(value.set_element(2, byte(1)).is_err());
    assert!(
        value
            .set_element(
                0,
                TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE)
            )
            .is_err()
    );
    assert_eq!(home.value.borrow().clone(), byte(23));
}

#[test]
fn resident_installation_cannot_redirect_or_change_an_established_cell() {
    let mut value = array_with(None);
    let home = original(7);
    let handle = crate::TerminalScalarBackingHandle::from_external_rc(home.clone());
    assert!(
        value
            .install_resident(0, ScalarCell::Local(byte(7)))
            .is_err()
    );
    assert!(
        value
            .install_resident(
                0,
                ScalarCell::resident(
                    byte(9),
                    crate::TerminalScalarBackingHandle::from_external_rc(original(9)),
                )
                .unwrap(),
            )
            .is_err()
    );
    let resident = ScalarCell::resident(byte(7), handle).unwrap();
    value.install_resident(0, resident.clone()).unwrap();
    value.install_resident(0, resident).unwrap();
    assert!(
        value
            .install_resident(
                0,
                ScalarCell::resident(
                    byte(7),
                    crate::TerminalScalarBackingHandle::from_external_rc(original(7)),
                )
                .unwrap(),
            )
            .is_err()
    );
    value.set_element(0, byte(31)).unwrap();
    assert_eq!(home.value.borrow().clone(), byte(31));
}

#[test]
fn resident_preflight_funds_detachment_without_publishing_contents() {
    let (sponsor, account) = funded(4);
    let mut value = array_with(Some(&account));
    let inspected = value.clone();
    let home = original(7);
    let handle = crate::TerminalScalarBackingHandle::from_external_rc(home.clone());
    let resident = ScalarCell::resident(byte(7), handle).unwrap();
    value.prepare_resident_install(0, &resident).unwrap();
    assert_eq!(sponsor.live_storage_cells(), 4);
    assert!(matches!(value.cell(0), Some(ScalarCell::Local(_))));
    assert!(matches!(inspected.cell(0), Some(ScalarCell::Local(_))));
    assert_eq!(value.elements().unwrap(), inspected.elements().unwrap());
    value.install_resident(0, resident).unwrap();
    assert_eq!(sponsor.live_storage_cells(), 4);
    home.value.replace(byte(47));
    assert_eq!(value.element(0).unwrap(), Some(byte(47)));
    assert_eq!(inspected.element(0).unwrap(), Some(byte(7)));
    let further_inspection = value.clone();
    let same_resident = value.cell(0).unwrap().clone();
    assert_live_storage_exhausted(value.prepare_resident_install(0, &same_resident));
    assert_eq!(value.cell(0), further_inspection.cell(0));
    assert_eq!(value.element(0).unwrap(), Some(byte(47)));
    assert_eq!(sponsor.live_storage_cells(), 4);
    drop((further_inspection, inspected, value));
    assert_eq!(sponsor.live_storage_cells(), 0);
}

#[test]
fn retained_packed_cells_keep_the_scalar_wire_format_and_decode_as_local_snapshots() {
    let (value, home) = resident_array();
    home.value.replace(byte(37));
    let limits = RecordLimits::default();
    let portable = value.snapshot().unwrap();
    let encoded = encode(portable.elements.as_ref(), limits).unwrap();
    assert_eq!(encoded, encode(&vec![byte(37), byte(1)], limits).unwrap());
    let restored: ScalarArrayStorage<TerminalScalarValue> = decode(&encoded, limits).unwrap();
    home.value.replace(byte(41));
    assert_eq!(restored.elements(), [byte(37), byte(1)]);
    assert_eq!(value.element(0).unwrap(), Some(byte(41)));
    home.faulted.set(true);
    assert!(value.elements().is_err());
    assert!(value.element(0).is_err());
    assert!(value.snapshot().is_err());
}

#[test]
fn byte_observation_borrows_live_packed_cells_and_propagates_original_read_failure() {
    let (value, home) = resident_array();
    let bytes = crate::TerminalByteRead::cells(value.cells()).unwrap();
    assert_eq!(bytes.len(), 2);
    assert_eq!(bytes.read(0).unwrap(), 7);
    home.value.replace(byte(43));
    assert_eq!(bytes.read(0).unwrap(), 43);
    let mut output = [0; 2];
    bytes.copy_to(&mut output).unwrap();
    assert_eq!(output, [43, 1]);
    home.faulted.set(true);
    assert!(bytes.read(0).is_err());
    assert!(bytes.copy_to(&mut output).is_err());
    assert!(crate::TerminalByteRead::cells(value.cells()).is_err());
    assert_eq!(bytes.len(), 2);
}

#[test]
fn portable_array_transfer_reuses_its_lease_and_runtime_snapshot_is_send() {
    fn assert_send_sync<Value: Send + Sync>() {}
    assert_send_sync::<TerminalScalarArrayValue>();
    assert_send_sync::<TerminalScalarArrayResult>();
    let (sponsor, account) = funded(4);
    let owned = TerminalScalarArrayValue::collect(
        StructuralTypeId::new(1).unwrap(),
        Vec::new(),
        2,
        [Ok(byte(7)), Ok(byte(1))],
        Some(&account),
    )
    .unwrap();
    assert_eq!(sponsor.live_storage_cells(), 2);
    let mut runtime = owned.into_runtime().unwrap();
    assert_eq!(
        sponsor.live_storage_cells(),
        2,
        "unique transfer retains its lease"
    );
    let home = original(7);
    let handle = crate::TerminalScalarBackingHandle::from_external_rc(home.clone());
    runtime
        .install_resident(0, ScalarCell::resident(byte(7), handle).unwrap())
        .unwrap();
    home.value.replace(byte(59));
    runtime.storage_identity = Some(29);
    let portable = runtime.snapshot().unwrap();
    assert_eq!(sponsor.live_storage_cells(), 4);
    assert_eq!(portable.storage_identity, None);
    assert_eq!(portable.elements(), [byte(59), byte(1)]);
    let bytes = encode(&portable, RecordLimits::default()).unwrap();
    let restored: TerminalScalarArrayValue = decode(&bytes, RecordLimits::default()).unwrap();
    home.value.replace(byte(61));
    assert_eq!(portable.elements(), restored.elements());
    assert_eq!(restored.elements()[0], byte(59));
    assert_eq!(runtime.element(0).unwrap(), Some(byte(61)));
    drop(runtime);
    assert_eq!(sponsor.live_storage_cells(), 2);
    drop(portable);
    assert_eq!(sponsor.live_storage_cells(), 0);
}
