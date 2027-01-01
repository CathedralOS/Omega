// Frame-local table of packed scalar arrays that keeps retired backings alive
// without reallocating until their final loan ends.

use super::{PackedScalarArrayValue, TerminalScalarArrayValue};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::storage::runtime_rows::{DensePlaceRows, LocalAccount};
use build_model::accounting::EvaluationInvocationAccount;
use semantic_vocabulary::PlaceId;

struct PackedBinding {
    live: bool, // False once removed from the frame; row stays allocated until the final loan ends.
    value: PackedScalarArrayValue,
}

pub(crate) struct ScalarArrayBindings {
    rows: DensePlaceRows<PackedBinding>, // Holds both live and retired-but-still-borrowed places.
    live_count: usize, // Count of entries with `live == true`; `rows.len() != live_count` signals pending retirement.
}

impl ScalarArrayBindings {
    pub(crate) fn new(account: Option<&EvaluationInvocationAccount>) -> Self {
        Self {
            rows: DensePlaceRows::new(account),
            live_count: 0,
        }
    }

    #[inline]
    pub(crate) fn new_local(account: Option<&LocalAccount>) -> Self {
        Self {
            rows: DensePlaceRows::new_local(account),
            live_count: 0,
        }
    }

    pub(crate) fn take(&mut self) -> Self {
        Self {
            rows: self.rows.take(),
            live_count: std::mem::replace(&mut self.live_count, 0),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.live_count
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    #[inline]
    pub(crate) fn has_live(&self) -> bool {
        self.live_count > 0
    }

    pub(crate) fn get(&self, place: &PlaceId) -> Option<&PackedScalarArrayValue> {
        self.rows
            .get(place)
            .filter(|binding| binding.live)
            .map(|binding| &binding.value)
    }

    pub(crate) fn contains_key(&self, place: &PlaceId) -> bool {
        self.get(place).is_some()
    }

    pub(crate) fn remove(&mut self, place: &PlaceId) {
        if let Some(binding) = self.rows.get_mut(place)
            && binding.live
        {
            binding.live = false;
            self.live_count -= 1;
        }
    }

    pub(crate) fn take_live(&mut self, place: &PlaceId) -> Option<PackedScalarArrayValue> {
        let binding = self.rows.get(place).filter(|entry| entry.live)?;
        let cloned = binding.value.clone();
        self.remove(place);
        Some(cloned)
    }

    pub(crate) fn publish(
        &mut self,
        place: PlaceId,
        value: TerminalScalarArrayValue,
    ) -> Result<(), TerminalInterpretError> {
        self.publish_packed(place, value.into_runtime()?)
    }

    pub(crate) fn publish_packed(
        &mut self,
        place: PlaceId,
        value: PackedScalarArrayValue,
    ) -> Result<(), TerminalInterpretError> {
        let live_count = self.live_count.checked_add(1).ok_or(malformed())?;
        self.rows
            .insert_vacant(place, PackedBinding { live: true, value })?;
        self.live_count = live_count;
        Ok(())
    }

    pub(crate) fn backing(&self, place: &PlaceId) -> Option<&PackedScalarArrayValue> {
        self.rows.get(place).map(|binding| &binding.value)
    }

    pub(crate) fn backing_mut(&mut self, place: &PlaceId) -> Option<&mut PackedScalarArrayValue> {
        self.rows.get_mut(place).map(|binding| &mut binding.value)
    }

    #[inline(always)]
    pub(crate) fn has_retired(&self) -> bool {
        self.rows.len() != self.live_count
    }

    pub(crate) fn retains_retired(&self, place: &PlaceId) -> bool {
        self.rows.get(place).is_some_and(|binding| !binding.live)
    }

    pub(crate) fn release_unborrowed(&mut self, mut retained: impl FnMut(PlaceId) -> bool) {
        if !self.has_retired() {
            return;
        }
        self.rows
            .retain(|place, binding| binding.live || retained(*place));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boundary::values::TerminalScalarValue;
    use semantic_vocabulary::StructuralTypeId;

    fn payload() -> TerminalScalarArrayValue {
        TerminalScalarArrayValue::collect(
            StructuralTypeId::new(1).unwrap(),
            Vec::new(),
            1,
            [Ok(TerminalScalarValue::BooleanBits(
                true,
                semantic_vocabulary::BooleanWidth::BYTE,
            ))],
            None,
        )
        .unwrap()
    }

    #[test]
    fn binding_retirement_preserves_captured_payload_without_copying_or_rebinding() {
        let place = PlaceId::new(1).unwrap();
        let mut arrays = ScalarArrayBindings::new(None);
        arrays.publish(place, payload()).unwrap();
        let original = arrays.get(&place).unwrap().cells().as_ptr();
        arrays.remove(&place);
        assert!(arrays.get(&place).is_none());
        assert_eq!(arrays.backing(&place).unwrap().cells().as_ptr(), original);
        assert!(arrays.publish(place, payload()).is_err());
        arrays.release_unborrowed(|retained| retained == place);
        assert!(arrays.backing(&place).is_some());
        arrays.release_unborrowed(|_| false);
        assert!(arrays.backing(&place).is_none());
        arrays.publish(place, payload()).unwrap();
    }

    #[test]
    fn exact_capacity_retirement_keeps_funding_until_the_last_home_is_released() {
        use build_model::accounting::BuildEvaluationSponsor;
        use build_model::contracts::{
            BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity,
            TerminalStorageScheduleIdentity,
        };
        let sponsor = BuildEvaluationSponsor::new_with_measurement(
            BuildEvaluationSponsorLimits::new(100, 8, 2, 2, 2, 100, 100, 100).unwrap(),
            EvaluationMeasurementIdentity::TerminalPsi {
                work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
                storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
            },
        )
        .unwrap();
        let account = sponsor
            .begin_invocation(sponsor.measurement(), 100)
            .unwrap();
        let place = PlaceId::new(1).unwrap();
        let other = PlaceId::new(2).unwrap();
        let value = TerminalScalarArrayValue::collect(
            StructuralTypeId::new(1).unwrap(),
            Vec::new(),
            1,
            [Ok(TerminalScalarValue::BooleanBits(
                true,
                semantic_vocabulary::BooleanWidth::BYTE,
            ))],
            Some(&account),
        )
        .unwrap();
        let mut arrays = ScalarArrayBindings::new(Some(&account));
        arrays.publish(place, value).unwrap();
        let original = arrays.get(&place).unwrap().cells().as_ptr();
        assert_eq!(
            sponsor.live_storage_cells(),
            2,
            "one payload cell and one home row"
        );
        arrays.remove(&place);
        assert_eq!(
            sponsor.live_storage_cells(),
            2,
            "retirement must not reserve another row"
        );
        assert!(arrays.get(&place).is_none());
        assert_eq!(arrays.backing(&place).unwrap().cells().as_ptr(), original);
        let alias = payload();
        assert!(
            arrays.publish(place, alias).is_err(),
            "a captured home cannot be rebound"
        );
        arrays.release_unborrowed(|retained| retained == place);
        assert_eq!(
            sponsor.live_storage_cells(),
            2,
            "the live loan retains its funded payload"
        );
        let mut saved = arrays.take();
        let alias = payload();
        assert!(
            arrays.publish(other, alias).is_err(),
            "the empty next frame keeps its account"
        );
        assert_eq!(sponsor.live_storage_cells(), 2);
        saved.release_unborrowed(|_| false);
        assert!(saved.backing(&place).is_none());
        assert_eq!(
            sponsor.live_storage_cells(),
            0,
            "ending the final loan releases both row and payload leases"
        );
        drop(saved);
        drop(arrays);
        assert_eq!(sponsor.peak_live_cells(), 2);
    }

    #[test]
    fn publish_packed_preserves_backing_pointer_and_funding() {
        let place = PlaceId::new(3).unwrap();
        let packed = PackedScalarArrayValue::collect(
            StructuralTypeId::new(1).unwrap(),
            Vec::new(),
            2,
            [
                Ok(TerminalScalarValue::BooleanBits(
                    true,
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
                Ok(TerminalScalarValue::BooleanBits(
                    false,
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ],
            None,
        )
        .unwrap();
        let original_pointer = packed.cells().as_ptr();
        let mut arrays = ScalarArrayBindings::new(None);
        arrays.publish_packed(place, packed).unwrap();
        assert_eq!(arrays.len(), 1);
        assert_eq!(
            arrays.get(&place).unwrap().cells().as_ptr(),
            original_pointer
        );
        assert_eq!(
            arrays.get(&place).unwrap().element(0).unwrap(),
            Some(TerminalScalarValue::BooleanBits(
                true,
                semantic_vocabulary::BooleanWidth::BYTE
            ))
        );
        assert_eq!(
            arrays.get(&place).unwrap().element(1).unwrap(),
            Some(TerminalScalarValue::BooleanBits(
                false,
                semantic_vocabulary::BooleanWidth::BYTE
            ))
        );
    }
}
