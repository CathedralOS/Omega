//! Private probes can reuse exact register placement attempts, including
//! the ordered pressure report consumed by spill recovery. No allocation
//! receipt or recovery decision crosses the boundary between passes.
use crate::allocation::RegisterHomeError;
use register_homes::{FunctionAllocationLegality, FunctionRegisterHomes};
use register_model::ValidatedPhysicalRegisterModel;
use selected_instructions::{FunctionLiveRanges, SelectedFunction};
use std::sync::{
    Mutex,
    atomic::{AtomicUsize, Ordering},
};

const LIMIT: usize = 4096;
type Outcome = Result<FunctionRegisterHomes, RegisterHomeError>;

struct Attempt {
    function: usize,
    legality: FunctionAllocationLegality,
    ranges: FunctionLiveRanges,
    selected: Option<SelectedFunction>,
    physical: ValidatedPhysicalRegisterModel,
    avoid_mask: u128,
    avoid_views: Vec<bool>,
    pressure: Option<Vec<RegisterHomeError>>,
    outcome: Outcome,
}

#[derive(Default)]
pub struct HomeCapture(Mutex<Vec<Attempt>>);

pub struct HomeProbe {
    rows: Vec<Attempt>,
    assigned: AtomicUsize,
    pressure: AtomicUsize,
    computed: AtomicUsize,
}

impl HomeCapture {
    pub fn finish(self) -> Option<HomeProbe> {
        let mut rows = self.0.into_inner().ok()?;
        rows.sort_unstable_by_key(|row| row.legality.machine.get());
        Some(HomeProbe {
            rows,
            assigned: AtomicUsize::default(),
            pressure: AtomicUsize::default(),
            computed: AtomicUsize::default(),
        })
    }
}

impl HomeProbe {
    pub fn report(&self) {
        eprintln!(
            "frontier homes retained={} assigned_hits={} pressure_hits={} recomputed={}",
            self.rows.len(),
            self.assigned.swap(0, Ordering::Relaxed),
            self.pressure.swap(0, Ordering::Relaxed),
            self.computed.swap(0, Ordering::Relaxed)
        );
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn place(
    function: usize,
    legality: &FunctionAllocationLegality,
    ranges: &FunctionLiveRanges,
    selected: Option<&SelectedFunction>,
    physical: &ValidatedPhysicalRegisterModel,
    avoid_mask: u128,
    avoid_views: &[bool],
    mut pressure: Option<&mut Vec<RegisterHomeError>>,
    compute: impl FnOnce(Option<&mut Vec<RegisterHomeError>>) -> Outcome,
) -> Outcome {
    // Repair consults the current list length. Only start with empty reports.
    if pressure.as_ref().is_some_and(|errors| !errors.is_empty()) {
        return compute(pressure);
    }
    #[cfg(feature = "allocation-research")]
    if std::env::var_os("OMEGA_RESEARCH_BASELINE").is_some()
        || std::env::var_os("OMEGA_RESEARCH_NO_EXCHANGES").is_some()
    {
        return compute(pressure);
    }
    if let Some(probe) = worker_budget::experiment::<HomeProbe>() {
        let machine = legality.machine.get();
        let start = probe
            .rows
            .partition_point(|row| row.legality.machine.get() < machine);
        let hit = probe.rows[start..]
            .iter()
            .take_while(|row| row.legality.machine.get() == machine)
            .find(|row| {
                row.function == function
                    && row.avoid_mask == avoid_mask
                    && row.avoid_views == avoid_views
                    && row.pressure.is_some() == pressure.is_some()
                    && &row.legality == legality
                    && &row.ranges == ranges
                    && row.selected.as_ref() == selected
                    && &row.physical == physical
            });
        if let Some(row) = hit {
            if let (Some(errors), Some(saved)) = (pressure, &row.pressure) {
                errors.clone_from(saved);
            }
            let counter = if row.outcome.is_ok() {
                &probe.assigned
            } else {
                &probe.pressure
            };
            counter.fetch_add(1, Ordering::Relaxed);
            return row.outcome.clone();
        }
        probe.computed.fetch_add(1, Ordering::Relaxed);
        return compute(pressure);
    }
    let outcome = compute(pressure.as_deref_mut());
    if matches!(
        outcome,
        Ok(_) | Err(RegisterHomeError::NoCompatibleHome { .. })
    ) && let Some(capture) = worker_budget::experiment::<HomeCapture>()
        && let Ok(mut rows) = capture.0.lock()
        && rows.len() < LIMIT
    {
        rows.push(Attempt {
            function,
            legality: legality.clone(),
            ranges: ranges.clone(),
            selected: selected.cloned(),
            physical: physical.clone(),
            avoid_mask,
            avoid_views: avoid_views.to_vec(),
            pressure: pressure.as_deref().cloned(),
            outcome: outcome.clone(),
        });
    }
    outcome
}
