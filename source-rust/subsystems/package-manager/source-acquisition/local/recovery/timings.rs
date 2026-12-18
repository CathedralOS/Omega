// Opt-in `OMEGA_REVIEW_TIMINGS` instrumentation for `local::recovery`.

use std::time::{Duration, Instant};

pub(super) struct RecoveryTimings {
    started: Instant,
    routing_reads: usize,
    routing_elapsed: Duration,
    matching_candidates: usize,
    direct_lookups: usize,
    direct_hits: usize,
    direct_misses: usize,
    lock_elapsed: Duration, // Includes directory open, custody checks, and any lock wait.
    verification_elapsed: Duration, // Covers custody, rehashing, and collection/lock identity checks (including failures).
}

impl RecoveryTimings {
    pub(super) fn requested() -> Option<Self> {
        std::env::var_os("OMEGA_REVIEW_TIMINGS")
            .is_some()
            .then(|| Self {
                started: Instant::now(),
                routing_reads: 0,
                routing_elapsed: Duration::ZERO,
                matching_candidates: 0,
                direct_lookups: 0,
                direct_hits: 0,
                direct_misses: 0,
                lock_elapsed: Duration::ZERO,
                verification_elapsed: Duration::ZERO,
            })
    }

    pub(super) fn routing_started(&mut self) -> Instant {
        self.routing_reads += 1;
        Instant::now()
    }

    pub(super) fn routing_finished(&mut self, started: Instant) {
        self.routing_elapsed = self.routing_elapsed.saturating_add(started.elapsed());
    }

    pub(super) fn candidate_matched(&mut self) {
        self.matching_candidates += 1;
    }

    pub(super) fn direct_lookup_started(&mut self) {
        self.direct_lookups += 1;
    }

    pub(super) fn direct_hit(&mut self) {
        self.direct_hits += 1;
    }

    pub(super) fn direct_miss(&mut self) {
        self.direct_misses += 1;
    }

    pub(super) fn lock_finished(&mut self, started: Instant) {
        self.lock_elapsed = self.lock_elapsed.saturating_add(started.elapsed());
    }

    pub(super) fn verification_finished(&mut self, started: Instant) {
        self.verification_elapsed = self.verification_elapsed.saturating_add(started.elapsed());
    }
}

// Emits only aggregate counts and durations — never source paths, digests, or identities.
impl Drop for RecoveryTimings {
    fn drop(&mut self) {
        eprintln!(
            "omega_review_timings note=local_source_recovery direct_lookups={} direct_hits={} direct_misses={} routing_reads={} routing_micros={} matching_candidates={} lock_acquire_micros={} selected_verification_micros={} elapsed_micros={}",
            self.direct_lookups,
            self.direct_hits,
            self.direct_misses,
            self.routing_reads,
            self.routing_elapsed.as_micros(),
            self.matching_candidates,
            self.lock_elapsed.as_micros(),
            self.verification_elapsed.as_micros(),
            self.started.elapsed().as_micros(),
        );
    }
}
