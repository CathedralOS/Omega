//! Checked processor timing-state model shared across automatic lowering,
//! checked AArch64 DIT assembly, and final emission verification.
//!
//! Enforces `wiki/spec/language/secret_data.md#processor-timing-state`,
//! `wiki/spec/language/assembly.md#checked-timing-state`, and
//! `wiki/spec/resources/suspension.md#processor-timing-state`:
//! - Independent feature availability (`Feature::Dit`, `Feature::Sb`, and
//!   explicit x86-64 DOITM / unconditional ISA evidence — no blanket exception).
//! - Unique save provenance (`TimingSaveId`) created only by reading timing
//!   state (`mrs Xt, DIT`); matching scalar values never forge a save.
//! - Moves and spills preserve provenance without multiplying restoration
//!   rights (each `TimingSaveId` can discharge at most one obligation).
//! - Owned LIFO interval stack tracked independently from inherited active
//!   protection (an inheriting callee cannot discharge its caller's save).
//! - Mandatory synchronization (`sb`) between enabling DIT and secret use.
//! - Exact LIFO restoration before every non-terminal exit, opaque call
//!   without preservation guarantee, and continuation park; fresh state on
//!   worker resumption without replaying a previous worker's save.

use std::collections::{BTreeMap, BTreeSet};

use crate::{Architecture, DataObliviousTimingModel, SecretTimingViolationKind};

/// Target feature and execution-environment evidence proved on the current path.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct TimingFeatureEvidence {
    /// AArch64 `FEAT_DIT` availability proved (`Guaranteed` or dominating checked guard).
    pub aarch64_dit_available: bool,
    /// AArch64 `FEAT_SB` availability proved (`Guaranteed` or dominating checked guard).
    pub aarch64_sb_available: bool,
    /// AArch64 EL0/current-privilege access to `PSTATE.DIT` admitted by the target contract.
    pub aarch64_dit_access_admitted: bool,
    /// x86-64 unconditional data-operand-independent timing guarantee for the
    /// exact processor model and affected instruction/operands.
    pub x86_unconditional_isa_guarantee: bool,
    /// x86-64 environment contract proving `IA32_UARCH_MISC_CTL.DOITM` (and any
    /// required controls) are established and maintained throughout use.
    pub x86_doitm_environment_admitted: bool,
}

impl TimingFeatureEvidence {
    /// Full AArch64 evidence where `Feature::Dit`, `Feature::Sb`, and EL0 access
    /// are independently admitted.
    pub const fn aarch64_full() -> Self {
        Self {
            aarch64_dit_available: true,
            aarch64_sb_available: true,
            aarch64_dit_access_admitted: true,
            x86_unconditional_isa_guarantee: false,
            x86_doitm_environment_admitted: false,
        }
    }

    /// x86-64 evidence backed by an admitted DOITM execution environment.
    pub const fn x86_doitm_admitted() -> Self {
        Self {
            aarch64_dit_available: false,
            aarch64_sb_available: false,
            aarch64_dit_access_admitted: false,
            x86_unconditional_isa_guarantee: false,
            x86_doitm_environment_admitted: true,
        }
    }

    /// x86-64 evidence backed by an unconditional ISA guarantee for the affected
    /// processor model and instruction subset.
    pub const fn x86_unconditional() -> Self {
        Self {
            aarch64_dit_available: false,
            aarch64_sb_available: false,
            aarch64_dit_access_admitted: false,
            x86_unconditional_isa_guarantee: true,
            x86_doitm_environment_admitted: false,
        }
    }

    /// Whether AArch64 `mrs/msr DIT` operations are admitted on this path.
    pub const fn can_access_aarch64_dit(self) -> bool {
        self.aarch64_dit_available && self.aarch64_dit_access_admitted
    }

    /// Whether AArch64 `sb` synchronization is admitted on this path.
    pub const fn can_execute_aarch64_sb(self) -> bool {
        self.aarch64_sb_available
    }

    /// Whether x86-64 secret operations have admitted timing evidence.
    pub const fn x86_timing_admitted(self) -> bool {
        self.x86_unconditional_isa_guarantee || self.x86_doitm_environment_admitted
    }

    /// Conservative path-intersection join of feature evidence.
    pub const fn intersect(self, other: Self) -> Self {
        Self {
            aarch64_dit_available: self.aarch64_dit_available && other.aarch64_dit_available,
            aarch64_sb_available: self.aarch64_sb_available && other.aarch64_sb_available,
            aarch64_dit_access_admitted: self.aarch64_dit_access_admitted
                && other.aarch64_dit_access_admitted,
            x86_unconditional_isa_guarantee: self.x86_unconditional_isa_guarantee
                && other.x86_unconditional_isa_guarantee,
            x86_doitm_environment_admitted: self.x86_doitm_environment_admitted
                && other.x86_doitm_environment_admitted,
        }
    }
}

/// Unique identity of a saved incoming timing state produced by a checked read.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TimingSaveId(pub u32);

/// Storage carrier holding a live saved timing state (register or stack slot).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SaveCarrier {
    Register(u16),
    FrameSlot(u32),
}

/// One active owned timing-protection interval on the LIFO obligation stack.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TimingIntervalEntry {
    pub save_id: TimingSaveId,
    pub synchronized: bool,
}

/// Checked processor timing-state events shared by generated lowering and
/// checked AArch64 inline assembly.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TimingStateEvent {
    /// `mrs Xt, DIT`: read incoming DIT state into `dest` without opening an
    /// obligation or enabling protection.
    ReadState { dest: SaveCarrier },
    /// `msr DIT, #1`: enable DIT against a live, unconsumed, non-active save
    /// in `save_source`, opening a LIFO restoration obligation (unsynchronized).
    EnableFromSave { save_source: SaveCarrier },
    /// `sb`: complete AArch64 speculation/timing synchronization for active
    /// owned intervals.
    Synchronize,
    /// `msr DIT, Xt`: restore exact incoming state from `save_source`,
    /// consuming the innermost owned obligation exactly once.
    RestoreFromSave { save_source: SaveCarrier },
    /// `msr DIT, #0`: unconditional clear (rejected inside active/inherited
    /// intervals, as a restore substitute, or without matching restoration).
    ClearImmediate,
    /// Checked register move or spill/reload preserving save provenance without
    /// duplicating restoration rights.
    MoveSave { src: SaveCarrier, dst: SaveCarrier },
    /// Any write to `dst` that overwrites a carrier with an unrelated value.
    OverwriteCarrier { dst: SaveCarrier },
    /// A secret-dependent instruction that requires active, synchronized
    /// processor timing protection.
    RequireProtectedUse,
    /// Call boundary (`preserves_timing_state == false` requires all owned
    /// intervals to be closed before the call).
    Call { preserves_timing_state: bool },
    /// Continuation park (`suspends?` actual park): all owned intervals must be
    /// restored before yielding the worker.
    ParkContinuation,
    /// Resumption on a potentially different worker: clears inherited active
    /// state and all saves captured on the previous worker.
    ResumeOnWorker,
    /// Ordinary return, tail transfer, or recoverable exceptional exit: every
    /// owned obligation must already be restored.
    NonTerminalExit,
    /// Terminal exit destroying the entire execution context: owes no restore.
    TerminalExit,
}

/// Failure reported by the checked timing-state verifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TimingStateError {
    pub kind: SecretTimingViolationKind,
    pub detail: &'static str,
}

impl TimingStateError {
    pub const fn new(kind: SecretTimingViolationKind, detail: &'static str) -> Self {
        Self { kind, detail }
    }
}

/// Abstract checked processor timing state along an execution path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TimingStateTracker {
    architecture: Architecture,
    evidence: TimingFeatureEvidence,
    inherited_active: bool,
    owned_intervals: Vec<TimingIntervalEntry>,
    live_saves: BTreeMap<SaveCarrier, TimingSaveId>,
    consumed_saves: BTreeSet<TimingSaveId>,
    next_save_id: u32,
}

impl TimingStateTracker {
    /// Create a fresh tracker at function entry.
    ///
    /// `inherited_active` may be `true` only when every incoming call proves an
    /// already active, synchronized interval (never for independently reachable
    /// entries, exports, or callbacks).
    pub fn new(
        architecture: Architecture,
        evidence: TimingFeatureEvidence,
        inherited_active: bool,
    ) -> Self {
        Self {
            architecture,
            evidence,
            inherited_active,
            owned_intervals: Vec::new(),
            live_saves: BTreeMap::new(),
            consumed_saves: BTreeSet::new(),
            next_save_id: 1,
        }
    }

    pub const fn architecture(&self) -> Architecture {
        self.architecture
    }

    pub const fn evidence(&self) -> TimingFeatureEvidence {
        self.evidence
    }

    pub fn set_evidence(&mut self, evidence: TimingFeatureEvidence) {
        self.evidence = evidence;
    }

    pub const fn inherited_active(&self) -> bool {
        self.inherited_active
    }

    pub fn owned_intervals(&self) -> &[TimingIntervalEntry] {
        &self.owned_intervals
    }

    pub fn live_save_at(&self, carrier: SaveCarrier) -> Option<TimingSaveId> {
        self.live_saves.get(&carrier).copied()
    }

    pub fn has_live_copy(&self, save_id: TimingSaveId) -> bool {
        self.live_saves.values().any(|&id| id == save_id)
    }

    pub fn is_active_and_synchronized(&self) -> bool {
        match self.owned_intervals.last() {
            Some(top) => top.synchronized,
            None => self.inherited_active,
        }
    }

    /// Apply one checked timing-state event, failing closed on any violation.
    pub fn apply(&mut self, event: TimingStateEvent) -> Result<(), TimingStateError> {
        match event {
            TimingStateEvent::ReadState { dest } => {
                self.require_aarch64_dit_access()?;
                let save_id = TimingSaveId(self.next_save_id);
                self.next_save_id = self.next_save_id.saturating_add(1);
                self.live_saves.insert(dest, save_id);
                Ok(())
            }
            TimingStateEvent::EnableFromSave { save_source } => {
                self.require_aarch64_dit_access()?;
                let Some(&save_id) = self.live_saves.get(&save_source) else {
                    return Err(TimingStateError::new(
                        SecretTimingViolationKind::InvalidTimingRestore,
                        "enabling DIT requires a live saved incoming state from `mrs Xt, DIT`",
                    ));
                };
                if self.consumed_saves.contains(&save_id)
                    || self
                        .owned_intervals
                        .iter()
                        .any(|entry| entry.save_id == save_id)
                {
                    return Err(TimingStateError::new(
                        SecretTimingViolationKind::InvalidTimingRestore,
                        "cannot reuse a consumed or already-active DIT save to open a new interval",
                    ));
                }
                self.owned_intervals.push(TimingIntervalEntry {
                    save_id,
                    synchronized: false,
                });
                Ok(())
            }
            TimingStateEvent::Synchronize => {
                if !self.evidence.can_execute_aarch64_sb() {
                    return Err(TimingStateError::new(
                        SecretTimingViolationKind::MissingTimingFeature,
                        "AArch64 `sb` synchronization requires admitted `Feature::Sb`",
                    ));
                }
                for entry in &mut self.owned_intervals {
                    entry.synchronized = true;
                }
                Ok(())
            }
            TimingStateEvent::RestoreFromSave { save_source } => {
                self.require_aarch64_dit_access()?;
                let Some(&save_id) = self.live_saves.get(&save_source) else {
                    return Err(TimingStateError::new(
                        SecretTimingViolationKind::InvalidTimingRestore,
                        "restoring DIT requires a live saved incoming state, not an unrelated scalar",
                    ));
                };
                if self.consumed_saves.contains(&save_id) {
                    return Err(TimingStateError::new(
                        SecretTimingViolationKind::InvalidTimingRestore,
                        "DIT save was already consumed; copies cannot duplicate restoration rights",
                    ));
                }
                let Some(top) = self.owned_intervals.last().copied() else {
                    return Err(TimingStateError::new(
                        SecretTimingViolationKind::InvalidTimingRestore,
                        "cannot restore DIT without an owned open interval (an inheriting callee cannot release caller protection)",
                    ));
                };
                if top.save_id != save_id {
                    return Err(TimingStateError::new(
                        SecretTimingViolationKind::InvalidTimingRestore,
                        "DIT restoration must match the innermost owned interval save in LIFO order",
                    ));
                }
                self.owned_intervals.pop();
                self.consumed_saves.insert(save_id);
                Ok(())
            }
            TimingStateEvent::ClearImmediate => Err(TimingStateError::new(
                SecretTimingViolationKind::InvalidTimingRestore,
                "`msr DIT, #0` is forbidden inside active intervals, as a substitute for restoring a save, or without matching restoration",
            )),
            TimingStateEvent::MoveSave { src, dst } => {
                if let Some(&save_id) = self.live_saves.get(&src) {
                    self.live_saves.insert(dst, save_id);
                } else {
                    self.live_saves.remove(&dst);
                }
                Ok(())
            }
            TimingStateEvent::OverwriteCarrier { dst } => {
                self.live_saves.remove(&dst);
                Ok(())
            }
            TimingStateEvent::RequireProtectedUse => {
                match DataObliviousTimingModel::for_architecture(self.architecture) {
                    DataObliviousTimingModel::Aarch64Dit => {
                        if let Some(top) = self.owned_intervals.last() {
                            if !top.synchronized {
                                return Err(TimingStateError::new(
                                    SecretTimingViolationKind::UnsynchronizedTimingState,
                                    "AArch64 secret operation executed after `msr DIT, #1` before `sb` synchronization",
                                ));
                            }
                            if !self.has_live_copy(top.save_id) {
                                return Err(TimingStateError::new(
                                    SecretTimingViolationKind::UnrestoredTimingState,
                                    "last live copy of the active DIT save was overwritten before restoration",
                                ));
                            }
                            Ok(())
                        } else if self.inherited_active {
                            Ok(())
                        } else {
                            Err(TimingStateError::new(
                                SecretTimingViolationKind::UnprotectedTimingState,
                                "AArch64 secret operation lacks an active synchronized `PSTATE.DIT` interval",
                            ))
                        }
                    }
                    DataObliviousTimingModel::X86_64Doit => {
                        if self.evidence.x86_timing_admitted() {
                            Ok(())
                        } else {
                            Err(TimingStateError::new(
                                SecretTimingViolationKind::MissingTimingFeature,
                                "x86-64 secret operation requires admitted DOITM environment or unconditional ISA timing evidence",
                            ))
                        }
                    }
                    DataObliviousTimingModel::Unsupported => Err(TimingStateError::new(
                        SecretTimingViolationKind::UnsupportedTargetArchitecture(self.architecture),
                        "target architecture has no admitted data-independent timing model",
                    )),
                }
            }
            TimingStateEvent::Call {
                preserves_timing_state,
            } => {
                if !preserves_timing_state && !self.owned_intervals.is_empty() {
                    return Err(TimingStateError::new(
                        SecretTimingViolationKind::UnrestoredTimingState,
                        "opaque call without timing preservation requires closing owned DIT intervals before the call",
                    ));
                }
                Ok(())
            }
            TimingStateEvent::ParkContinuation => {
                if !self.owned_intervals.is_empty() {
                    return Err(TimingStateError::new(
                        SecretTimingViolationKind::UnrestoredTimingState,
                        "parking a continuation requires restoring all owned DIT intervals before yielding the worker",
                    ));
                }
                Ok(())
            }
            TimingStateEvent::ResumeOnWorker => {
                if !self.owned_intervals.is_empty() {
                    return Err(TimingStateError::new(
                        SecretTimingViolationKind::UnrestoredTimingState,
                        "cannot resume a continuation carrying an unrestored interval from another worker",
                    ));
                }
                // A resumed worker cannot inherit the departing worker's active
                // state or replay saves captured on the previous worker.
                self.inherited_active = false;
                self.live_saves.clear();
                Ok(())
            }
            TimingStateEvent::NonTerminalExit => {
                if !self.owned_intervals.is_empty() {
                    return Err(TimingStateError::new(
                        SecretTimingViolationKind::UnrestoredTimingState,
                        "non-terminal exit left an owned processor timing-state obligation unrestored",
                    ));
                }
                Ok(())
            }
            TimingStateEvent::TerminalExit => Ok(()),
        }
    }

    /// Merge two predecessor path states at a control-flow join.
    ///
    /// - Owned obligation stacks must have identical depth and matching save IDs
    ///   (synchronization holds only if proved on BOTH predecessors).
    /// - Inherited protection holds only if proved on BOTH predecessors.
    /// - Live carrier bindings keep only carriers holding the exact same save ID
    ///   on BOTH predecessors.
    /// - Consumed saves take the union so no path can replay a consumed save.
    pub fn join(&self, other: &Self) -> Result<Self, TimingStateError> {
        if self.architecture != other.architecture
            || self.owned_intervals.len() != other.owned_intervals.len()
        {
            return Err(TimingStateError::new(
                SecretTimingViolationKind::TimingStateJoinMismatch,
                "control-flow join merges paths with different owned timing-state obligation depths",
            ));
        }
        let mut owned_intervals = Vec::with_capacity(self.owned_intervals.len());
        for (left, right) in self.owned_intervals.iter().zip(&other.owned_intervals) {
            if left.save_id != right.save_id {
                return Err(TimingStateError::new(
                    SecretTimingViolationKind::TimingStateJoinMismatch,
                    "control-flow join merges paths with mismatched owned timing-state save identities",
                ));
            }
            owned_intervals.push(TimingIntervalEntry {
                save_id: left.save_id,
                synchronized: left.synchronized && right.synchronized,
            });
        }
        let mut live_saves = BTreeMap::new();
        for (&carrier, &left_id) in &self.live_saves {
            if other.live_saves.get(&carrier) == Some(&left_id) {
                live_saves.insert(carrier, left_id);
            }
        }
        let mut consumed_saves = self.consumed_saves.clone();
        consumed_saves.extend(&other.consumed_saves);
        Ok(Self {
            architecture: self.architecture,
            evidence: self.evidence.intersect(other.evidence),
            inherited_active: self.inherited_active && other.inherited_active,
            owned_intervals,
            live_saves,
            consumed_saves,
            next_save_id: self.next_save_id.max(other.next_save_id),
        })
    }

    fn require_aarch64_dit_access(&self) -> Result<(), TimingStateError> {
        if self.architecture != Architecture::Aarch64 {
            return Err(TimingStateError::new(
                SecretTimingViolationKind::UnsupportedTargetArchitecture(self.architecture),
                "AArch64 DIT timing-state event is not valid on a non-AArch64 target",
            ));
        }
        if !self.evidence.can_access_aarch64_dit() {
            return Err(TimingStateError::new(
                SecretTimingViolationKind::MissingTimingFeature,
                "AArch64 DIT access requires admitted `Feature::Dit` and execution-context access",
            ));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const X9: SaveCarrier = SaveCarrier::Register(9);
    const X10: SaveCarrier = SaveCarrier::Register(10);
    const X11: SaveCarrier = SaveCarrier::Register(11);
    const SLOT0: SaveCarrier = SaveCarrier::FrameSlot(0);

    #[test]
    fn canonical_aarch64_save_enable_sync_use_restore_sequence_succeeds() {
        let mut state = TimingStateTracker::new(
            Architecture::Aarch64,
            TimingFeatureEvidence::aarch64_full(),
            false,
        );
        state
            .apply(TimingStateEvent::ReadState { dest: X9 })
            .unwrap();
        // A read alone creates no obligation and does not activate protection.
        assert!(state.owned_intervals().is_empty());
        assert_eq!(
            state
                .apply(TimingStateEvent::RequireProtectedUse)
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::UnprotectedTimingState
        );
        state
            .apply(TimingStateEvent::EnableFromSave { save_source: X9 })
            .unwrap();
        // Protected use before `sb` must reject as unsynchronized.
        assert_eq!(
            state
                .apply(TimingStateEvent::RequireProtectedUse)
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::UnsynchronizedTimingState
        );
        state.apply(TimingStateEvent::Synchronize).unwrap();
        state.apply(TimingStateEvent::RequireProtectedUse).unwrap();
        // Cannot return while interval is open.
        assert_eq!(
            state
                .apply(TimingStateEvent::NonTerminalExit)
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::UnrestoredTimingState
        );
        state
            .apply(TimingStateEvent::RestoreFromSave { save_source: X9 })
            .unwrap();
        state.apply(TimingStateEvent::NonTerminalExit).unwrap();
    }

    #[test]
    fn nested_lifo_and_inherited_active_protection_enforce_exact_ownership() {
        let mut state = TimingStateTracker::new(
            Architecture::Aarch64,
            TimingFeatureEvidence::aarch64_full(),
            true,
        );
        // Inherited protection permits secret use without opening an obligation.
        state.apply(TimingStateEvent::RequireProtectedUse).unwrap();
        // An inheriting callee cannot restore caller protection.
        state
            .apply(TimingStateEvent::ReadState { dest: X9 })
            .unwrap();
        assert_eq!(
            state
                .apply(TimingStateEvent::RestoreFromSave { save_source: X9 })
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::InvalidTimingRestore
        );

        // Nested owned intervals must restore in strict LIFO order.
        state
            .apply(TimingStateEvent::EnableFromSave { save_source: X9 })
            .unwrap();
        state.apply(TimingStateEvent::Synchronize).unwrap();
        state
            .apply(TimingStateEvent::ReadState { dest: X10 })
            .unwrap();
        state
            .apply(TimingStateEvent::EnableFromSave { save_source: X10 })
            .unwrap();
        state.apply(TimingStateEvent::Synchronize).unwrap();

        // Restoring outer save `X9` before inner save `X10` must fail.
        assert_eq!(
            state
                .apply(TimingStateEvent::RestoreFromSave { save_source: X9 })
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::InvalidTimingRestore
        );
        state
            .apply(TimingStateEvent::RestoreFromSave { save_source: X10 })
            .unwrap();
        // Outer interval remains active and synchronized.
        state.apply(TimingStateEvent::RequireProtectedUse).unwrap();
        state
            .apply(TimingStateEvent::RestoreFromSave { save_source: X9 })
            .unwrap();
        // Inherited interval still active after restoring both nested saves.
        state.apply(TimingStateEvent::RequireProtectedUse).unwrap();
        state.apply(TimingStateEvent::NonTerminalExit).unwrap();
    }

    #[test]
    fn moves_and_spills_preserve_provenance_without_multiplying_restoration_rights() {
        let mut state = TimingStateTracker::new(
            Architecture::Aarch64,
            TimingFeatureEvidence::aarch64_full(),
            false,
        );
        state
            .apply(TimingStateEvent::ReadState { dest: X9 })
            .unwrap();
        state
            .apply(TimingStateEvent::MoveSave {
                src: X9,
                dst: SLOT0,
            })
            .unwrap();
        state
            .apply(TimingStateEvent::OverwriteCarrier { dst: X9 })
            .unwrap();
        // Spilled slot still holds the exact save provenance.
        state
            .apply(TimingStateEvent::EnableFromSave { save_source: SLOT0 })
            .unwrap();
        state.apply(TimingStateEvent::Synchronize).unwrap();
        // Copy into two registers; reload and restore once.
        state
            .apply(TimingStateEvent::MoveSave {
                src: SLOT0,
                dst: X10,
            })
            .unwrap();
        state
            .apply(TimingStateEvent::MoveSave {
                src: SLOT0,
                dst: X11,
            })
            .unwrap();
        state
            .apply(TimingStateEvent::RestoreFromSave { save_source: X10 })
            .unwrap();
        // Copying never duplicates restoration or re-enable rights.
        assert_eq!(
            state
                .apply(TimingStateEvent::EnableFromSave { save_source: X11 })
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::InvalidTimingRestore
        );
        assert_eq!(
            state
                .apply(TimingStateEvent::RestoreFromSave { save_source: X11 })
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::InvalidTimingRestore
        );
    }

    #[test]
    fn overwriting_last_live_save_and_clear_immediate_are_rejected() {
        let mut state = TimingStateTracker::new(
            Architecture::Aarch64,
            TimingFeatureEvidence::aarch64_full(),
            false,
        );
        state
            .apply(TimingStateEvent::ReadState { dest: X9 })
            .unwrap();
        state
            .apply(TimingStateEvent::EnableFromSave { save_source: X9 })
            .unwrap();
        state.apply(TimingStateEvent::Synchronize).unwrap();
        // `msr DIT, #0` is always rejected.
        assert_eq!(
            state
                .apply(TimingStateEvent::ClearImmediate)
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::InvalidTimingRestore
        );
        // Overwriting the only live copy of `X9` destroys restore ability.
        state
            .apply(TimingStateEvent::OverwriteCarrier { dst: X9 })
            .unwrap();
        assert_eq!(
            state
                .apply(TimingStateEvent::RestoreFromSave { save_source: X9 })
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::InvalidTimingRestore
        );
        // Terminal exits destroy the entire context and owe no restoration.
        state.apply(TimingStateEvent::TerminalExit).unwrap();
    }

    #[test]
    fn independent_dit_sb_features_and_x86_doitm_evidence_fail_closed() {
        let dit_only = TimingFeatureEvidence {
            aarch64_dit_available: true,
            aarch64_sb_available: false,
            aarch64_dit_access_admitted: true,
            ..TimingFeatureEvidence::default()
        };
        let mut arm = TimingStateTracker::new(Architecture::Aarch64, dit_only, false);
        arm.apply(TimingStateEvent::ReadState { dest: X9 }).unwrap();
        arm.apply(TimingStateEvent::EnableFromSave { save_source: X9 })
            .unwrap();
        assert_eq!(
            arm.apply(TimingStateEvent::Synchronize).unwrap_err().kind,
            SecretTimingViolationKind::MissingTimingFeature
        );

        let sb_only = TimingFeatureEvidence {
            aarch64_dit_available: false,
            aarch64_sb_available: true,
            aarch64_dit_access_admitted: true,
            ..TimingFeatureEvidence::default()
        };
        let mut arm_no_dit = TimingStateTracker::new(Architecture::Aarch64, sb_only, false);
        assert_eq!(
            arm_no_dit
                .apply(TimingStateEvent::ReadState { dest: X9 })
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::MissingTimingFeature
        );

        // x86-64 has no blanket exception without DOITM or unconditional ISA evidence.
        let mut x86_missing = TimingStateTracker::new(
            Architecture::X86_64,
            TimingFeatureEvidence::default(),
            false,
        );
        assert_eq!(
            x86_missing
                .apply(TimingStateEvent::RequireProtectedUse)
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::MissingTimingFeature
        );
        let mut x86_doitm = TimingStateTracker::new(
            Architecture::X86_64,
            TimingFeatureEvidence::x86_doitm_admitted(),
            false,
        );
        x86_doitm
            .apply(TimingStateEvent::RequireProtectedUse)
            .unwrap();
    }

    #[test]
    fn opaque_calls_parks_resumption_and_joins_enforce_exact_discipline() {
        let mut state = TimingStateTracker::new(
            Architecture::Aarch64,
            TimingFeatureEvidence::aarch64_full(),
            false,
        );
        state
            .apply(TimingStateEvent::ReadState { dest: X9 })
            .unwrap();
        state
            .apply(TimingStateEvent::EnableFromSave { save_source: X9 })
            .unwrap();
        state.apply(TimingStateEvent::Synchronize).unwrap();

        // Opaque call and park reject with an open owned interval.
        assert_eq!(
            state
                .apply(TimingStateEvent::Call {
                    preserves_timing_state: false
                })
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::UnrestoredTimingState
        );
        assert_eq!(
            state
                .apply(TimingStateEvent::ParkContinuation)
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::UnrestoredTimingState
        );
        // Preserving call succeeds.
        state
            .apply(TimingStateEvent::Call {
                preserves_timing_state: true,
            })
            .unwrap();

        // Restore before parking; resumption clears previous worker's saves.
        state
            .apply(TimingStateEvent::ReadState { dest: X10 })
            .unwrap();
        state
            .apply(TimingStateEvent::RestoreFromSave { save_source: X9 })
            .unwrap();
        state.apply(TimingStateEvent::ParkContinuation).unwrap();
        state.apply(TimingStateEvent::ResumeOnWorker).unwrap();
        // Old worker's save `X10` cannot be replayed after resuming on a new worker.
        assert_eq!(
            state
                .apply(TimingStateEvent::EnableFromSave { save_source: X10 })
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::InvalidTimingRestore
        );

        // Joins require identical obligation stacks and intersect synchronization.
        let mut left = TimingStateTracker::new(
            Architecture::Aarch64,
            TimingFeatureEvidence::aarch64_full(),
            false,
        );
        left.apply(TimingStateEvent::ReadState { dest: X9 })
            .unwrap();
        left.apply(TimingStateEvent::EnableFromSave { save_source: X9 })
            .unwrap();
        let mut right = left.clone();
        left.apply(TimingStateEvent::Synchronize).unwrap();
        let mut joined = left.join(&right).unwrap();
        // Only left synchronized -> joined is NOT synchronized.
        assert_eq!(
            joined
                .apply(TimingStateEvent::RequireProtectedUse)
                .unwrap_err()
                .kind,
            SecretTimingViolationKind::UnsynchronizedTimingState
        );
        // Mismatched stack depth fails join.
        right
            .apply(TimingStateEvent::RestoreFromSave { save_source: X9 })
            .unwrap();
        assert_eq!(
            left.join(&right).unwrap_err().kind,
            SecretTimingViolationKind::TimingStateJoinMismatch
        );
    }
}
