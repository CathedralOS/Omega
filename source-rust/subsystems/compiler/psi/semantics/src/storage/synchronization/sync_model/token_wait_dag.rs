//! Check a closed composition of live-token snapshots. Linearity owns normal
//! consumption. The producer supplies every feasible site, including guard
//! lifetimes with no explicit wait, and expands callback contracts at the call.

use terminal_psi::types::descriptor_locations::{DescriptorLocation, may_overlap};
use terminal_psi::{OverlappingFields, ResolvedStructuralPathSegment as Segment};

/// Roots identify storage across the entire composition, never parameter
/// numbers. Resolve borrows and paired endpoints to their common resource
/// before projecting. An unresolved origin can alias any storage.
pub type PlacePath = DescriptorLocation<Option<usize>>;

fn conflicts(fields: &OverlappingFields, left: &PlacePath, right: &PlacePath) -> bool {
    match (left.root, right.root) {
        (Some(first), Some(second)) => {
            first == second && may_overlap(fields, &left.path, &right.path)
        }
        (None, _) | (_, None) => true,
    }
}

pub fn must_equal(left: &PlacePath, right: &PlacePath) -> bool {
    left.root.is_some() && left == right && left.path.iter().all(exact_segment)
}

// Only accept a rank on the same concrete array. Every increasing edge
// in a cyclic component must compare the same dimension.
fn increasing_to(held: &PlacePath, other: &PlacePath, proved: bool) -> bool {
    let (Some((before, left)), Some((after, right))) =
        (held.path.split_last(), other.path.split_last())
    else {
        return false;
    };
    if held.root.is_none()
        || held.root != other.root
        || left != right
        || !left.iter().all(exact_segment)
    {
        return false;
    }
    match (before, after) {
        (Segment::FixedIndex(first), Segment::FixedIndex(second)) => first < second,
        (Segment::RuntimeIndex { .. }, Segment::RuntimeIndex { .. } | Segment::FixedIndex(_))
        | (Segment::FixedIndex(_), Segment::RuntimeIndex { .. }) => proved,
        _ => false,
    }
}

fn exact_segment(segment: &Segment) -> bool {
    matches!(
        segment,
        Segment::Field(_) | Segment::FixedIndex(_) | Segment::Referent
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Guard,
    Obligation,
    ChannelSender,
    ChannelReceiver,
    Permit,
    InterruptMaskGuard,
    TaskCompletion,
    WorkerCapacity,
}

/// Directional resource side in the Token-Wait DAG. Bounded channels separate
/// their producer (`ChannelSender`) and consumer (`ChannelReceiver`) sides on
/// the same underlying slot so `send` waits on `ChannelReceiver(slot)` while
/// `receive` waits on `ChannelSender(slot)`. Tasks carry `TaskCompletion`
/// obligations and finite-pool `WorkerCapacity` occupancy independently so
/// `TaskLifecycle::finish` detects both circular completion and pool starvation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceRole {
    Lock,
    Obligation,
    ChannelSender,
    ChannelReceiver,
    Permit,
    InterruptMask,
    TaskCompletion,
    WorkerCapacity,
}

impl Kind {
    pub const fn role(self) -> ResourceRole {
        match self {
            Self::Guard => ResourceRole::Lock,
            Self::Obligation => ResourceRole::Obligation,
            Self::ChannelSender => ResourceRole::ChannelSender,
            Self::ChannelReceiver => ResourceRole::ChannelReceiver,
            Self::Permit => ResourceRole::Permit,
            Self::InterruptMaskGuard => ResourceRole::InterruptMask,
            Self::TaskCompletion => ResourceRole::TaskCompletion,
            Self::WorkerCapacity => ResourceRole::WorkerCapacity,
        }
    }

    /// Task completion and worker capacity obligations are settled by the
    /// runtime on trap (`TaskOutcome::Failed`) and cooperatively preserved
    /// across worker activation parks, unlike concrete synchronization tokens.
    pub const fn is_task_obligation(self) -> bool {
        matches!(self, Self::TaskCompletion | Self::WorkerCapacity)
    }
}

fn is_paired_channel_endpoint(held: Kind, wait_role: ResourceRole) -> bool {
    matches!(
        (held, wait_role),
        (Kind::ChannelSender, ResourceRole::ChannelReceiver)
            | (Kind::ChannelReceiver, ResourceRole::ChannelSender)
    )
}

#[derive(Clone, Copy)]
pub struct Token<'a> {
    pub kind: Kind,
    pub resource: &'a PlacePath,
}

#[derive(Clone, Copy)]
pub struct Wait<'a> {
    pub role: ResourceRole,
    pub target: &'a PlacePath,
    /// Live slots with checked strict index inequalities for this wait only.
    /// A runtime index identifier by itself provides no ordering evidence.
    pub smaller_slots: &'a [usize],
    /// Live slots proved to hold the exact opposite endpoint of the same
    /// channel being operated on (`ChannelSender(s)` at `send(s)` or
    /// `ChannelReceiver(s)` at `receive(s)`). Because `send` parks only when
    /// `s` is full and `receive` parks only when `s` is empty, the operated-on
    /// endpoint never obstructs its own opposite side on the same slot.
    pub paired_slots: &'a [usize],
}

#[derive(Clone, Copy)]
pub enum Effect<'a> {
    Local,
    RecoverableCrash,
    DomainAbort,
    UnrankedBackEdge,
    RankedRecursion,
    StoreTokenInShared,
    PassTokenToForeign,
    ExternalBlock,
    /// Blocking OS wait reaching `core::WaitWake` outside the sealed `omega::core`
    /// linear synchronization primitives. Unlike external I/O, holding any live
    /// synchronization token across an unchecked `WaitWake` wait fails closed.
    InternalWaitWake,
    ExternalSuspend,
    /// Cooperative activation parking (`activation::park`, `park_shared`,
    /// `park_mutable`) returns control to Omega scheduler code and cannot
    /// carry any live synchronization token across the suspension point.
    InternalSuspend,
    Wait(Wait<'a>),
    /// All waits of a synchronous callback, instantiated at this call.
    /// Report other effects (including external blocking) at the same site.
    Callback(&'a [Wait<'a>]),
    UnknownCallback,
}

pub struct Site<'a> {
    pub live: &'a [Token<'a>],
    pub effect: Effect<'a>,
    /// Installed handlers eligible to preempt this context.
    pub handlers: &'a [Handler<'a>],
}

pub struct Handler<'a> {
    pub lock: &'a PlacePath,
    /// Proven coverage for this source through release of the guard.
    pub covered_by_mask: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    Crash,
    BackEdge,
    Escape,
    TokenSuspend,
    UncheckedWaitWake,
    MaskedWait,
    UnknownCallback,
    Cycle,
    CircularCompletion,
    CapacityExhausted,
    UnprovedAlias,
}

struct Edge<'a> {
    site: usize,
    held_role: ResourceRole,
    held: &'a PlacePath,
    target_role: ResourceRole,
    target: &'a PlacePath,
    increasing: bool,
}

/// Return the offending site index so callers retain their own Psi locations.
pub fn verify(fields: &OverlappingFields, sites: &[Site<'_>]) -> Result<(), (usize, Failure)> {
    let mut edges = Vec::new();
    for (site, snapshot) in sites.iter().enumerate() {
        let live = snapshot.live;
        let masked = live
            .iter()
            .any(|token| token.kind == Kind::InterruptMaskGuard);
        let has_sync_token = live.iter().any(|token| !token.kind.is_task_obligation());
        let waits = match snapshot.effect {
            Effect::StoreTokenInShared | Effect::PassTokenToForeign => {
                return Err((site, Failure::Escape));
            }
            Effect::RecoverableCrash if has_sync_token => return Err((site, Failure::Crash)),
            Effect::UnrankedBackEdge if !live.is_empty() => return Err((site, Failure::BackEdge)),
            Effect::ExternalBlock
            | Effect::InternalWaitWake
            | Effect::ExternalSuspend
            | Effect::InternalSuspend
                if masked =>
            {
                return Err((site, Failure::MaskedWait));
            }
            Effect::InternalSuspend if has_sync_token => {
                return Err((site, Failure::TokenSuspend));
            }
            Effect::InternalWaitWake if has_sync_token => {
                return Err((site, Failure::UncheckedWaitWake));
            }
            Effect::UnknownCallback => return Err((site, Failure::UnknownCallback)),
            Effect::Wait(ref wait) => std::slice::from_ref(wait),
            Effect::Callback(waits) => waits,
            Effect::Local
            | Effect::DomainAbort
            | Effect::RankedRecursion
            | Effect::RecoverableCrash
            | Effect::UnrankedBackEdge
            | Effect::ExternalBlock
            | Effect::InternalWaitWake
            | Effect::ExternalSuspend
            | Effect::InternalSuspend => &[],
        };
        if masked && !waits.is_empty() {
            return Err((site, Failure::MaskedWait));
        }
        for (slot, token) in live.iter().enumerate() {
            let held = token.resource;
            let held_role = token.kind.role();
            for wait in waits {
                if is_paired_channel_endpoint(token.kind, wait.role)
                    && (wait.paired_slots.contains(&slot) || must_equal(held, wait.target))
                {
                    continue;
                }
                edges.push(Edge {
                    site,
                    held_role,
                    held,
                    target_role: wait.role,
                    target: wait.target,
                    increasing: held_role == wait.role
                        && increasing_to(held, wait.target, wait.smaller_slots.contains(&slot)),
                });
            }
            if token.kind == Kind::Guard {
                for handler in snapshot.handlers {
                    if !masked || !handler.covered_by_mask {
                        edges.push(Edge {
                            site,
                            held_role: ResourceRole::Lock,
                            held,
                            target_role: ResourceRole::Lock,
                            target: handler.lock,
                            increasing: false,
                        });
                    }
                }
            }
        }
    }
    if let Some((site, _)) = cycle(&edges, |left_role, left, right_role, right| {
        left_role == right_role && conflicts(fields, left, right)
    }) {
        return Err(
            match cycle(&edges, |left_role, left, right_role, right| {
                left_role == right_role && must_equal(left, right)
            }) {
                Some((definite, _)) => match cycle(&edges, |left_role, left, right_role, right| {
                    left_role != ResourceRole::WorkerCapacity
                        && left_role == right_role
                        && must_equal(left, right)
                }) {
                    Some((non_capacity, true)) => (non_capacity, Failure::CircularCompletion),
                    Some((non_capacity, false)) => (non_capacity, Failure::Cycle),
                    None => (definite, Failure::CapacityExhausted),
                },
                None => (site, Failure::UnprovedAlias),
            },
        );
    }
    Ok(())
}

// Kosaraju over wait edges: a request can continue at every overlapping
// holder. Overlap is not transitive, so merging alias classes is unsound.
// Enumerate neighbours on demand in both directions for linear scratch and
// quadratic comparisons, with no recursion on user-controlled graph depth.
// Returns `(site, scc_has_task_completion)` for the first unordered cyclic SCC.
fn cycle<'a>(
    edges: &[Edge<'a>],
    adjacent: impl Fn(ResourceRole, &'a PlacePath, ResourceRole, &'a PlacePath) -> bool,
) -> Option<(usize, bool)> {
    let mut seen = vec![false; edges.len()];
    let mut finished = Vec::with_capacity(edges.len());
    let mut stack = Vec::new();
    for start in 0..edges.len() {
        if std::mem::replace(&mut seen[start], true) {
            continue;
        }
        stack.push((start, 0));
        while let Some((current, next)) = stack.last_mut() {
            if *next == edges.len() {
                finished.push(*current);
                stack.pop();
            } else {
                let candidate = *next;
                *next += 1;
                if !seen[candidate]
                    && adjacent(
                        edges[*current].target_role,
                        edges[*current].target,
                        edges[candidate].held_role,
                        edges[candidate].held,
                    )
                {
                    seen[candidate] = true;
                    stack.push((candidate, 0));
                }
            }
        }
    }

    seen.fill(false);
    let mut pending = Vec::new();
    for start in finished.into_iter().rev() {
        if std::mem::replace(&mut seen[start], true) {
            continue;
        }
        pending.push(start);
        let mut cyclic = adjacent(
            edges[start].target_role,
            edges[start].target,
            edges[start].held_role,
            edges[start].held,
        );
        let mut unordered = None;
        let mut has_completion = false;
        while let Some(current) = pending.pop() {
            let edge = &edges[current];
            let array = |place: &'a PlacePath| place.path.split_last().map(|(_, prefix)| prefix);
            if !edge.increasing
                || edge.held_role != edges[start].held_role
                || array(edge.held) != array(edges[start].held)
            {
                unordered = Some(edge.site);
            }
            if edge.held_role == ResourceRole::TaskCompletion
                || edge.target_role == ResourceRole::TaskCompletion
            {
                has_completion = true;
            }
            for (index, predecessor) in edges.iter().enumerate() {
                if !seen[index]
                    && adjacent(
                        predecessor.target_role,
                        predecessor.target,
                        edge.held_role,
                        edge.held,
                    )
                {
                    seen[index] = true;
                    cyclic = true;
                    pending.push(index);
                }
            }
        }
        // A concrete cycle cannot strictly increase at every step. Keep
        // ordered requests in the SCC so mixed cycles still fail closed.
        if cyclic && let Some(site) = unordered {
            return Some((site, has_completion));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use Effect::*;
    use Kind::*;
    use Segment::*;
    use semantic_vocabulary::StructuralFieldId;
    fn verify(sites: &[Site<'_>]) -> Result<(), (usize, Failure)> {
        super::verify(&OverlappingFields::default(), sites)
    }
    fn aliases(left: &PlacePath, right: &PlacePath) -> bool {
        conflicts(&OverlappingFields::default(), left, right)
    }

    fn place(root: usize) -> &'static PlacePath {
        const fn resource(root: usize) -> PlacePath {
            PlacePath {
                root: Some(root),
                path: Vec::new(),
            }
        }
        static RESOURCES: [PlacePath; 5] = [
            resource(0),
            resource(1),
            resource(2),
            resource(3),
            resource(4),
        ];
        &RESOURCES[root]
    }

    fn token(kind: Kind, resource: &PlacePath) -> Token<'_> {
        Token { kind, resource }
    }

    fn site<'a>(live: &'a [Token<'a>], effect: Effect<'a>) -> Site<'a> {
        Site {
            live,
            effect,
            handlers: &[],
        }
    }

    fn request_for(role: ResourceRole, target: &PlacePath) -> super::Wait<'_> {
        super::Wait {
            role,
            target,
            smaller_slots: &[],
            paired_slots: &[],
        }
    }

    fn request(target: &PlacePath) -> super::Wait<'_> {
        request_for(ResourceRole::Lock, target)
    }

    #[test]
    fn overlap_is_symmetric_but_not_transitive_and_equality_requires_precision() {
        let field = |number| Field(StructuralFieldId::new(number).unwrap());
        let projections = [
            vec![],
            vec![field(1)],
            vec![field(2)],
            vec![field(1), FixedIndex(0)],
            vec![field(1), AnyElement],
            vec![field(1), FixedIndex(1)],
        ];
        let mut paths: Vec<_> = projections
            .into_iter()
            .map(|path| PlacePath {
                root: Some(0),
                path,
            })
            .collect();
        paths.extend([
            place(1).clone(),
            PlacePath {
                root: None,
                path: vec![],
            },
            place(0).clone(),
        ]);
        let paths: Vec<_> = paths.iter().collect();
        for &left in &paths {
            assert!(aliases(left, left));
            for &right in &paths {
                assert_eq!(aliases(left, right), aliases(right, left));
                assert_eq!(must_equal(left, right), must_equal(right, left));
                if must_equal(left, right) {
                    assert!(aliases(left, right));
                    for &third in &paths {
                        assert!(!must_equal(right, third) || must_equal(left, third));
                    }
                }
            }
        }
        assert!(must_equal(paths[0], paths[8]));
        assert!(aliases(paths[0], paths[1]));
        assert!(!must_equal(paths[0], paths[1]));
        assert!(!aliases(paths[1], paths[2]));
        assert!(aliases(paths[3], paths[4]) && aliases(paths[4], paths[5]));
        assert!(!aliases(paths[3], paths[5]));
        assert!(!must_equal(paths[4], paths[4]));
        assert!(aliases(paths[7], paths[6]));
        assert!(!must_equal(paths[7], paths[7]));
        assert_eq!(
            verify(&[site(&[token(Guard, paths[1])], Wait(request(paths[2])))]),
            Ok(())
        );
    }

    #[test]
    fn local_rules_apply_to_each_live_kind_and_end_at_consumption() {
        for kind in [
            Guard,
            Obligation,
            ChannelSender,
            ChannelReceiver,
            Permit,
            InterruptMaskGuard,
        ] {
            let live = [token(kind, place(0))];
            for (effect, failure) in [
                (RecoverableCrash, Failure::Crash),
                (UnrankedBackEdge, Failure::BackEdge),
            ] {
                assert_eq!(verify(&[site(&live, effect)]), Err((0, failure)));
                assert_eq!(verify(&[site(&[], effect)]), Ok(()));
            }
            for effect in [DomainAbort, RankedRecursion, Local] {
                assert_eq!(verify(&[site(&live, effect)]), Ok(()));
            }
            for effect in [StoreTokenInShared, PassTokenToForeign] {
                assert_eq!(verify(&[site(&live, effect)]), Err((0, Failure::Escape)));
            }
        }
    }

    #[test]
    fn locked_external_write_and_suspend_are_allowed_unless_masked() {
        for kind in [Guard, Obligation, ChannelSender, ChannelReceiver, Permit] {
            let live = [token(kind, place(0)), token(InterruptMaskGuard, place(1))];
            for effect in [
                ExternalBlock,
                ExternalSuspend,
                Wait(request(place(2))),
                Callback(&[request(place(2))]),
            ] {
                assert_eq!(verify(&[site(&live[..1], effect)]), Ok(()));
                assert_eq!(
                    verify(&[site(&live, effect)]),
                    Err((0, Failure::MaskedWait))
                );
            }
            assert_eq!(verify(&[site(&live, Callback(&[]))]), Ok(()));
        }
    }

    #[test]
    fn reverse_wait_closes_lock_and_mixed_cycles_including_callbacks() {
        let guard = [token(Guard, place(0))];
        for kind in [Guard, Obligation, ChannelSender, ChannelReceiver, Permit] {
            let held = [token(kind, place(1))];
            let forward = || site(&guard, Wait(request_for(kind.role(), place(1))));
            assert_eq!(
                verify(&[forward(), site(&held, Wait(request(place(2))))]),
                Ok(())
            );
            for effect in [
                Wait(request(place(0))),
                Callback(&[request(place(2)), request(place(0))]),
            ] {
                assert!(matches!(
                    verify(&[forward(), site(&held, effect)]),
                    Err((_, Failure::Cycle))
                ));
            }
        }
        assert_eq!(
            verify(&[site(&guard, UnknownCallback)]),
            Err((0, Failure::UnknownCallback))
        );
        assert_eq!(
            verify(&[site(&guard, Wait(request(place(0))))]),
            Err((0, Failure::Cycle))
        );
    }

    #[test]
    fn every_holder_participates_in_transitive_cycles() {
        let held = [token(Permit, place(3)), token(Guard, place(0))];
        let sender = [token(ChannelSender, place(1))];
        let reply = [token(Obligation, place(2))];
        let check = |role, target| {
            verify(&[
                site(
                    &held,
                    Wait(request_for(ResourceRole::ChannelSender, place(1))),
                ),
                site(
                    &sender,
                    Wait(request_for(ResourceRole::Obligation, place(2))),
                ),
                site(&reply, Wait(request_for(role, place(target)))),
            ])
        };
        assert_eq!(check(ResourceRole::Lock, 4), Ok(()));
        assert!(matches!(
            check(ResourceRole::Lock, 0),
            Err((_, Failure::Cycle))
        ));
        assert!(matches!(
            check(ResourceRole::Permit, 3),
            Err((_, Failure::Cycle))
        ));
    }

    #[test]
    fn directional_channel_nodes_admit_producer_consumer_and_reject_deadlocks() {
        // Two-thread producer/consumer on the same slot: paired opposite sides do not cycle.
        let producer = [token(ChannelSender, place(0))];
        let consumer = [token(ChannelReceiver, place(0))];
        assert_eq!(
            verify(&[
                site(
                    &producer,
                    Wait(request_for(ResourceRole::ChannelReceiver, place(0))),
                ),
                site(
                    &consumer,
                    Wait(request_for(ResourceRole::ChannelSender, place(0))),
                ),
            ]),
            Ok(())
        );

        // Single-thread holding both endpoints and sending into a full/unknown slot self-deadlocks.
        let both = [
            token(ChannelSender, place(0)),
            token(ChannelReceiver, place(0)),
        ];
        assert_eq!(
            verify(&[site(
                &both,
                Wait(request_for(ResourceRole::ChannelReceiver, place(0))),
            )]),
            Err((0, Failure::Cycle))
        );
        // Single-thread holding both endpoints and receiving from an empty/unknown slot self-deadlocks.
        assert_eq!(
            verify(&[site(
                &both,
                Wait(request_for(ResourceRole::ChannelSender, place(0))),
            )]),
            Err((0, Failure::Cycle))
        );

        // Cross-thread lock + channel backpressure cycle:
        // Thread A holds Guard(1) and waits on Receiver(0); Thread B holds Receiver(0) and waits on Lock(1).
        let guard_and_sender = [token(Guard, place(1)), token(ChannelSender, place(0))];
        assert!(matches!(
            verify(&[
                site(
                    &guard_and_sender,
                    Wait(request_for(ResourceRole::ChannelReceiver, place(0))),
                ),
                site(&consumer, Wait(request_for(ResourceRole::Lock, place(1)))),
            ]),
            Err((_, Failure::Cycle))
        ));

        // Two-channel backpressure cycle:
        // Thread A holds Receiver(1) + Sender(0) and sends on 0; Thread B holds Receiver(0) + Sender(1) and sends on 1.
        let thread_a = [
            token(ChannelReceiver, place(1)),
            token(ChannelSender, place(0)),
        ];
        let thread_b = [
            token(ChannelReceiver, place(0)),
            token(ChannelSender, place(1)),
        ];
        assert!(matches!(
            verify(&[
                site(
                    &thread_a,
                    Wait(request_for(ResourceRole::ChannelReceiver, place(0))),
                ),
                site(
                    &thread_b,
                    Wait(request_for(ResourceRole::ChannelReceiver, place(1))),
                ),
            ]),
            Err((_, Failure::Cycle))
        ));

        // Paired slot evidence survives root widening (unknown root) only for the proved paired slot.
        let unknown_path = PlacePath {
            root: None,
            path: vec![],
        };
        let widened_producer = [token(ChannelSender, &unknown_path)];
        let widened_consumer = [token(ChannelReceiver, &unknown_path)];
        let paired_send = super::Wait {
            role: ResourceRole::ChannelReceiver,
            target: &unknown_path,
            smaller_slots: &[],
            paired_slots: &[0],
        };
        let paired_recv = super::Wait {
            role: ResourceRole::ChannelSender,
            target: &unknown_path,
            smaller_slots: &[],
            paired_slots: &[0],
        };
        assert_eq!(
            verify(&[
                site(&widened_producer, Wait(paired_send)),
                site(&widened_consumer, Wait(paired_recv)),
            ]),
            Ok(())
        );
        // Without paired-slot proof on unknown roots, cross-alias fails closed as UnprovedAlias.
        assert!(matches!(
            verify(&[
                site(
                    &widened_producer,
                    Wait(request_for(ResourceRole::ChannelReceiver, &unknown_path)),
                ),
                site(
                    &widened_consumer,
                    Wait(request_for(ResourceRole::ChannelSender, &unknown_path)),
                ),
            ]),
            Err((_, Failure::UnprovedAlias))
        ));
    }

    #[test]
    fn irq_preemption_needs_coverage_and_composes_with_waits() {
        let held = [token(Guard, place(0)), token(InterruptMaskGuard, place(2))];
        let handlers = [Handler {
            lock: place(0),
            covered_by_mask: true,
        }];
        let mut snapshot = Site {
            handlers: &handlers,
            ..site(&held[..1], Local)
        };
        assert_eq!(
            verify(std::slice::from_ref(&snapshot)),
            Err((0, Failure::Cycle))
        );
        snapshot.live = &held;
        assert_eq!(verify(std::slice::from_ref(&snapshot)), Ok(()));
        let uncovered = [Handler {
            lock: place(0),
            covered_by_mask: false,
        }];
        snapshot.handlers = &uncovered;
        assert_eq!(
            verify(std::slice::from_ref(&snapshot)),
            Err((0, Failure::Cycle))
        );
        let other = [Handler {
            lock: place(1),
            covered_by_mask: false,
        }];
        snapshot.handlers = &other;
        assert_eq!(verify(std::slice::from_ref(&snapshot)), Ok(()));
        assert!(matches!(
            verify(&[
                snapshot,
                site(&[token(Guard, place(1))], Wait(request(place(0))))
            ]),
            Err((_, Failure::Cycle))
        ));
    }

    #[test]
    fn indexed_locks_require_pair_specific_order_and_keep_cross_resource_edges() {
        let index = |number| RuntimeIndex {
            selector: semantic_vocabulary::ValueId::new(number).unwrap(),
        };
        let first = &PlacePath {
            root: Some(0),
            path: vec![index(1)],
        };
        let second = &PlacePath {
            root: Some(0),
            path: vec![index(2)],
        };
        assert!(aliases(first, second));
        assert!(!must_equal(first, first));
        let field = |number| Field(StructuralFieldId::new(number).unwrap());
        let left = PlacePath {
            root: Some(0),
            path: vec![index(1), field(1)],
        };
        let right = PlacePath {
            root: Some(0),
            path: vec![index(2), field(2)],
        };
        assert!(!aliases(&left, &right));
        let live = [token(Guard, first), token(Guard, first)];
        let ordered = super::Wait {
            role: ResourceRole::Lock,
            target: second,
            smaller_slots: &[0],
            paired_slots: &[],
        };
        let forward = || site(&live[..1], Wait(ordered));
        assert_eq!(
            verify(&[site(&live[..1], Wait(request(second)))]),
            Err((0, Failure::UnprovedAlias))
        );
        assert_eq!(verify(&[forward()]), Ok(()));
        assert_eq!(
            verify(&[site(&live, Wait(ordered))]),
            Err((0, Failure::UnprovedAlias))
        );
        let high = &PlacePath {
            root: Some(0),
            path: vec![FixedIndex(8)],
        };
        let low = &PlacePath {
            root: Some(0),
            path: vec![FixedIndex(1)],
        };
        let high_guard = [token(Guard, high)];
        let descending = || site(&high_guard, Wait(request(low)));
        assert_eq!(verify(&[descending()]), Ok(()));
        assert_eq!(
            verify(&[forward(), descending()]),
            Err((1, Failure::UnprovedAlias))
        );
    }

    #[test]
    fn internal_suspend_rejects_held_tokens_and_masked_interrupts() {
        // Parking with no live tokens is admitted.
        assert_eq!(verify(&[site(&[], InternalSuspend)]), Ok(()));

        // External suspension permits an ordinary Guard, but forbids InterruptMaskGuard.
        let guard = [token(Guard, place(0))];
        let mask = [token(InterruptMaskGuard, place(1))];
        assert_eq!(verify(&[site(&guard, ExternalSuspend)]), Ok(()));
        assert_eq!(
            verify(&[site(&mask, ExternalSuspend)]),
            Err((0, Failure::MaskedWait))
        );
        // Raw WaitWake outside sealed core primitives fails closed while holding
        // any live synchronization token, and forbids masked execution.
        assert_eq!(verify(&[site(&[], Effect::InternalWaitWake)]), Ok(()));
        assert_eq!(
            verify(&[site(&guard, Effect::InternalWaitWake)]),
            Err((0, Failure::UncheckedWaitWake))
        );
        assert_eq!(
            verify(&[site(&mask, Effect::InternalWaitWake)]),
            Err((0, Failure::MaskedWait))
        );

        // Internal cooperative park forbids every live synchronization token,
        // preserving MaskedWait precedence when InterruptMaskGuard is live.
        for kind in [Guard, Obligation, ChannelSender, ChannelReceiver, Permit] {
            let held = [token(kind, place(0))];
            assert_eq!(
                verify(&[site(&held, InternalSuspend)]),
                Err((0, Failure::TokenSuspend))
            );
        }
        let guard_and_mask = [token(Guard, place(0)), token(InterruptMaskGuard, place(1))];
        assert_eq!(
            verify(&[site(&mask, InternalSuspend)]),
            Err((0, Failure::MaskedWait))
        );
        assert_eq!(
            verify(&[site(&guard_and_mask, InternalSuspend)]),
            Err((0, Failure::MaskedWait))
        );
    }

    #[test]
    fn task_completion_and_worker_capacity_rules() {
        // Workers holding only task obligations may trap (settling as TaskOutcome::Failed)
        // or cooperatively park, but cannot cross unranked terminates? back-edges.
        let task_only = [
            token(TaskCompletion, place(0)),
            token(WorkerCapacity, place(2)),
        ];
        assert_eq!(verify(&[site(&task_only, RecoverableCrash)]), Ok(()));
        assert_eq!(verify(&[site(&task_only, InternalSuspend)]), Ok(()));
        assert_eq!(
            verify(&[site(&task_only, UnrankedBackEdge)]),
            Err((0, Failure::BackEdge))
        );

        // Combining a task obligation with a real Guard restores Crash and TokenSuspend rules.
        let task_and_guard = [
            token(TaskCompletion, place(0)),
            token(WorkerCapacity, place(2)),
            token(Guard, place(3)),
        ];
        assert_eq!(
            verify(&[site(&task_and_guard, RecoverableCrash)]),
            Err((0, Failure::Crash))
        );
        assert_eq!(
            verify(&[site(&task_and_guard, InternalSuspend)]),
            Err((0, Failure::TokenSuspend))
        );

        // Mutual task completion cycle -> CircularCompletion.
        let task_a = [token(TaskCompletion, place(0))];
        let task_b = [token(TaskCompletion, place(1))];
        assert!(matches!(
            verify(&[
                site(
                    &task_a,
                    Wait(request_for(ResourceRole::TaskCompletion, place(1)))
                ),
                site(
                    &task_b,
                    Wait(request_for(ResourceRole::TaskCompletion, place(0)))
                ),
            ]),
            Err((_, Failure::CircularCompletion))
        ));

        // Self task completion cycle -> CircularCompletion.
        assert_eq!(
            verify(&[site(
                &task_a,
                Wait(request_for(ResourceRole::TaskCompletion, place(0))),
            )]),
            Err((0, Failure::CircularCompletion))
        );

        // Mixed Lock + TaskCompletion cycle (even when WorkerCapacity is also present) -> CircularCompletion.
        let lock_holder = [token(Guard, place(4))];
        let worker_b = [
            token(TaskCompletion, place(1)),
            token(WorkerCapacity, place(2)),
        ];
        assert!(matches!(
            verify(&[
                site(
                    &lock_holder,
                    Wait(request_for(ResourceRole::TaskCompletion, place(1))),
                ),
                site(
                    &lock_holder,
                    Wait(request_for(ResourceRole::WorkerCapacity, place(2))),
                ),
                site(&worker_b, Wait(request_for(ResourceRole::Lock, place(4)))),
            ]),
            Err((_, Failure::CircularCompletion))
        ));

        // Parent task on pool 2 awaiting child on same pool 2 (no completion cycle) -> CapacityExhausted.
        let parent_same_pool = [
            token(TaskCompletion, place(0)),
            token(WorkerCapacity, place(2)),
        ];
        assert!(matches!(
            verify(&[
                site(
                    &parent_same_pool,
                    Wait(request_for(ResourceRole::TaskCompletion, place(1))),
                ),
                site(
                    &parent_same_pool,
                    Wait(request_for(ResourceRole::WorkerCapacity, place(2))),
                ),
            ]),
            Err((_, Failure::CapacityExhausted))
        ));

        // Parent task on pool 2 awaiting child on distinct pool 3 -> admitted.
        assert_eq!(
            verify(&[
                site(
                    &parent_same_pool,
                    Wait(request_for(ResourceRole::TaskCompletion, place(1))),
                ),
                site(
                    &parent_same_pool,
                    Wait(request_for(ResourceRole::WorkerCapacity, place(3))),
                ),
            ]),
            Ok(())
        );

        // Two-pool capacity cycle (pool 2 -> pool 3 -> pool 2) with acyclic task chain -> CapacityExhausted.
        let middle_task_in_third_pool = [
            token(TaskCompletion, place(1)),
            token(WorkerCapacity, place(3)),
        ];
        assert!(matches!(
            verify(&[
                site(
                    &parent_same_pool,
                    Wait(request_for(ResourceRole::TaskCompletion, place(1))),
                ),
                site(
                    &parent_same_pool,
                    Wait(request_for(ResourceRole::WorkerCapacity, place(3))),
                ),
                site(
                    &middle_task_in_third_pool,
                    Wait(request_for(ResourceRole::TaskCompletion, place(4))),
                ),
                site(
                    &middle_task_in_third_pool,
                    Wait(request_for(ResourceRole::WorkerCapacity, place(2))),
                ),
            ]),
            Err((_, Failure::CapacityExhausted))
        ));

        // Unrelated Lock cycle inside two tasks stays LockOrderCycle (not CircularCompletion/CapacityExhausted).
        let worker_a_lock = [
            token(TaskCompletion, place(0)),
            token(WorkerCapacity, place(2)),
            token(Guard, place(3)),
        ];
        let worker_b_lock = [
            token(TaskCompletion, place(1)),
            token(WorkerCapacity, place(2)),
            token(Guard, place(4)),
        ];
        assert!(matches!(
            verify(&[
                site(
                    &worker_a_lock,
                    Wait(request_for(ResourceRole::Lock, place(4)))
                ),
                site(
                    &worker_b_lock,
                    Wait(request_for(ResourceRole::Lock, place(3)))
                ),
            ]),
            Err((_, Failure::Cycle))
        ));
    }
}
