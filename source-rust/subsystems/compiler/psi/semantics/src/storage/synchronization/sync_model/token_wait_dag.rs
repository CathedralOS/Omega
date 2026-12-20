//! Check a closed composition of live-token snapshots. Linearity owns normal
//! consumption. The producer supplies every feasible site, including guard
//! lifetimes with no explicit wait, and expands callback contracts at the call.

use terminal_psi::StructuralPathSegment as Segment;

/// Roots identify storage across the entire composition, never parameter
/// numbers. Resolve borrows and paired endpoints to their common resource
/// before projecting. An unresolved origin can alias any storage.
#[derive(Clone, Copy, Debug)]
pub struct PlacePath<'a> {
    pub root: Option<usize>,
    pub path: &'a [Segment],
}

impl PlacePath<'_> {
    pub fn may_overlap(self, other: Self) -> bool {
        match (self.root, other.root) {
            (Some(left), Some(right)) => {
                left == right && crate::structural_paths_may_overlap(self.path, other.path)
            }
            (None, _) | (_, None) => true,
        }
    }

    pub fn must_equal(self, other: Self) -> bool {
        self.root.is_some()
            && self.root == other.root
            && self.path == other.path
            && self.path.iter().all(exact_segment)
    }

    // Only accept a rank on the same concrete array. Every increasing edge
    // in a cyclic component must compare the same dimension.
    fn increasing_to(self, other: Self, proved: bool) -> bool {
        let (Some((before, left)), Some((after, right))) =
            (self.path.split_last(), other.path.split_last())
        else {
            return false;
        };
        if self.root.is_none()
            || self.root != other.root
            || left != right
            || !left.iter().all(exact_segment)
        {
            return false;
        }
        match (before, after) {
            (Segment::FixedIndex(first), Segment::FixedIndex(second)) => first < second,
            (
                Segment::RuntimeIndex { .. },
                Segment::RuntimeIndex { .. } | Segment::FixedIndex(_),
            )
            | (Segment::FixedIndex(_), Segment::RuntimeIndex { .. }) => proved,
            _ => false,
        }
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
    Permit,
    InterruptMaskGuard,
}

#[derive(Clone, Copy)]
pub struct Token<'a> {
    pub kind: Kind,
    pub resource: PlacePath<'a>,
}

#[derive(Clone, Copy)]
pub struct Wait<'a> {
    pub target: PlacePath<'a>,
    /// Live slots with checked strict index inequalities for this wait only.
    /// A runtime index identifier by itself provides no ordering evidence.
    pub smaller_slots: &'a [usize],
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
    ExternalSuspend,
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
    pub lock: PlacePath<'a>,
    /// Proven coverage for this source through release of the guard.
    pub covered_by_mask: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    Crash,
    BackEdge,
    Escape,
    MaskedWait,
    UnknownCallback,
    Cycle,
    UnprovedAlias,
}

struct Edge<'a> {
    site: usize,
    held: PlacePath<'a>,
    target: PlacePath<'a>,
    increasing: bool,
}

/// Return the offending site index so callers retain their own Psi locations.
pub fn verify(sites: &[Site<'_>]) -> Result<(), (usize, Failure)> {
    let mut edges = Vec::new();
    for (site, snapshot) in sites.iter().enumerate() {
        let live = snapshot.live;
        let masked = live
            .iter()
            .any(|token| token.kind == Kind::InterruptMaskGuard);
        let waits = match snapshot.effect {
            Effect::StoreTokenInShared | Effect::PassTokenToForeign => {
                return Err((site, Failure::Escape));
            }
            Effect::RecoverableCrash if !live.is_empty() => return Err((site, Failure::Crash)),
            Effect::UnrankedBackEdge if !live.is_empty() => return Err((site, Failure::BackEdge)),
            Effect::ExternalBlock | Effect::ExternalSuspend if masked => {
                return Err((site, Failure::MaskedWait));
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
            | Effect::ExternalSuspend => &[],
        };
        if masked && !waits.is_empty() {
            return Err((site, Failure::MaskedWait));
        }
        for (slot, token) in live.iter().enumerate() {
            let held = token.resource;
            for wait in waits {
                edges.push(Edge {
                    site,
                    held,
                    target: wait.target,
                    increasing: held.increasing_to(wait.target, wait.smaller_slots.contains(&slot)),
                });
            }
            if token.kind == Kind::Guard {
                for handler in snapshot.handlers {
                    if !masked || !handler.covered_by_mask {
                        edges.push(Edge {
                            site,
                            held,
                            target: handler.lock,
                            increasing: false,
                        });
                    }
                }
            }
        }
    }
    if let Some(site) = cycle(&edges, PlacePath::may_overlap) {
        return Err(match cycle(&edges, PlacePath::must_equal) {
            Some(definite) => (definite, Failure::Cycle),
            None => (site, Failure::UnprovedAlias),
        });
    }
    Ok(())
}

// Kosaraju over wait edges: a request can continue at every overlapping
// holder. Overlap is not transitive, so merging alias classes is unsound.
// Enumerate neighbours on demand in both directions for linear scratch and
// quadratic comparisons, with no recursion on user-controlled graph depth.
fn cycle<'a>(
    edges: &[Edge<'a>],
    adjacent: fn(PlacePath<'a>, PlacePath<'a>) -> bool,
) -> Option<usize> {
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
                if !seen[candidate] && adjacent(edges[*current].target, edges[candidate].held) {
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
        let mut cyclic = adjacent(edges[start].target, edges[start].held);
        let mut unordered = None;
        while let Some(current) = pending.pop() {
            let edge = &edges[current];
            if !edge.increasing || edge.held.path.len() != edges[start].held.path.len() {
                unordered = Some(edge.site);
            }
            for (index, predecessor) in edges.iter().enumerate() {
                if !seen[index] && adjacent(predecessor.target, edge.held) {
                    seen[index] = true;
                    cyclic = true;
                    pending.push(index);
                }
            }
        }
        // A concrete cycle cannot strictly increase at every step. Keep
        // ordered requests in the SCC so mixed cycles still fail closed.
        if cyclic && unordered.is_some() {
            return unordered;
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
    use terminal_psi::TerminalIdentityIndex;

    fn place(root: usize) -> PlacePath<'static> {
        PlacePath {
            root: Some(root),
            path: &[],
        }
    }

    fn token(kind: Kind, resource: PlacePath<'_>) -> Token<'_> {
        Token { kind, resource }
    }

    fn site<'a>(live: &'a [Token<'a>], effect: Effect<'a>) -> Site<'a> {
        Site {
            live,
            effect,
            handlers: &[],
        }
    }

    fn request(target: PlacePath<'_>) -> super::Wait<'_> {
        super::Wait {
            target,
            smaller_slots: &[],
        }
    }

    #[test]
    fn overlap_is_symmetric_but_not_transitive_and_equality_requires_precision() {
        let field = |number| Field(TerminalIdentityIndex(number));
        let projections = [
            vec![],
            vec![field(1)],
            vec![field(2)],
            vec![field(1), FixedIndex(0)],
            vec![field(1), AllElements],
            vec![field(1), FixedIndex(1)],
        ];
        let mut paths: Vec<_> = projections
            .iter()
            .map(|path| PlacePath {
                root: Some(0),
                path,
            })
            .collect();
        paths.extend([
            place(1),
            PlacePath {
                root: None,
                path: &[],
            },
            place(0),
        ]);
        for &left in &paths {
            assert!(left.may_overlap(left));
            for &right in &paths {
                assert_eq!(left.may_overlap(right), right.may_overlap(left));
                assert_eq!(left.must_equal(right), right.must_equal(left));
                if left.must_equal(right) {
                    assert!(left.may_overlap(right));
                    for &third in &paths {
                        assert!(!right.must_equal(third) || left.must_equal(third));
                    }
                }
            }
        }
        assert!(paths[0].must_equal(paths[8]));
        assert!(paths[0].may_overlap(paths[1]));
        assert!(!paths[0].must_equal(paths[1]));
        assert!(!paths[1].may_overlap(paths[2]));
        assert!(paths[3].may_overlap(paths[4]) && paths[4].may_overlap(paths[5]));
        assert!(!paths[3].may_overlap(paths[5]));
        assert!(!paths[4].must_equal(paths[4]));
        assert!(paths[7].may_overlap(paths[6]));
        assert!(!paths[7].must_equal(paths[7]));
        assert_eq!(
            verify(&[site(&[token(Guard, paths[1])], Wait(request(paths[2])))]),
            Ok(())
        );
    }

    #[test]
    fn local_rules_apply_to_each_live_kind_and_end_at_consumption() {
        for kind in [Guard, Obligation, ChannelSender, Permit, InterruptMaskGuard] {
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
        for kind in [Guard, Obligation, ChannelSender, Permit] {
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
        for kind in [Guard, Obligation, ChannelSender, Permit] {
            let held = [token(kind, place(1))];
            let forward = || site(&guard, Wait(request(place(1))));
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
        let check = |target| {
            verify(&[
                site(&held, Wait(request(place(1)))),
                site(&sender, Wait(request(place(2)))),
                site(&reply, Wait(request(place(target)))),
            ])
        };
        assert_eq!(check(4), Ok(()));
        assert!(matches!(check(0), Err((_, Failure::Cycle))));
        assert!(matches!(check(3), Err((_, Failure::Cycle))));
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
            index: semantic_vocabulary::ValueId::new(number).unwrap(),
            obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
        };
        let first = PlacePath {
            root: Some(0),
            path: &[index(1)],
        };
        let second = PlacePath {
            root: Some(0),
            path: &[index(2)],
        };
        assert!(first.may_overlap(second));
        assert!(!first.must_equal(first));
        let live = [token(Guard, first), token(Guard, first)];
        let ordered = super::Wait {
            target: second,
            smaller_slots: &[0],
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
        let high = PlacePath {
            root: Some(0),
            path: &[FixedIndex(8)],
        };
        let low = PlacePath {
            root: Some(0),
            path: &[FixedIndex(1)],
        };
        let high_guard = [token(Guard, high)];
        let descending = || site(&high_guard, Wait(request(low)));
        assert_eq!(verify(&[descending()]), Ok(()));
        assert_eq!(
            verify(&[forward(), descending()]),
            Err((1, Failure::UnprovedAlias))
        );
    }
}
