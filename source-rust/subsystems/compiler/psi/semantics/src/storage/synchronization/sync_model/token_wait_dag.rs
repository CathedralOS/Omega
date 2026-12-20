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
            (Some(left), Some(right)) => left == right && crate::structural_paths_may_overlap(self.path, other.path),
            (None, _) | (_, None) => true,
        }
    }

    pub fn must_equal(self, other: Self) -> bool {
        self.root.is_some() && self.root == other.root && self.path == other.path
            && self.path.iter().all(exact_segment)
    }

    // Only accept a rank on the same concrete array. Every increasing edge
    // in a cyclic component must compare the same dimension.
    fn increasing_to(self, other: Self, proved: bool) -> bool {
        let (Some((before, left)), Some((after, right))) =
            (self.path.split_last(), other.path.split_last()) else { return false };
        if self.root.is_none() || self.root != other.root || left != right || !left.iter().all(exact_segment) {
            return false;
        }
        match (before, after) {
            (Segment::FixedIndex(first), Segment::FixedIndex(second)) => first < second,
            (Segment::RuntimeIndex { .. }, Segment::RuntimeIndex { .. } | Segment::FixedIndex(_))
            | (Segment::FixedIndex(_), Segment::RuntimeIndex { .. }) => proved,
            _ => false,
        }
    }
}

fn exact_segment(segment: &Segment) -> bool {
    matches!(segment, Segment::Field(_) | Segment::FixedIndex(_) | Segment::Referent)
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
        let masked = live.iter().any(|token| token.kind == Kind::InterruptMaskGuard);
        let waits = match snapshot.effect {
            Effect::StoreTokenInShared | Effect::PassTokenToForeign => return Err((site, Failure::Escape)),
            Effect::RecoverableCrash if !live.is_empty() => return Err((site, Failure::Crash)),
            Effect::UnrankedBackEdge if !live.is_empty() => return Err((site, Failure::BackEdge)),
            Effect::ExternalBlock | Effect::ExternalSuspend if masked => return Err((site, Failure::MaskedWait)),
            Effect::UnknownCallback => return Err((site, Failure::UnknownCallback)),
            Effect::Wait(ref wait) => std::slice::from_ref(wait),
            Effect::Callback(waits) => waits,
            Effect::Local | Effect::DomainAbort | Effect::RankedRecursion
            | Effect::RecoverableCrash | Effect::UnrankedBackEdge
            | Effect::ExternalBlock | Effect::ExternalSuspend => &[],
        };
        if masked && !waits.is_empty() {
            return Err((site, Failure::MaskedWait));
        }
        for (slot, token) in live.iter().enumerate() {
            let held = token.resource;
            for wait in waits {
                edges.push(Edge {
                    site, held, target: wait.target,
                    increasing: held.increasing_to(wait.target, wait.smaller_slots.contains(&slot)),
                });
            }
            if token.kind == Kind::Guard {
                for handler in snapshot.handlers {
                    if !masked || !handler.covered_by_mask {
                        edges.push(Edge {site, held, target: handler.lock, increasing: false});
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
fn cycle<'a>(edges: &[Edge<'a>], adjacent: fn(PlacePath<'a>, PlacePath<'a>) -> bool) -> Option<usize> {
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
            if !edge.increasing {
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

