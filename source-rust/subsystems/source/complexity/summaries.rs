// Bounded, direct-mapped intra-report memoization cache for successful,
// attribution-free callee analyses (module, contracts, and schedule stay fixed).

use super::{MachineId, Number, Paths, views::Length};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Context {
    pub id: MachineId, // Hashed modulo 1024 for the direct-mapped slot; never indexes raw IDs.
    pub depth: usize, // Included so a shallow cache hit cannot mask a `Failure::Depth` hit deeper down.
    pub enclosing: Option<usize>, // Innermost enclosing loop serial; isolates loop-scoped results.
}

struct Summary {
    context: Context,
    arguments: Vec<Option<Number>>,
    lengths: Vec<Option<Length>>,
    paths: Paths,
    traversed: bool, // :TraversalSerial — true if the callee walked or hit a traversal.
}

// Direct-mapped table capped at 1024 slots; collisions simply evict an
// optimization, and modulo indexing avoids unbounded allocation from sparse IDs.
#[derive(Default)]
pub(super) struct Summaries(Vec<Option<Box<Summary>>>);

impl Context {
    fn slot(self) -> usize {
        self.id.get() as usize % 1024
    }
}

impl Summaries {
    pub fn get(
        &self,
        context: Context,
        arguments: &[Option<Number>],
        lengths: &[Option<Length>],
    ) -> Option<(Paths, bool)> {
        let hit = self.0.get(context.slot())?.as_ref()?;
        (hit.context == context && hit.arguments == arguments && hit.lengths == lengths)
            .then(|| (hit.paths.clone(), hit.traversed))
    }

    pub fn remember(
        &mut self,
        context: Context,
        arguments: &[Option<Number>],
        lengths: &[Option<Length>],
        paths: &Paths,
        traversed: bool,
    ) {
        // Bound retained keys and comparison cost independently of input size.
        // Skip wide signatures or long symbolic inputs without losing a result.
        if lengths.len() > 8
            || arguments.len() > 8
            || arguments
                .iter()
                .flatten()
                .any(|number| !matches!(number.bound.storage_steps(), Ok(0..=8)))
        {
            return;
        }
        let slot = context.slot();
        if slot >= self.0.len() {
            self.0.resize_with(slot + 1, || None);
        }
        self.0[slot] = Some(Box::new(Summary {
            context,
            arguments: arguments.to_vec(),
            lengths: lengths.to_vec(),
            paths: paths.clone(),
            traversed,
        }));
    }
}
