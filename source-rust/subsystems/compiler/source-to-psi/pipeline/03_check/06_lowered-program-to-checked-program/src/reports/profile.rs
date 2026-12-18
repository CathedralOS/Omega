// Developer-only Stage 06 work counters, RSS retention probes, and search-input overlap summaries under the `publication-profile` feature.
use std::io::Write;
use std::time::Instant;
use terminal_semantics::publication_profile::{Counter, Sample};

pub(crate) static SEARCH: Counter = Counter::new();
pub(crate) static VERIFY: Counter = Counter::new();
pub(crate) static KNOWLEDGE: Counter = Counter::new();
pub(crate) static BYTE_CHANGES: Counter = Counter::new();
pub(crate) static OPTIMIZE: Counter = Counter::new();
pub(crate) static QUALIFY: Counter = Counter::new();

static PREPARE_MACHINE: Counter = Counter::new();
static MEMBERSHIP_TESTS: Counter = Counter::new();
static CHECK_JOINS: Counter = Counter::new();
static LOANS: Counter = Counter::new();
static OBLIGATIONS: Counter = Counter::new();
static STORAGE_CHECKS: Counter = Counter::new();
static SEALS: Counter = Counter::new();

pub(super) fn subphase(name: &str, obligations: usize) -> Option<Sample> {
    match name {
        "prepare_machine" => PREPARE_MACHINE.start(obligations),
        "membership_tests" => MEMBERSHIP_TESTS.start(obligations),
        "check_joins" => CHECK_JOINS.start(obligations),
        "loans" => LOANS.start(obligations),
        "obligations" => OBLIGATIONS.start(obligations),
        "storage_checks" => STORAGE_CHECKS.start(obligations),
        "seals" => SEALS.start(obligations),
        _ => None,
    }
}

const COUNTERS: [(&str, &Counter); 13] = [
    ("prepare_machine", &PREPARE_MACHINE),
    ("membership_tests", &MEMBERSHIP_TESTS),
    ("check_joins", &CHECK_JOINS),
    ("loans", &LOANS),
    ("obligations", &OBLIGATIONS),
    ("storage_checks", &STORAGE_CHECKS),
    ("seals", &SEALS),
    ("search", &SEARCH),
    ("verify", &VERIFY),
    ("knowledge", &KNOWLEDGE),
    ("byte_changes", &BYTE_CHANGES),
    ("optimize", &OPTIMIZE),
    ("structural", &QUALIFY),
];

pub(crate) fn measure<T>(work: impl FnOnce() -> T) -> T {
    let window = Window::open();
    let before = COUNTERS.map(|(_, counter)| counter.read());
    let started = Instant::now();
    let result = terminal_semantics::publication_profile::measure(work);
    let elapsed = started.elapsed();
    if let Some(inputs) = window.finish() {
        summarize_inputs(inputs);
    } else {
        let _ = writeln!(
            std::io::stderr().lock(),
            "[psi-06 search inputs] skipped=overlap"
        );
    }
    let after = COUNTERS.map(|(_, counter)| counter.read());
    let mut log = std::io::stderr().lock();
    let _ = writeln!(log, "[psi-06 profile] wall_us={}", elapsed.as_micros());
    for (((name, _), start), end) in COUNTERS.iter().zip(before).zip(after) {
        let [calls, nanos, units] =
            std::array::from_fn(|index| end[index].wrapping_sub(start[index]));
        let _ = writeln!(
            log,
            "[psi-06 profile] {name} calls={calls} worker_ns={nanos} units={units}"
        );
    }
    result
}

// Diagnostics only. A hash of the explicit input sequence omits the
// surrounding value environment and cannot authorize evidence reuse.
#[derive(Default)]
struct Inputs {
    keys: Vec<u64>, // Diagnostic hashes of search inputs; capped at 1_048_576 entries.
    split: Option<usize>, // Index into `keys` separating Pass 1 from Pass 2 (`original_released` boundary).
    omitted: usize,       // Count of inputs dropped after hitting the `keys` cap.
}

#[derive(Default)]
struct Ledger {
    active: usize,          // Number of active overlapping `Window` scopes.
    inputs: Option<Inputs>, // `None` whenever overlapping scopes invalidate the single pass boundary.
}

impl Ledger {
    fn begin(&mut self) {
        // An overlapping publication has no unique pass boundary.
        self.inputs = (self.active == 0).then(Inputs::default);
        self.active += 1;
    }

    fn end(&mut self) -> Option<Inputs> {
        self.active -= 1;
        self.inputs.take()
    }
}

static INPUTS: std::sync::Mutex<Ledger> = std::sync::Mutex::new(Ledger {
    active: 0,
    inputs: None,
});

struct Window(bool);

impl Window {
    fn open() -> Self {
        INPUTS.lock().expect("diagnostic input ledger").begin();
        Self(true)
    }

    fn finish(mut self) -> Option<Inputs> {
        self.0 = false;
        INPUTS.lock().expect("diagnostic input ledger").end()
    }
}

impl Drop for Window {
    fn drop(&mut self) {
        if self.0 {
            INPUTS.lock().expect("diagnostic input ledger").end();
        }
    }
}

pub(crate) fn search_inputs(key: impl std::hash::Hash) {
    use std::hash::{DefaultHasher, Hasher};
    if !super::slow_check::timed() {
        return;
    }
    let mut hash = DefaultHasher::new();
    key.hash(&mut hash);
    let mut ledger = INPUTS.lock().expect("diagnostic input ledger");
    let Some(inputs) = &mut ledger.inputs else {
        return;
    };
    if inputs.keys.len() < 1_048_576 {
        inputs.keys.push(hash.finish());
    } else {
        inputs.omitted += 1;
    }
}

pub(crate) fn boundary(name: &str) {
    if !super::slow_check::timed() {
        return;
    }
    if name == "original_released" {
        let mut ledger = INPUTS.lock().expect("diagnostic input ledger");
        if let Some(inputs) = &mut ledger.inputs
            && inputs.split.replace(inputs.keys.len()).is_some()
        {
            ledger.inputs = None;
        }
    }
    // Best-effort Linux RSS/HWM probe; silently skipped on platforms without `/proc/self/status`.
    if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
        let field = |name: &str| {
            status
                .lines()
                .find_map(|line| line.strip_prefix(name))
                .and_then(|value| value.split_whitespace().next())
                .unwrap_or("unknown")
        };
        let _ = writeln!(
            std::io::stderr().lock(),
            "[psi-06 retention] {name} rss_kib={} peak_kib={}",
            field("VmRSS:"),
            field("VmHWM:")
        );
    }
}

fn summarize_inputs(mut inputs: Inputs) {
    let split = inputs.split.unwrap_or(inputs.keys.len());
    let (original, later) = inputs.keys.split_at_mut(split);
    original.sort_unstable();
    later.sort_unstable();
    let distinct = |keys: &[u64]| {
        usize::from(!keys.is_empty()) + keys.windows(2).filter(|pair| pair[0] != pair[1]).count()
    };
    let shared = later
        .iter()
        .filter(|key| original.binary_search(key).is_ok())
        .count();
    let _ = writeln!(
        std::io::stderr().lock(),
        "[psi-06 search inputs] first={} distinct={} later={} distinct_later={} later_seen_before={shared} omitted={}",
        original.len(),
        distinct(original),
        later.len(),
        distinct(later),
        inputs.omitted
    );
}

#[test]
fn nested_judgments_discard_both_input_sets_and_recover() {
    let mut ledger = Ledger::default();
    ledger.begin();
    ledger.inputs.as_mut().unwrap().keys.push(1);
    ledger.begin();
    assert!(ledger.end().is_none());
    assert!(ledger.end().is_none());
    ledger.begin();
    assert!(ledger.end().unwrap().keys.is_empty());
}
