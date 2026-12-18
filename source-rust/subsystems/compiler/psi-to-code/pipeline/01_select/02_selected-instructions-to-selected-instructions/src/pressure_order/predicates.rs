// Test-only support module for `pressure_order`: models detached straight-line
// predicate traces to measure call-crossing exposure under eager prefix
// reduction without altering source effects or lazy suffix guards.

const MAX_EVENTS: usize = 256;
const MAX_TERMS: usize = 32;
const MAX_ROWS: usize = MAX_EVENTS + 2 * MAX_TERMS;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Event {
    Call,
    Barrier,
    Boolean,
    Word,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Operator {
    And,
    Or,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Test {
    event: usize, // Zero-based index into `Trace::events` where this snapshot completes.
    equals: Option<u64>, // `None` for `Event::Boolean`, `Some(literal)` for `Event::Word`.
}

struct Trace {
    events: Vec<Event>, // Ordered sequence of calls, barriers, and snapshot completions.
    operator: Operator, // Short-circuiting connective combining `tests` and `lazy`.
    tests: Vec<Test>,   // Eagerly materialized prefix terms in semantic evaluation order.
    lazy: Vec<u32>, // Identities of opaque, conditionally executed suffix terms in a separate namespace.
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step {
    Original(usize), // Emit `Trace::events[index]` in its original position.
    Consume(Test),   // Fold the next ready prefix term into the running boolean accumulator.
}

#[derive(Clone)]
struct Plan {
    steps: Vec<Step>,   // Interleaved original events and prefix-term consumptions.
    operator: Operator, // Must match `Trace::operator`.
    lazy: Vec<u32>,     // Unchanged opaque lazy suffix; must match `Trace::lazy`.
}

impl Trace {
    // Budget in trace rows. One construction and one independent check.
    fn fits(&self, budget: usize) -> bool {
        self.events.len() <= MAX_EVENTS
            && (2..=MAX_TERMS).contains(&self.tests.len())
            && self.lazy.len() <= MAX_TERMS
            && self.events.len() + self.tests.len() + self.lazy.len() <= budget
    }
}

// A partial result replaces the longest available *ordered* prefix. An early
// false (true for OR) never suppresses subsequent original events.
fn schedule(trace: &Trace, budget: usize) -> Option<Plan> {
    if !trace.fits(budget) {
        return None;
    }
    let mut steps = Vec::with_capacity(trace.events.len() + trace.tests.len());
    let mut pending = trace.tests.iter().peekable();
    for position in 0..trace.events.len() {
        steps.push(Step::Original(position));
        while pending.peek().is_some_and(|test| test.event <= position) {
            let test = *pending.next()?;
            steps.push(Step::Consume(test));
        }
    }
    if pending.next().is_some() {
        return None;
    }
    let plan = Plan {
        steps,
        operator: trace.operator,
        lazy: trace.lazy.clone(),
    };
    let (before, after) = verify(trace, &plan, budget)?;
    (after < before).then_some(plan)
}

fn verify(trace: &Trace, plan: &Plan, budget: usize) -> Option<(usize, usize)> {
    let (before, after, minimum) = check(trace, plan, budget)?;
    (after == minimum).then_some((before, after))
}

// Check legality independently of the cost target. With k ready leading
// tests, at most k - 1 words can be retired by any left prefix. A hole is a
// barrier even if later tests have already completed.
fn check(trace: &Trace, plan: &Plan, budget: usize) -> Option<(usize, usize, usize)> {
    if !trace.fits(budget)
        || plan.steps.len() != trace.events.len() + trace.tests.len()
        || trace.operator != plan.operator
        || trace.lazy != plan.lazy
        || trace
            .lazy
            .iter()
            .enumerate()
            .any(|(index, id)| trace.lazy[..index].contains(id))
    {
        return None;
    }
    let mut identities = [0_u64; MAX_EVENTS];
    for (index, test) in trace.tests.iter().enumerate() {
        let kind = trace.events.get(test.event)?;
        if identities[test.event] != 0
            || !matches!(
                (kind, test.equals),
                (Event::Boolean, None) | (Event::Word, Some(_))
            )
        {
            return None;
        }
        identities[test.event] = 1 << index;
    }
    let (mut next, mut consumed, mut ready) = (0, 0_usize, 0_u64);
    let (mut before, mut after, mut minimum) = (0, 0, 0);
    for &step in &plan.steps {
        match step {
            Step::Original(position) => {
                if position != next {
                    return None;
                }
                match trace.events.get(position)? {
                    Event::Call => {
                        let available = ready.count_ones() as usize;
                        let live = available - consumed.saturating_sub(1);
                        minimum += available - (ready.trailing_ones() as usize).saturating_sub(1);
                        before += available;
                        after += live;
                    }
                    Event::Boolean | Event::Word => {
                        if identities[position] == 0 {
                            return None;
                        }
                        ready |= identities[position];
                    }
                    Event::Barrier => {}
                }
                next += 1;
            }
            Step::Consume(test) => {
                if *trace.tests.get(consumed)? != test || test.event >= next {
                    return None;
                }
                consumed += 1;
            }
        }
    }
    (next == trace.events.len() && consumed == trace.tests.len())
        .then_some((before, after, minimum))
}

// Test input uses zero-based event positions. 'b' and 'w' seal an immutable
// snapshot after all of its effects. A bare 'c' or 'm' is never a snapshot.
fn parse(line: &str) -> Option<Trace> {
    let mut fields = line.split_ascii_whitespace();
    let operator = match fields.next()? {
        "&&" => Operator::And,
        "||" => Operator::Or,
        _ => return None,
    };
    let events = fields
        .next()?
        .chars()
        .take(MAX_EVENTS + 1)
        .map(|token| {
            Some(match token {
                'b' => Event::Boolean,
                'w' => Event::Word,
                'c' => Event::Call,
                'm' => Event::Barrier,
                _ => return None,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    let mut tests = Vec::new();
    loop {
        let token = fields.next()?;
        if token == "|" {
            break;
        }
        if tests.len() == MAX_TERMS {
            return None;
        }
        let (event, equals) = match token.split_once('=') {
            Some((position, literal)) => (position, Some(literal.parse().ok()?)),
            None => (token, None),
        };
        tests.push(Test {
            event: event.parse().ok()?,
            equals,
        });
    }
    let lazy = fields
        .take(MAX_TERMS + 1)
        .map(str::parse)
        .collect::<Result<Vec<_>, _>>()
        .ok()?;
    let trace = Trace {
        events,
        operator,
        tests,
        lazy,
    };
    trace.fits(MAX_ROWS).then_some(trace)
}

const SCANNER: &str =
    "&& ccbbcbccbcbccbcwcwccbccbccbccbccb 2 3 5 8 10 13 15=2 17=0 20 23 26 29 32 |";
const SEARCH: &str = "&& ccbccbccbccbccbccbccbccbccbccb 2 5 8 11 14 17 20 23 26 29 | 100 101";

#[test]
fn completed_checks_keep_all_calls_and_lazy_edges() {
    // masked_byte_scan includes two comparisons of saved scan counts.
    // masked_pattern_search ends with two conditional array reads.
    for (source, costs) in [(SCANNER, (135, 18)), (SEARCH, (90, 18))] {
        let mut trace = parse(source).unwrap();
        for operator in [Operator::And, Operator::Or] {
            trace.operator = operator;
            let plan = schedule(&trace, MAX_ROWS).unwrap();
            assert_eq!(verify(&trace, &plan, MAX_ROWS), Some(costs));
            let identity = operator == Operator::And;
            let count = trace.tests.len() + trace.lazy.len();
            for values in 0..1_usize << count {
                let outcome = |index: usize| values & (1_usize << index) != 0;
                let stop = (0..count).find(|&index| outcome(index) != identity);
                let mut result = identity;
                let mut seen = Vec::new();
                let mut reads = Vec::new();
                for step in &plan.steps {
                    match *step {
                        Step::Original(position) => seen.push(position),
                        Step::Consume(test) => {
                            let index = trace.tests.iter().position(|&term| term == test).unwrap();
                            result = match plan.operator {
                                Operator::And => result && outcome(index),
                                Operator::Or => result || outcome(index),
                            };
                        }
                    }
                }
                for (index, id) in plan.lazy.iter().enumerate() {
                    if result != identity {
                        break;
                    }
                    reads.push(*id);
                    result = outcome(trace.tests.len() + index);
                }
                assert!(seen.into_iter().eq(0..trace.events.len()));
                let tested = stop.map_or(count, |index| index + 1);
                assert_eq!(
                    reads,
                    trace.lazy[..tested.saturating_sub(trace.tests.len())]
                );
                assert_eq!(result, stop.is_none() == identity);
            }
        }
    }
}

#[test]
fn reject_missing_proofs_changed_effects_and_over_budget() {
    for input in [
        "&& bcbb 0 1 3 |",
        "&& bmb 0 1 |",
        "&& bbc 0 0 |",
        "&& bwc 0 1 |",
        "&& bbc 0 2 |",
        "&& bbc 0 1 | 5 5",
        "&& bbc 0 1=0 |",
        "&& bbbc 0 1 |",
        "&& bbc 0 || 1 |",
        "&& b?bc 0 2 |",
    ] {
        assert!(
            parse(input)
                .and_then(|trace| schedule(&trace, MAX_ROWS))
                .is_none()
        );
    }
    let trace = parse(SCANNER).unwrap();
    let budget = trace.events.len() + trace.tests.len();
    assert!(schedule(&trace, budget - 1).is_none());
    let plan = schedule(&trace, budget).unwrap();
    assert!(verify(&trace, &plan, budget - 1).is_none());
    for change in 0..6 {
        let mut edited = plan.clone();
        match change {
            0 => edited.steps.swap(0, 1),
            1 => edited.steps.swap(2, 3),
            2 => edited.steps.swap(3, 5),
            3 => edited.operator = Operator::Or,
            4 => edited.lazy.push(7),
            _ => {
                edited.steps[3] = Step::Consume(Test {
                    event: 2,
                    equals: Some(0),
                })
            }
        }
        assert_eq!(verify(&trace, &edited, budget), None);
    }
}

#[test]
fn test_order_is_independent_of_completion_order() {
    let trace = parse("&& bcbcbcb 0 4 2 6 |").unwrap();
    let plan = schedule(&trace, MAX_ROWS).unwrap();
    assert_eq!(verify(&trace, &plan, MAX_ROWS), Some((6, 4)));
    // A late first term prevents any reduction before the final call.
    let blocked = parse("&& bcbcbcb 6 0 2 4 |").unwrap();
    assert!(schedule(&blocked, MAX_ROWS).is_none());
}

// One early reduction, followed by the remaining terms at their original
// guard. Keep the suffix opaque. An unavailable leading value blocks the cut.
fn single_cut(trace: &Trace, count: usize) -> Option<Plan> {
    if !trace.fits(MAX_ROWS) || !(2..trace.tests.len()).contains(&count) {
        return None;
    }
    let (prefix, rest) = trace.tests.split_at(count);
    let position = prefix.iter().map(|term| term.event).max()?;
    let mut steps = Vec::new();
    for index in 0..trace.events.len() {
        steps.push(Step::Original(index));
        if index == position {
            steps.extend(prefix.iter().copied().map(Step::Consume));
        }
    }
    steps.extend(rest.iter().copied().map(Step::Consume));
    Some(Plan {
        steps,
        operator: trace.operator,
        lazy: trace.lazy.clone(),
    })
}

#[test]
fn equal_exposure_can_hide_a_spill_regression() {
    let trace = parse(SEARCH).unwrap();
    // masked_pattern_search, before the two lazy reads. Each target pair
    // records (static spill bytes, encoded text) from the measurement compiler.
    let original = [(48, 2817), (16, 2136)];
    let cuts = [
        (2, 74, [(32, 2817), (0, 2120)]),
        (3, 62, [(0, 2833), (0, 2120)]),
        (4, 54, [(0, 2817), (0, 2136)]),
        (5, 50, [(0, 2833), (0, 2136)]),
        (6, 50, [(0, 2849), (0, 2152)]),
        (7, 54, [(0, 2849), (0, 2152)]),
        (8, 62, [(0, 2881), (0, 2168)]),
        (9, 74, [(352, 3121), (0, 2184)]),
    ];
    let mut admissible = Vec::new();
    for (count, expected, costs) in cuts {
        let plan = single_cut(&trace, count).unwrap();
        // A delayed prefix is legal here but cannot certify minimum exposure.
        assert_eq!(check(&trace, &plan, MAX_ROWS), Some((90, expected, 18)));
        assert_eq!(verify(&trace, &plan, MAX_ROWS), None);
        if costs
            .iter()
            .zip(original)
            .all(|(&(spill, text), (old_spill, old_text))| spill < old_spill && text <= old_text)
        {
            admissible.push((costs[0].0 + costs[1].0, count));
        }
    }
    // Compare complete measurements before selecting a common source cut.
    assert_eq!(admissible, [(32, 2), (0, 4)]);
    assert_eq!(admissible.into_iter().min(), Some((0, 4)));
}

#[test]
fn replay_predicate_traces() {
    let Some(path) = std::env::var_os("OMEGA_PREDICATE_REPLAY") else {
        return;
    };
    let input = std::fs::read_to_string(path).unwrap();
    assert!(!input.trim().is_empty());
    for line in input.lines() {
        let (label, body) = line.split_once(' ').unwrap();
        let trace = parse(body).unwrap();
        let plan = schedule(&trace, MAX_ROWS).unwrap_or_else(|| panic!("declined {label}"));
        let (before, after) = verify(&trace, &plan, MAX_ROWS).unwrap();
        let mut position = 0;
        let mut cuts = Vec::new();
        for step in plan.steps {
            match step {
                Step::Original(index) => position = index,
                Step::Consume(_) => cuts.push(position),
            }
        }
        eprintln!("{label} {before} {after} {cuts:?}");
    }
}
