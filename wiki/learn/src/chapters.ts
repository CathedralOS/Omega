// Learn Omega. Keep the complete application and its Build together so the
// verifier checks exactly the files readers see in chapters I and XVII.
export interface Note {
  for?: number;        // 1-based code line the marginalia key ties to
  text: string;
}

export interface Staff {
  title?: string;
  figure:
    | { kind: "code"; code: string; highlight?: number[]; reject?: string; filename?: string; companion?: string }
    | { kind: "table"; head: string[]; rows: string[][] }
    | { kind: "withdrawal" }
    | { kind: "vector"; steps: VectorStep[] }
    | { kind: "prose"; text: string };
  notes: Note[];
}

export interface VectorStep {
  action: string;
  block: string;
  values: number[];
  capacity: number;
}

export interface Chapter {
  vignette?: string;
  id: string;
  num: string;
  part?: string;
  question: string;
  title: string;
  standfirst: string;
  staves: Staff[];
}

export const hello = `use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use {system}/console/console.omg;

machine start()
    reaches |process_authority|::StandardOutput + |process_exit|::ProcessExit
{
    |console|::Console::write_line("Hello, Omega.");
    |process_exit|::ProcessExit::exit_process(0);
}`;

function buildFor(readsInput: boolean) {
  const input = readsInput ? "        Build::service::<|process_authority|::StandardInput>(builder),\n" : "";
  return `use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "learn_omega" };
    let system: DependencyDescription = |dependency|::from_source(
        Source::Bundled { name: "system" }
    );
    let services: [BoundaryServiceReference; ${readsInput ? 3 : 2}] = [
${input}        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, system, @services[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::start);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::start);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::start);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::start);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::start);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::start);
}`;
}

export const applicationBuild = buildFor(false);
const inputBuild = buildFor(true);

const reader = `use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use {system}/console/console.omg;

data Result {
    case Valid;
    case Empty;
    case BadDigit;
    case ReadError;
}

machine start() terminates? blocks?
    reaches |process_authority|::StandardInput
          + |process_authority|::StandardOutput
          + |process_exit|::ProcessExit
{
    let result: Result = blocks? read(false);
    let status: i32 = match result {
        Result::Valid -> { |console|::Console::write_line("digits"); 0 },
        Result::Empty -> { |console|::Console::write_line("empty"); 1 },
        Result::BadDigit -> { |console|::Console::write_line("invalid"); 2 },
        Result::ReadError -> { |console|::Console::write_line("read error"); 3 },
    };
    |process_exit|::ProcessExit::exit_process(status);
}

machine read(seen: bool) -> Result terminates? blocks? {
    mutable buf: [u8; 4];
    let line: |console|::LineReadResult =
        blocks? |console|::Console::read_line(@mutable buf[..]);
    transition line {
        |console|::LineReadResult::Full { count } ->
            blocks? check_chunk(buf, count),
        |console|::LineReadResult::LineComplete { count } ->
            complete(@buf, count, seen),
        |console|::LineReadResult::EndOfInput { count } ->
            finish(@buf, count, seen),
        _ -> Result::ReadError
    }
}

machine check_chunk(buf: [u8; 4], count: u64) -> Result terminates? blocks? {
    let valid: bool = digits(@buf, count);
    transition valid {
        true -> blocks? read(true),
        false -> Result::BadDigit
    }
}

machine complete(buf: @[u8; 4], count: u64, seen: bool) -> Result {
    transition count > 0u64 {
        true -> finish(buf, count - 1u64, seen),
        false -> Result::ReadError
    }
}

machine finish(buf: @[u8; 4], n: u64, seen: bool) -> Result {
    let result: Result = match n == 0u64 && !seen {
        true -> Result::Empty,
        false -> match digits(buf, n) {
            true -> Result::Valid,
            false -> Result::BadDigit
        }
    };
    result
}

machine digits(buf: @[u8; 4], n: u64) -> bool
terminates by n
{
    transition {
        n == 0u64 -> true,
        n > 4u64 -> false,
        buf[n - 1u64] < 48u8 || buf[n - 1u64] > 57u8 -> false,
        _ -> digits(buf, n - 1u64)
    }
}`;

export const chapters: Chapter[] = [
  {
    id: "ch-1",
    num: "I",
    part: "Running a program",
    question: "How does a program print a message and exit?",
    title: "Machines and imports",
    standfirst: "A machine is a named operation. Its signature lists the inputs it takes and the result it returns, if any. Here the job is to print a greeting and end the process.",
    staves: [
      {
        title: "The entry machine",
        figure: { kind: "code", filename: "main.omg", code: hello, highlight: [8, 9] },
        notes: [
          { for: 1, text: "Each `use` names a file. `{omega}` selects the toolchain’s files. `{system}` selects a dependency that the build adds in Chapter XVII." },
          { for: 5, text: "The build chooses `start` as the entry machine. Empty parentheses mean it takes no arguments. This machine returns no value." },
          { for: 6, text: "The bars enclose a file alias. By default it’s the filename without `.omg`. So `|process_authority|::StandardOutput` names `StandardOutput` in `process_authority.omg`." },
          { for: 8, text: "Read from left to right. In `console.omg`, find `Console` and call its `write_line` operation with the greeting." },
          { for: 9, text: "`|process_exit|::ProcessExit::exit_process` selects the exit operation in `process_exit.omg`. Status `0` usually means success." },
        ],
      },
      {
        title: "Service limits",
        figure: {
          kind: "prose",
          text: "Suppose someone changes the greeting to ask for your name. Reading an answer needs standard input. The current `reaches` clause lists only standard output and process exit, so the compiler flags the new call.",
        },
        notes: [
          { text: "The `+` joins two services. The limit applies even if another machine does the reading on behalf of `start`." },
        ],
      },
    ],
  },
  {
    id: "ch-2",
    num: "II",
    question: "Which branch runs when a counter reaches its limit?",
    title: "Machines and transitions",
    standfirst: "A counter holds two values, a count and a limit. The machine `bump` tries to increase the count by one. Watch two separate calls, first with room left and then with a full counter.",
    staves: [
      {
        title: "Runtime decisions and compile-time proofs",
        figure: {
          kind: "prose",
          text: "When the program runs, `bump` compares the count with the limit. At 2 of 3, it calls `advance`, which updates the caller’s counter and returns `true`. At 3 of 3, `bump` returns `false` immediately. Nothing writes to the counter.",
        },
        notes: [
          { text: "The `requires` clause states what must hold when `advance` starts. The compiler checks that condition at each call. On the true branch, `count < limit` proves there’s room to add one." },
          { text: "The fields hold the state. A `transition` evaluates its condition once and follows the matching branch, called an arm. Here one arm calls `advance` and the other returns a value directly." },
        ],
      },
    ],
  },
  {
    id: "ch-execution",
    vignette: "ch-1",
    num: "III",
    question: "What does a caller keep while another machine runs?",
    title: "Calls and return values",
    standfirst: "When one machine calls another, it can use the answer in its next calculation. Follow a purchase of two tickets at 12 each, with one extra unit for the booking fee.",
    staves: [
      {
        title: "Computing a price",
        figure: {
          kind: "code",
          code: `machine twice(n: u8) -> u8
requires n <= 127u8
ensures result == n + n
{
    n + n
}

machine cost() -> u8 {
    let pair: u8 = twice(12u8);
    pair + 1u8
}`,
          highlight: [5, 9, 10],
        },
        notes: [
          { for: 1, text: "In `n: u8`, `n` names the input and `u8` gives its type, an unsigned byte. The arrow points to the return type." },
          { for: 2, text: "Doubling 127 gives 254. Doubling 128 would exceed the largest byte, 255. The caller has to establish the limit." },
          { for: 3, text: "`ensures` tells callers exactly what comes back. At the call below, that makes `pair` equal to 24, so adding the fee is safe." },
          { for: 8, text: "Read this example starting at `cost`. Declaring `twice` first in the file doesn’t make it run first." },
          { for: 9, text: "`cost` calls `twice` with 12. The suffix in `12u8` says the number is a byte. `let` gives the answer a local name, `pair`." },
          { for: 10, text: "The final expression returns 25. The caller gets the answer even after the locals of `cost` are gone." },
        ],
      },
      {
        title: "What each call needs",
        figure: {
          kind: "table",
          head: ["Active call", "Work left to do"],
          rows: [
            ["`cost()`", "Wait for the price of the pair, then add the fee."],
            ["`twice(12)`", "Return 24 to the waiting call."],
            ["`cost()`", "Use 24, add 1 and return 25."],
          ],
        },
        notes: [
          { text: "The stack holds work that active calls need to resume. Once a call returns, its space can be reused. The compiler can also keep values in registers or combine calls." },
          { text: "In a tail call the caller has no calculation left. The countdown in Chapter IX uses that property to repeat a step without accumulating waiting calls." },
        ],
      },
    ],
  },
  {
    id: "ch-numbers",
    vignette: "ch-6",
    num: "IV",
    part: "Working with values",
    question: "How does a computer turn the character “7” into the number 7?",
    title: "Integer types and arithmetic",
    standfirst: "The digit 7 and the byte that spells “7” are different numbers. Reading a digit from a file means converting between them. The valid range tells us when the subtraction is safe.",
    staves: [
      {
        title: "Converting an ASCII digit",
        figure: {
          kind: "code",
          code: `machine digit_value(byte: u8) -> u8
requires byte >= 48u8, byte <= 57u8
ensures result <= 9u8
{
    byte - 48u8
}`,
          highlight: [2, 5],
        },
        notes: [
          { for: 1, text: "A `u8` is an unsigned 8-bit integer from 0 to 255. An `i32` is signed, so it can represent negative numbers too. The type gives the range. You decide what the number means." },
          { for: 2, text: "ASCII assigns consecutive codes 48 through 57 to the digits 0 through 9. Both conditions must hold before a call." },
          { for: 3, text: "A caller can rely on a result from 0 to 9. The type supplies the lower bound and this clause supplies the upper bound." },
          { for: 5, text: "The suffix in `48u8` gives the literal its type. For “7” the calculation is 55 − 48 = 7. The lower bound rules out a negative answer." },
          { text: "A file can contain any byte. Check it before calling this machine. Chapter X keeps the offending byte so the caller can report bad input." },
        ],
      },
      {
        title: "Overflow policies",
        figure: {
          kind: "table",
          head: ["Adding one to a byte", "What happens at 255"],
          rows: [
            ["Exact", "The compiler rejects the addition if 255 is possible."],
            ["Wrapping", "The count starts again at zero."],
            ["Saturating", "The result stays at 255."],
            ["Trapping", "The operation triggers a trap, which the crash contract must cover."],
          ],
        },
        notes: [
          { text: "Choose the rule the value needs. A wrapping sequence number can start again at zero. A count of occupied seats should stay within the room’s capacity." },
        ],
      },
    ],
  },
  {
    id: "ch-3",
    num: "V",
    question: "When can a machine change the caller’s data?",
    title: "Data and mutation",
    standfirst: "A `data` declaration describes the values a program stores. A binding gives one of those values a name. When a machine needs to change the caller’s data, the caller can lend it access.",
    staves: [
      {
        title: "A writable record and a mutable borrow",
        figure: {
          kind: "code",
          code: `data Room {
    label: [u8; 4];
}

machine rename(room: @mutable Room) {
    room.label[0] = 72;
}

machine main() {
    mutable room: Room = Room { label: "hall" };
    rename(@mutable room);
    let first: u8 = room.label[0];
}`,
          highlight: [5, 10, 11],
        },
        notes: [
          { for: 2, text: "`Room` is a record with one field. Its label stores four bytes. The length is part of the field’s type." },
          { for: 5, text: "`@mutable Room` gives `rename` exclusive access to read and write the original room. The caller keeps ownership." },
          { for: 6, text: "Indexing starts at zero. Replacing the first byte with 72, the ASCII code for H, changes the label from “hall” to “Hall”." },
          { for: 10, text: "`mutable` makes this local writable. The caller can now edit its fields or lend them for writing." },
          { for: 12, text: "After the call, the owner reads the changed byte. `let` binds it to the name `first` without allowing reassignment." },
        ],
      },
      {
        title: "Borrow modes",
        figure: {
          kind: "table",
          head: ["Parameter type", "What the machine can do"],
          rows: [
            ["`@Room`", "Read the room. Other readers can share access."],
            ["`@mutable Room`", "Read and change the room with exclusive access."],
            ["`@write Room`", "Overwrite the room with exclusive access, without reading its existing contents."],
          ],
        },
        notes: [
          { text: "A machine that displays a label only needs shared access to that label. Giving it a shared borrow lets the compiler catch an accidental edit." },
          { text: "A borrow lasts through its last use and the uses of any borrows derived from it. During that time the compiler rules out conflicting access." },
        ],
      },
    ],
  },
  {
    id: "ch-cases",
    num: "VI",
    question: "Who can still use a value after a call?",
    title: "Cases and ownership",
    standfirst: "A record groups fields that belong together. A type with cases describes a value that can be in one of several possible states. A traffic light has exactly one active phase at a time, so a single value can represent every valid choice.",
    staves: [
      {
        title: "Matching a traffic light phase",
        figure: {
          kind: "code",
          code: `data Phase [copy] {
    case Red;
    case Green;
    case Yellow;
}

machine next(phase: Phase) -> Phase {
    let following: Phase = match phase {
        Phase::Red    -> Phase::Green,
        Phase::Green  -> Phase::Yellow,
        Phase::Yellow -> Phase::Red
    };
    following
}

machine main() {
    let initial: Phase = Phase::Red;
    let once: Phase = next(initial);
    let twice: Phase = next(once);
    let again: Phase = next(initial);
}`,
          highlight: [1, 8, 18, 20],
        },
        notes: [
          { for: 1, text: "Each `case` names one possible state the value can be in (sometimes called a sum type). `[copy]` lets us reuse a phase after passing it by value." },
          { for: 8, text: "`match` produces a value that the machine can keep using. Here it initializes `following`. A `transition` would finish the machine’s work on the chosen arm." },
          { for: 11, text: "Each phase gets its own arm. Adding a fourth case would leave this match incomplete, so the compiler would show us where to decide its next phase." },
          { for: 18, text: "Starting from red, one call gives green and a second gives yellow." },
          { for: 20, text: "`initial` is still red. Passing it again gives green again." },
        ],
      },
      {
        title: "Passing an owned value",
        figure: {
          kind: "table",
          head: ["Ownership rule", "What happens to the value"],
          rows: [
            ["Affine (ordinary owned data)", "You can move it at most once from a binding. If you leave it unused, its cleanup rules must allow that."],
            ["`[copy]`", "You can copy or discard it. Passing it by value leaves the original available."],
            ["`[linear]`", "On every normal path you must transfer it or consume it exactly once."],
          ],
        },
        notes: [
          { text: "A traffic light phase is safe to copy. A handle for unfinished work might need a stronger rule. Making it linear forces each path to finish the work or pass responsibility on." },
          { text: "Borrowing lets another machine use a value while its owner keeps it. Moving hands ownership on." },
        ],
      },
      {
        title: "What the caller can still use",
        figure: {
          kind: "table",
          head: ["Operation", "Caller", "Recipient"],
          rows: [
            ["Copy a phase", "Keeps its phase.", "Gets a copy."],
            ["Move a ticket", "Gives up the ticket.", "Owns the ticket."],
            ["Lend a room", "Keeps ownership.", "Gets temporary access."],
          ],
        },
        notes: [
          { text: "Choose the permission the operation needs. Displaying a ticket can borrow it. Cancelling it should consume it so a second cancellation cannot reuse it." },
        ],
      },
      {
        title: "A case with a payload",
        figure: {
          kind: "code",
          code: `data Reply {
    case Hit(value: u8);
    case Miss;
}

machine read(reply: Reply) -> u8 {
    transition reply {
        Reply::Hit { value } -> value,
        Reply::Miss          -> 0u8
    }
}

machine main() {
    let byte: u8 = read(Reply::Hit { value: 66u8 });
}`,
          highlight: [2, 8],
        },
        notes: [
          { for: 2, text: "Only a hit carries a byte. That extra data is the case’s payload. A miss has no value field to read." },
          { for: 8, text: "Matching `Hit` gives the byte a local name, `value`. This call returns 66." },
          { for: 9, text: "This reader chooses zero for a miss. A caller that needs to distinguish a miss from a hit containing zero can keep the original `Reply` and match on its case." },
        ],
      },
    ],
  },
  {
    id: "ch-4",
    num: "VII",
    part: "Contracts and control flow",
    question: "How can a decision at run time make arithmetic safe?",
    title: "Machine contracts",
    standfirst: "A contract states what a machine needs and what it guarantees. That lets you use the machine without reading its implementation. The compiler checks both sides of the agreement.",
    staves: [
      {
        title: "Preconditions and postconditions",
        figure: {
          kind: "code",
          code: `machine previous(n: u8) -> u8
requires n > 0u8
ensures result < n
{
    n - 1u8
}

machine reduce(n: u8) -> u8 {
    transition n > 0u8 {
        true  -> previous(n),
        false -> 0u8
    }
}`,
          highlight: [2, 3, 10],
        },
        notes: [
          { for: 2, text: "A `u8` holds 0 through 255. The precondition `requires n > 0u8` rules out the one input for which subtracting one would go below zero." },
          { for: 3, text: "The postcondition `ensures result < n` promises a smaller answer on every normal return. The body must establish that promise." },
          { for: 5, text: "Plain integer subtraction uses exact arithmetic. The compiler needs proof that the result fits. Here it can use the precondition." },
          { for: 10, text: "The caller must prove the precondition here. The true arm supplies the evidence. At zero the other arm returns zero without calling `previous`." },
          { text: "The written promise is deliberately small. If a caller needs the exact difference, write `ensures result == n - 1u8`. A caller can only use the guarantees the contract provides." },
        ],
      },
      {
        title: "A rejected call",
        figure: {
          kind: "code",
          code: `machine previous(n: u8) -> u8
requires n > 0u8
ensures result < n
{
    n - 1u8
}

machine reduce(n: u8) -> u8 {
    previous(n)
}`,
          reject: "cannot prove requires contract for call previous from reduce",
          highlight: [9],
        },
        notes: [
          { for: 9, text: "This example should fail. `reduce` accepts zero, so the checker cannot prove that this call meets the requirement. No run-time test is added for you." },
          { text: "The fix depends on the intended behavior. Handle zero as above, or require a positive input to `reduce` if zero is invalid for its callers too." },
        ],
      },
      {
        title: "Withdrawing from a balance",
        figure: {
          kind: "code",
          code: `machine withdraw(balance: u8, amount: u8) -> u8
ensures result <= balance
{
    transition amount <= balance {
        true -> balance - amount,
        false -> balance
    }
}`,
          highlight: [2, 4, 5],
        },
        notes: [
          { for: 1, text: "For this example the balance and amount are whole units from 0 to 255. Both can be unknown until the call." },
          { for: 2, text: "This promise rules out an increase. A machine that always returned the original balance would also satisfy it. Test the actual debit or write a stronger promise." },
          { for: 4, text: "At run time the comparison selects a branch. At compile time the checker can use the comparison on the true branch for every pair of inputs." },
          { for: 6, text: "Here the programmer chose to leave the balance alone. An application that needs to explain a refusal could return a separate case." },
        ],
      },
      {
        title: "Trying different amounts",
        figure: {
          kind: "withdrawal",
        },
        notes: [
          { text: "With 30 available, try withdrawing 29, 30 and 31. At equality the subtraction is still safe. Above 30 this program keeps the balance unchanged." },
          { text: "This illustration follows the two branches of `withdraw`. The compiler proves the subtraction fits before anyone moves a slider." },
        ],
      },
    ],
  },
  {
    id: "ch-domains",
    vignette: "ch-cases",
    num: "VIII",
    question: "How do you stop a program from mixing up values of the same integer type?",
    title: "Domains and valid values",
    standfirst: "Two numbers can both be stored in a `u32` and mean completely different things, like kilometers and miles. A domain attaches a named label—and an optional rule—to a type at compile time so the compiler keeps them apart without changing how the number is stored.",
    staves: [
      {
        title: "Keeping units distinct",
        figure: {
          kind: "code",
          code: `domain u32::Km requires self > 0u32;

data Route {
    distance: u32 in Km;
}

machine plan_trip(distance: u32 in Km) -> Route {
    Route { distance: distance }
}

machine main() {
    let leg: u32 in Km = 120u32 as +Km;
    let trip: Route = plan_trip(leg);
}`,
          highlight: [1, 4, 7, 12],
        },
        notes: [
          { for: 1, text: "This declares a domain named `Km` on `u32`. Every value carrying `Km` must satisfy `self > 0u32`, so zero is excluded." },
          { for: 4, text: "`u32 in Km` means a `u32` labeled with `Km`. At run time it is still an ordinary 4-byte integer with no extra tag." },
          { for: 7, text: "`plan_trip` only accepts `u32 in Km`. A bare `u32`—even a positive one—cannot be passed here without labeling it first." },
          { for: 12, text: "`as +Km` attaches the `Km` label to `120u32`. The compiler checks `120 > 0` here; writing `0u32 as +Km` would fail to compile. To go back to a bare `u32` for plain arithmetic, write `leg as -Km`." },
          { for: 13, text: "Because `leg` already has type `u32 in Km`, `plan_trip` accepts it and stores it inside `Route`." },
        ],
      },
      {
        title: "A rejected unit mix-up",
        figure: {
          kind: "code",
          code: `domain u32::Km requires self > 0u32;
domain u32::Miles requires self > 0u32;

data Route {
    distance: u32 in Km;
}

machine plan_trip(distance: u32 in Km) -> Route {
    Route { distance: distance }
}

machine main() {
    let leg: u32 in Miles = 75u32 as +Miles;
    let trip: Route = plan_trip(leg);
}`,
          reject: "carries `u32::Miles` and the parameter it is passed for declares `u32::Km`",
          highlight: [2, 13, 14],
        },
        notes: [
          { for: 2, text: "`Miles` has the exact same rule (`self > 0u32`) as `Km`, but a different name. Omega never treats two different domains as interchangeable." },
          { for: 14, text: "This example should fail. Even though `75` is a positive `u32`, its type is `u32 in Miles`, not `u32 in Km`, so the compiler catches the mix-up before the program runs." },
        ],
      },
      {
        title: "Choosing a domain or a precondition",
        figure: {
          kind: "prose",
          text: "Use a domain when the meaning itself matters—such as kilometers vs. miles, validated bytes vs. raw input, or a rule that travels with a field across several machines. For a one-off rule between two arguments, like checking that an order fits the remaining stock, write a `requires` clause on that machine instead.",
        },
        notes: [
          { text: "Domains can also carry no `requires` clause at all—`domain u32::Km;` still keeps kilometers separate from plain `u32` and `Miles`." },
        ],
      },
    ],
  },
  {
    id: "ch-loops",
    vignette: "ch-7",
    num: "IX",
    question: "How does a repeated step make progress?",
    title: "Loops and termination",
    standfirst: "A loop needs a way to carry values to the next step and a reason to stop. In this countdown the argument carries the remaining work. Each step reduces it by one.",
    staves: [
      {
        title: "A countdown loop",
        figure: {
          kind: "code",
          code: `machine countdown(n: u64) -> u64 {
    transition n > 0u64 {
        true -> tick(n),
        _    -> n
    }

    machine tick(n: u64) -> u64
    requires n > 0u64
    terminates by n
    {
        let next: u64 = n - 1u64;
        transition next > 0u64 {
            true -> tick(next),
            _    -> next
        }
    }
}

machine main() {
    let answer: u64 = countdown(3u64);
}`,
          highlight: [3, 4, 13],
        },
        notes: [
          { for: 1, text: "`n: u64` names an unsigned 64-bit input. The arrow after the parentheses gives the result type. The suffix in `0u64` gives zero the same type." },
          { for: 2, text: "A `transition` ends the current machine’s work. It tests the expression after `transition` once and takes the first matching branch, called an arm. All possible inputs must be covered." },
          { for: 3, text: "For a positive input, pass `n` to `tick` and use its result as the answer. The `_` arm handles what remains, here zero, by returning `n` directly." },
          { for: 7, text: "Nesting keeps the name `tick` local to `countdown`. The helper takes its own argument and states what it needs to subtract one safely." },
          { for: 9, text: "Termination is the default promise. `terminates by n` tells the compiler which quantity must decrease around this loop." },
          { for: 11, text: "`let` gives the subtraction’s result a name. The binding `next` keeps that value for the rest of this call." },
          { for: 13, text: "Follow the arguments from 3 to 2 to 1. Each call is the last step of its arm, so the loop needs no growing stack of waiting calls. At 1, `next` is 0 and the loop finishes." },
        ],
      },
      {
        title: "Progress through the countdown",
        figure: {
          kind: "table",
          head: ["Input", "Next step"],
          rows: [
            ["`countdown(3)`", "Call `tick(3)` because 3 is positive."],
            ["`tick(3)` and `tick(2)`", "Pass 2 and then 1 to the next call."],
            ["`tick(1)`", "Return 0 directly. Calling `tick(0)` would violate its requirement."],
            ["`countdown(0)`", "Return 0 without entering `tick`."],
          ],
        },
        notes: [
          { text: "`terminates by n` gives the compiler a quantity to check. A recursive step that kept the same `n` would fail that proof." },
          { text: "A program reading from an open stream might never see the end. `terminates?` allows that possibility. A separate `blocks?` clause describes whether the worker may wait." },
        ],
      },
    ],
  },
  {
    id: "ch-errors",
    vignette: "ch-5",
    num: "X",
    question: "How can a caller recover from bad input?",
    title: "Errors and recovery",
    standfirst: "An input byte can be perfectly valid data for the computer and still be wrong for your program. Return a case for each outcome so the caller has enough information to decide what to do.",
    staves: [
      {
        title: "Recognizing a decimal digit",
        figure: {
          kind: "code",
          code: `data Parsed {
    case Digit(value: u8);
    case Invalid(byte: u8);
}

machine parse(byte: u8) -> Parsed {
    transition byte >= 48u8 && byte <= 57u8 {
        true -> Parsed::Digit { value: byte - 48u8 },
        false -> Parsed::Invalid { byte: byte }
    }
}`,
          highlight: [2, 3, 7],
        },
        notes: [
          { for: 2, text: "`Digit` carries the number. The byte 48 produces a successful zero, so zero would make an ambiguous error signal." },
          { for: 3, text: "`Invalid` keeps the byte that failed. A caller can use it in a diagnostic or ask the user to try again." },
          { for: 7, text: "The comparison runs for each input. The compiler checks the subtraction on the branch where the range holds." },
          { for: 8, text: "The byte 55 produces `Digit` with value 7." },
          { for: 9, text: "The byte 65, the letter A, produces `Invalid` with byte 65. The machine returns normally in both cases." },
        ],
      },
      {
        title: "Where to handle a failure",
        figure: {
          kind: "table",
          head: ["Situation", "Program behavior"],
          rows: [
            ["Unknown byte from a file", "Return a case such as `Invalid`. The caller can report it or continue."],
            ["Call with an unproved precondition", "The compiler rejects the call. Establish the fact on a branch or change the contract."],
            ["A covered trap occurs", "Execution crashes without normal cleanup. A caller cannot match that crash as a return value."],
          ],
        },
        notes: [
          { text: "A `match` must cover the alternatives. Decide which ones need distinct handling. The final program reports invalid text separately from a failed read." },
          { text: "A crash clause such as `crashes? Trap` permits that outcome. Use an ordinary result when the caller needs to recover." },
        ],
      },
    ],
  },
  {
    id: "ch-6",
    num: "XI",
    part: "Memory and resources",
    question: "How do you lend just part of a buffer?",
    title: "Byte arrays and slices",
    standfirst: "A fixed array owns a known number of bytes. A slice borrows a range of them. This lets one machine read buffers of different lengths while the compiler still checks every index.",
    staves: [
      {
        title: "Reading the first byte",
        figure: {
          kind: "code",
          code: `machine first(text: @[u8]) -> u8
requires text.length > 0u64
{
    text[0]
}

machine main() {
    let label: [u8; 4] = "hall";
    let whole: u8 = first(@label[..]);
    let part: u8 = first(@label[1u64..4u64]);
}`,
          highlight: [2, 9, 10],
        },
        notes: [
          { for: 1, text: "`@[u8]` is a shared byte slice. It carries a length, so `first` can ask for exactly what it needs." },
          { for: 2, text: "Index zero exists only in a nonempty slice. The caller must establish that fact before the read." },
          { for: 8, text: "The four ASCII letters occupy four bytes. A byte count can differ from a character count when text uses more than one byte per character." },
          { for: 9, text: "`[..]` covers the whole array. The result is 104, the byte for h." },
          { for: 10, text: "The range starts at index 1 and stops before 4. Its three bytes spell “all”, so this call returns 97, the byte for a." },
        ],
      },
    ],
  },
  {
    id: "ch-memory",
    vignette: "ch-3",
    num: "XII",
    question: "What happens when the buffer fills up?",
    title: "Memory and allocation",
    standfirst: "Suppose readings arrive in batches of unknown size. A buffer with four slots can handle thousands of readings if you process each batch before reusing its space.",
    staves: [
      {
        title: "Where memory comes from",
        figure: {
          kind: "table",
          head: ["Storage", "When you use it"],
          rows: [
            ["Stack", "A machine needs space for local work during a call. Omega checks how much stack the program can need at once."],
            ["Static", "A table of constants can stay in place for the life of the program. Its space is set aside at installation."],
            ["Allocated", "You find out how many items to store as input arrives. An allocator hands out blocks of memory on request."],
          ],
        },
        notes: [
          { text: "Omega has no default heap that every machine can use. A caller can give a machine an allocator that manages a specific region of memory." },
          { text: "That lets the caller set a limit. An allocator with a 64-byte region can hand out blocks within those 64 bytes. Getting more memory from the host requires access to a boundary service that provides it." },
        ],
      },
      {
        title: "Five readings, four slots",
        figure: {
          kind: "vector",
          steps: [
            { action: "Start with three readings", block: "A", values: [10, 20, 30], capacity: 4 },
            { action: "Fill the last slot", block: "A", values: [10, 20, 30, 40], capacity: 4 },
            { action: "Process the batch and reset the length", block: "A", values: [], capacity: 4 },
            { action: "Start the next batch", block: "A", values: [50], capacity: 4 },
          ],
        },
        notes: [
          { text: "Length counts the values present. Capacity counts all the slots, including the empty ones. Each `u32` takes four bytes, so block A holds four values in 16 bytes." },
          { text: "After the fourth reading, process the batch before accepting 50. Resetting the length makes the slots reusable. It does not erase their bytes." },
          { text: "These readings are ordinary integers. If an element owns a resource, discharge or transfer that obligation before reusing its slot." },
        ],
      },
      {
        title: "Checking for a free slot",
        figure: {
          kind: "code",
          code: `machine has_room(
    readings: @[u32],
    used: u64
) -> bool
    reaches none
{
    let slots: u64 = readings.length;
    used < slots
}`,
          highlight: [2, 3, 7, 8],
        },
        notes: [
          { for: 2, text: "Lend the whole array as a slice here, including the unused slots." },
          { for: 3, text: "Pass the number of readings already in this batch separately." },
          { for: 7, text: "The array has four slots even when this batch is empty." },
          { for: 8, text: "At three readings the answer is true. At four it is false. After processing and resetting the batch it is true again." },
        ],
      },
      {
        title: "When the allocator runs out of space",
        figure: {
          kind: "prose",
          text: "What if you need to retain the entire batch? Suppose you ask for 32 bytes but only 24 remain in a bump allocator’s region. The caller can report that limit or arrange more storage. The original readings still occupy their four slots.",
        },
        notes: [
          { text: "A bump allocator hands out blocks in order by advancing a position in its region. A failed request leaves that position unchanged. Returning a block makes its space available again only after the allocator resets." },
        ],
      },
      {
        title: "Choosing how to request space",
        figure: {
          kind: "table",
          head: ["What you know", "What the caller does"],
          rows: [
            ["The required space fits", "For an allocator with a proved allocation operation, establish that a suitably aligned block fits before the call."],
            ["The request might fail", "Try the allocation. Match the returned outcome and choose a recovery path. You can skip checking available space first."],
            ["Only the current chunk matters", "Process it and reuse a fixed buffer. The input chapter does this with four bytes."],
          ],
        },
        notes: [
          { text: "Checking a slot in a buffer and asking an allocator for another block answer different questions. The first can succeed even when the allocator has no space left." },
        ],
      },
    ],
  },
  {
    id: "ch-cleanup",
    vignette: "ch-build",
    num: "XIII",
    question: "Who must finish the work or return the resource?",
    title: "Resource ownership and cleanup",
    standfirst: "A reservation represents a responsibility. You can pass it to someone else or finish it. A linear value lets the compiler check that every normal path accounts for that responsibility.",
    staves: [
      {
        title: "Consuming a reservation",
        figure: {
          kind: "code",
          code: `data Reservation [linear] {
    seat: u32;
}

machine cancel(ticket: Reservation) -> u32 {
    let Reservation { seat } = move ticket;
    seat
}

machine main() {
    let held: Reservation = Reservation { seat: 12u32 };
    let available: u32 = cancel(move held);
}`,
          highlight: [1, 6, 12],
        },
        notes: [
          { for: 1, text: "There can be several copies of the number 12. The reservation itself has a stricter rule. This type is linear and declares no automatic cleanup." },
          { for: 5, text: "`cancel` takes ownership. A read-only borrow could tell us the seat number, but the caller would still own the ticket." },
          { for: 6, text: "The pattern takes the reservation apart and binds its `seat` field. The wrapper has been consumed." },
          { for: 12, text: "After the move, using `held` a second time would be rejected. The caller gets the number 12 back." },
          { text: "This example models the ticket only. A booking system must also update its seat inventory. Accounting for a ticket cannot prove that an external service recorded a cancellation." },
        ],
      },
      {
        title: "When storage can be reused",
        figure: {
          kind: "table",
          head: ["Resource", "What ends its use"],
          rows: [
            ["Local work", "A returning call releases its stack space. A borrow must end before the storage it needs disappears."],
            ["Value with `access DroppedBy<...>`", "On a normal path, the cleanup machine selected by the type’s `access` policy consumes the value when cleanup is due. The owner can also consume it explicitly."],
            ["Block from a bump allocator", "Return the cleaned block to the allocator. Reset can reuse the region once all the issued blocks have been accounted for."],
          ],
        },
        notes: [
          { text: "Automatic cleanup must complete normally without waiting or crashing. If closing a resource can fail, make that an explicit operation and decide how to handle the result." },
          { text: "A program can still hold resources longer than necessary. A long-lived list of unused entries can exhaust a region even when every access is safe." },
        ],
      },
    ],
  },
  {
    id: "ch-5",
    num: "XIV",
    part: "Services and input",
    question: "How does a program get access to a service?",
    title: "Traits and services",
    standfirst: "A trait lists the operations an implementation must provide. This example defines its own service with `public boundary trait Clock`. The name `Clock` comes from that line. It’s neither built in nor imported. The test build selects `FakeClock` as the provider. It always returns 1000 without reading the operating system’s clock. Even with this local provider, `reaches Clock` records the call’s dependency on the service.",
    staves: [
      {
        title: "A clock and a test provider",
        figure: {
          kind: "code",
          code: `public boundary trait Clock {
    machine now() -> u64 reaches Clock;
}

public FakeClock satisfies Clock {
    machine now() -> u64 {
        1000u64
    }
}

machine timestamp() -> u64 reaches Clock {
    Clock::now()
}`,
          highlight: [1, 2, 5, 7, 11, 12],
        },
        notes: [
          { for: 1, text: "This declaration introduces the name `Clock`. A boundary trait lets callers use the same operation with different providers." },
          { for: 2, text: "Read the whole line as one signature. `now()` takes no arguments, `-> u64` gives the result type and `reaches Clock` declares the service dependency. The semicolon ends the declaration." },
          { for: 5, text: "`satisfies` makes `FakeClock` a candidate to provide `Clock`. The build selects the provider separately." },
          { for: 7, text: "The test provider returns the constant `1000u64` every time. A test can predict the answer." },
          { for: 11, text: "The call to `Clock::now()` uses the service declared in the trait. If you change `timestamp` to say `reaches none`, the compiler rejects that call." },
          { for: 12, text: "`Clock::now()` calls the selected provider’s operation. A build can choose a real clock without changing this line." },
        ],
      },
      {
        title: "Service reach and access rights",
        figure: {
          kind: "table",
          head: ["Question", "Where to look"],
          rows: [
            ["Which services could this call use?", "The operation’s `reaches` clause. For example, `Console::write_line` reaches `StandardOutput`."],
            ["Which implementation runs?", "The provider selected for this target or test."],
            ["What can the operation access?", "The authority supplied to it, such as a designated output stream or a value granting access to a particular resource."],
          ],
        },
        notes: [
          { text: "For a machine with a checked body, the compiler derives service use from its calls. Writing `reaches` sets an upper limit. Writing `reaches none` rules out any service reach." },
          { text: "Naming a service grants no access by itself. A machine that may write to standard output still needs a stream supplied by its environment." },
        ],
      },
    ],
  },
  {
    id: "ch-input",
    vignette: "ch-6",
    num: "XV",
    question: "What if the next line is longer than the buffer?",
    title: "Reading bounded input",
    standfirst: "The user can type a line longer than your buffer. Give the console a writable slice and handle the bytes it returns. If you only need to inspect each byte once, a small buffer can handle a long line.",
    staves: [
      {
        title: "Reading 20265 followed by a line feed",
        figure: {
          kind: "table",
          head: ["Four-byte buffer", "What the reader reports"],
          rows: [
            ["First read · `2 0 2 6`", "`Full(4)` means all four slots were used before a line feed arrived. Validate those four digits."],
            ["Second read · `5 LF`", "`LineComplete(2)` includes the line feed. Validate just the 5. The other two slots are outside this result."],
          ],
        },
        notes: [
          { text: "`Console::read_line` can wait for input. The caller lends `@mutable buf[..]` and keeps the array. The operation writes a prefix and reports its length." },
          { text: "`LF` is byte 10. A line feed in the fourth slot completes the line in one call. A line feed just after four digits needs a second call." },
          { text: "The counts here describe results. In source, a pattern such as `LineReadResult::Full { count }` gives the count a name." },
        ],
      },
      {
        title: "Deciding what to keep",
        figure: {
          kind: "table",
          head: ["Outcome", "Choice in the final program"],
          rows: [
            ["`Full`", "Check the chunk and keep a single fact about prior digits. Continue reading."],
            ["`LineComplete`", "Exclude the final LF and check the rest of this chunk."],
            ["`EndOfInput`", "Check any remaining bytes. Accept a final line without LF."],
            ["`Error`", "Report a failed read even if some bytes arrived."],
          ],
        },
        notes: [
          { text: "`Invalid` is the initial case of the result type. The console contract excludes it on a completed read. An empty line has a real line feed and is a separate situation." },
          { text: "To save the whole line, choose a size limit or request more storage. To validate digits, we can discard each checked chunk. A full buffer alone tells us nothing about available heap memory." },
        ],
      },
    ],
  },
  {
    id: "ch-concurrency",
    vignette: "ch-2",
    num: "XVI",
    question: "What can keep working while a call waits?",
    title: "Concurrency and waiting",
    standfirst: "A worker runs a piece of a program. When it needs input, it may have to wait. When several workers can make progress, the program must also decide which data each one can change.",
    staves: [
      {
        title: "Blocking, suspension and termination",
        figure: {
          kind: "table",
          head: ["Contract", "What can happen"],
          rows: [
            ["`blocks?`", "The call may occupy its worker while waiting."],
            ["`suspends?`", "The call may pause to let its worker run other tasks."],
            ["`terminates?`", "The call may run forever, even if it never waits."],
          ],
        },
        notes: [
          { text: "In the final project, the caller writes `blocks?` before `Console::read_line` to acknowledge that the read may block. If input is ready, the call can return immediately." },
          { text: "A data processor can keep working on earlier input while another worker waits for more. It needs separate space for the next read if the earlier buffer is still borrowed." },
        ],
      },
      {
        title: "Splitting a buffer into independent ranges",
        figure: {
          kind: "code",
          code: `machine mark(left: @mutable [u8], right: @mutable [u8])
requires left.length > 0u64, right.length > 0u64
{
    left[0] = 1u8;
    right[0] = 2u8;
}

machine main() {
    mutable cells: [u8; 4];
    mark(@mutable cells[0u64..2u64], @mutable cells[2u64..4u64]);
}`,
          highlight: [1, 10],
        },
        notes: [
          { for: 1, text: "`mark` needs exclusive access to both slices at the same time. The example runs on one worker so you can see the access rule in isolation." },
          { for: 2, text: "The preconditions prove that both writes to index 0 are valid." },
          { for: 10, text: "The first range covers indexes 0 and 1. The second covers 2 and 3. Changing the second start to 1 would overlap the first borrow." },
          { text: "A scoped worker pool can lend disjoint output slices to different workers. The storage must stay alive until the workers finish. Splitting a slice by itself starts no tasks." },
        ],
      },
    ],
  },
  {
    id: "ch-build",
    num: "XVII",
    part: "Building and testing",
    question: "How does the build choose dependencies and an entry point?",
    title: "Build plans",
    standfirst: "The build tells Omega what to make, which packages the program needs and where execution begins. This build uses the greeting from Chapter I as the entry point on six targets.",
    staves: [
      {
        title: "Dependencies and entry points",
        figure: {
          kind: "code",
          code: applicationBuild,
          filename: "build.omg",
          companion: hello,
          highlight: [7, 15, 16],
        },
        notes: [
          { for: 1, text: "Save the greeting as `main.omg` beside this file. The import gives it the local alias `app`." },
          { for: 6, text: "The compiler lends `build` a writable plan. The build machine fills it in before the application is compiled." },
          { for: 7, text: "The product is an application named `learn_omega`. A library would use a different product type." },
          { for: 8, text: "The bundled `system` package provides the console interface. Importing a file selects a name. Adding the dependency makes its package available." },
          { for: 11, text: "This array lists the two services the application allows through this dependency. Its type fixes the length at two." },
          { for: 15, text: "`@services[..]` lends a read-only view of the whole list. The build registers the dependency and discards the operation’s return value with `_ =`." },
          { for: 16, text: "`Build::bind` selects `start` in the imported application file for this target’s `ProgramEntry`. The same source can start on Linux, macOS and Windows." },
        ],
      },
    ],
  },
  {
    id: "ch-7",
    num: "XVIII",
    question: "What still needs a test after the compiler accepts the code?",
    title: "What omega --check verifies",
    standfirst: "The compiler checks the rules of the language and the contracts you write. Tests compare the program’s behavior with the result you intended. A useful example needs both.",
    staves: [
      {
        title: "Checking and running the greeting",
        figure: {
          kind: "table",
          head: ["Command", "What to check"],
          rows: [
            ["`omega --check build.omg`", "Does the project satisfy its types, ownership rules, bounds, contracts and service limits?"],
            ["`omega run build.omg`", "The Psi interpreter runs the entry machine. Check that the greeting appears once, followed by a line ending, and the process exits with status 0."],
            ["`omega build build.omg`", "Build the native executable. Run the published file on its target and check the same output and exit status."],
          ],
        },
        notes: [
          { text: "Run these commands in the folder containing the two files from Chapters I and XVII. If Omega asks for package review, inspect the requested dependencies and entry binding before accepting them." },
          { text: "A typo in “Hello, Omega.” can satisfy every written contract. Comparing the actual output with the expected text catches that mistake." },
        ],
      },
      {
        title: "Testing a boundary value",
        figure: {
          kind: "table",
          head: ["Input to bump", "Expected return and state"],
          rows: [
            ["Count 2, limit 3", "Return `true` and leave the count at 3."],
            ["Count 3, limit 3", "Return `false` and leave the count at 3."],
          ],
        },
        notes: [
          { text: "Both tests end at 3. Checking only the final count would miss a machine that always returns `true`. Check the return value too." },
        ],
      },
    ],
  },
  {
    id: "ch-8",
    num: "XIX",
    question: "How do you review a machine written by an agent?",
    title: "Reviewing generated code",
    standfirst: "When you ask an agent to write a machine, tell it which results matter, which data it may change and which services it needs. Use those same decisions to review the code.",
    staves: [
      {
        title: "A request for a counter",
        figure: {
          kind: "prose",
          text: "Write a machine that accepts a mutable borrow of a counter. If the count is below the limit, increase the count by one and return true. Otherwise return false and leave the counter unchanged. Keep the limit fixed. Use no external services.",
        },
        notes: [
          { text: "Ask for tests with room left, at the limit and with a zero limit. Write down the expected result of each test before reading the implementation." },
        ],
      },
      {
        title: "Review questions",
        figure: {
          kind: "table",
          head: ["Concept", "Question"],
          rows: [
            ["Data", "Where does the program establish that the count cannot exceed the limit?"],
            ["Ownership", "Does the caller still own the counter after the call?"],
            ["Mutation", "Which lines can write the count or the limit?"],
            ["Control flow", "Which arm runs when the count equals the limit?"],
            ["Arithmetic", "What proves the increment fits, even at the largest possible limit?"],
            ["Service reach", "Could any helper print, read input or exit the process?"],
            ["Tests", "Do the tests compare the return value and both fields with their expected values?"],
          ],
        },
        notes: [
          { text: "A promise like `count <= limit` still permits a machine to do nothing. Ask which contract or test would catch a missing increment." },
        ],
      },
    ],
  },
  {
    id: "ch-capstone",
    num: "XX",
    part: "Complete programs",
    question: "How many digits does an integer need?",
    title: "Counting decimal digits",
    standfirst: "To count the digits of a positive integer, divide by ten until one digit remains. Start the count at one so that zero, too, has one digit. This program reports the count as its exit status.",
    staves: [
      {
        title: "The program and its loop",
        figure: {
          kind: "code",
          filename: "main.omg",
          code: `use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use {system}/console/console.omg;

// Expected exit: 4
machine start()
    reaches |process_authority|::StandardOutput + |process_exit|::ProcessExit
{
    let answer: i32 = count(2026u64, 1);
    |console|::Console::write_line("Counted the digits.");
    |process_exit|::ProcessExit::exit_process(answer);

    machine count(n: u64, digits: i32) -> i32
    terminates by n
    {
        transition n >= 10u64 && digits < 20 {
            true  -> count(n / 10u64, digits + 1),
            false -> digits
        }
    }
}`,
          highlight: [9, 16, 17, 18],
        },
        notes: [
          { for: 6, text: "Use this file in place of the greeting with the build from Chapter XVII. It needs the same two services." },
          { for: 9, text: "This is an ordinary call. When `count` returns, `start` saves the answer, prints a message and exits with the computed status." },
          { for: 13, text: "The two arguments carry all the loop’s state. Each call gets the remaining number and the count so far." },
          { for: 14, text: "Each iteration divides a number of at least ten by ten. The quotient is smaller, so `n` measures progress toward termination." },
          { for: 16, text: "A `u64` has at most 20 decimal digits. The compiler checks `count` for every allowed input. The guard `digits < 20` proves the addition fits even without knowing that the first call starts at one." },
          { for: 17, text: "Integer division drops the last digit. The recursive call passes the smaller number and the updated count." },
          { for: 18, text: "When one digit remains, return the count. The final result goes back to `start`." },
        ],
      },
      {
        title: "The four calls for 2026",
        figure: {
          kind: "table",
          head: ["Remaining number", "Count so far", "Next action"],
          rows: [
            ["2026", "1", "Divide by ten."],
            ["202", "2", "Divide by ten."],
            ["20", "3", "Divide by ten."],
            ["2", "4", "Return 4."],
          ],
        },
        notes: [
          { text: "The compiler checks the division, the increment and the decreasing argument. The expected exit comment records our prediction for this input. Running the program lets us compare the actual exit status with 4." },
          { text: "Try 0, 9 and 10 next. Expect 1, 1 and 2. The last two inputs test exactly where a second digit becomes necessary." },
        ],
      },
    ],
  },
  {
    id: "ch-reader",
    vignette: "ch-capstone",
    num: "XXI",
    question: "How can a four-byte buffer handle a long line?",
    title: "Validating a line of digits",
    standfirst: "Check that the first line contains at least one ASCII digit and nothing else. After each four-byte chunk, the reader only needs to remember whether it has seen a digit.",
    staves: [
      {
        title: "The complete reader",
        figure: {
          kind: "code",
          code: reader,
          filename: "main.omg",
          companion: inputBuild,
          highlight: [17, 30, 43, 45, 52, 58, 74],
        },
        notes: [
          { for: 5, text: "Four cases keep valid text, empty input, bad characters and read errors distinct." },
          { for: 12, text: "The entry may wait. A stream of digits that never ends could keep it running indefinitely." },
          { for: 17, text: "Start with `seen` set to `false`. The `blocks?` at the call site acknowledges a possible wait." },
          { for: 18, text: "Each arm prints one message and returns an exit status. The program reads only the first line and stops early on a bad chunk." },
          { for: 28, text: "Each read starts with four writable bytes. Only the full chunk passes a copy of all four bytes to `check_chunk`." },
          { for: 32, text: "`Full` means there was no LF in the chunk. Check all four bytes." },
          { for: 36, text: "At end of input there is no LF to remove. The last chunk can still contain digits." },
          { for: 38, text: "Treat an input error or an unexpected result as a failed read." },
          { for: 43, text: "Run `digits` only for a full chunk. The next `transition` tests its saved answer and each arm has one exit." },
          { for: 45, text: "On success, carry `true` to the next read. No digits need to be stored between calls." },
          { for: 51, text: "The count includes LF. Check for a positive count before subtracting one to leave only the bytes that need testing." },
          { for: 58, text: "After four digits, a second chunk containing only LF has zero digits of its own. `seen` keeps that line distinct from an empty one." },
          { for: 60, text: "This `match` can call `digits` because its arms rejoin at the local `result` binding." },
          { for: 69, text: "Each recursive call checks a shorter prefix. This check finishes even though reading the entire stream may not." },
          { for: 73, text: "The first two arms handle zero and counts above four. That leaves `n` between 1 and 4, so `n - 1` is a valid index." },
          { for: 74, text: "Check the last byte first and work backwards. Only codes 48 through 57 count as digits. A carriage return, byte 13, fails this rule." },
        ],
      },
      {
        title: "Adding standard input to the build",
        figure: {
          kind: "code",
          code: inputBuild,
          filename: "build.omg",
          companion: reader,
          highlight: [11, 12],
        },
        notes: [
          { for: 1, text: "Keep the filename `main.omg` so the import finds the reader." },
          { for: 11, text: "This application needs three services. The greeting and digit counter needed two." },
          { for: 12, text: "Add `StandardInput` to the dependency’s allowed services as well as the entry’s `reaches` clause." },
          { for: 17, text: "The same `start` machine is bound for each listed target." },
        ],
      },
      {
        title: "Testing the reader",
        figure: {
          kind: "table",
          head: ["Input", "Output and exit status"],
          rows: [
            ["`202` then LF", "`digits` · 0. LF fits in the last slot."],
            ["`2026` then LF", "`digits` · 0. A second read receives just LF."],
            ["`20265` then end of input", "`digits` · 0. The last digit arrives without LF."],
            ["Just LF or immediate end of input", "`empty` · 1."],
            ["`2026x` then LF", "`invalid` · 2. The second chunk contains a letter."],
            ["Failed read", "`read error` · 3."],
          ],
        },
        notes: [
          { text: "Save both files together. Run `omega --check build.omg`, then `omega run build.omg`. On a Unix shell, `printf '2026x\\n' | omega run build.omg` sends a bad digit in the second chunk. Use `echo $?` immediately afterward to see the status." },
          { text: "Try changing the rule to accept an empty line. The buffer bounds stay the same. Update the expected exit status and test both an empty line and four digits followed by LF." },
        ],
      },
    ],
  },
];
