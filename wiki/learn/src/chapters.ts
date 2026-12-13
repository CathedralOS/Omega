// Learn Omega. Keep the complete application and its Build together so the
// verifier checks exactly the files readers see in chapters I and VII.
export interface Note {
  for?: number;        // 1-based code line the marginalia key ties to
  text: string;
}

export interface Staff {
  title?: string;
  figure:
    | { kind: "code"; code: string; highlight?: number[]; reject?: string; filename?: string; companion?: string }
    | { kind: "table"; head: string[]; rows: string[][] }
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
  title: string;
  standfirst: string;
  staves: Staff[];
}

export const hello = `use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use {system}/console.omg;

machine start()
reaches |process_authority|::StandardOutput + |process_exit|::ProcessExit
{
    |console|::Console::write_line("Hello, Omega.");
    |process_exit|::ProcessExit::exit_process(0);
}`;

export const applicationBuild = `use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "learn_omega" };
    let system: DependencyDescription = |dependency|::from_source(
        Source::Bundled { name: "system" }
    );
    let services: [BoundaryServiceReference; 2] = [
        Build::service::<|process_authority|::StandardOutput>(builder),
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

export const chapters: Chapter[] = [
  {
    id: "ch-1",
    num: "I",
    title: "Machines and imports",
    standfirst: "A machine is a named operation. Its signature lists the inputs it takes and the result it returns, if any. Here the job is to print a greeting and end the process.",
    staves: [
      {
        title: "The entry machine",
        figure: { kind: "code", filename: "main.omg", code: hello, highlight: [8, 9] },
        notes: [
          { for: 1, text: "Each `use` names a file. `{omega}` selects the toolchain’s files. `{system}` selects a dependency that the build adds in Chapter VII." },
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
          { text: "The compiler checks each call to `advance` against its `requires` clause before the program runs. On the true branch, `count < limit` proves there’s room to add one." },
          { text: "The fields hold the state. A `transition` chooses what happens next. Both machines work on the same counter through a mutable borrow." },
        ],
      },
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
    ],
  },
  {
    id: "ch-3",
    num: "III",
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
    num: "IV",
    title: "Cases and ownership",
    standfirst: "A record groups fields that belong together. A type with cases describes alternatives. A traffic light has exactly one active phase, so a single value can represent every valid choice.",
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
          { for: 1, text: "A type with alternatives is called a sum type. Each `case` names one possibility. `[copy]` lets us reuse a phase after passing it by value." },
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
    num: "V",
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
    id: "ch-5",
    num: "VI",
    title: "Traits and services",
    standfirst: "A trait specifies operations that an implementation must provide. A boundary trait lets a program call a service through that contract while the build selects the implementation.",
    staves: [
      {
        title: "A clock and a test provider",
        figure: {
          kind: "code",
          code: `public boundary trait Clock {
    machine now() -> u64
        reaches Clock;
}

public FakeClock satisfies Clock {
    machine now() -> u64 {
        1000u64
    }
}

machine timestamp() -> u64 reaches Clock {
    Clock::now()
}`,
          highlight: [1, 6, 13],
        },
        notes: [
          { for: 2, text: "The requirement tells callers that `now` takes no arguments and returns an unsigned integer. The trait leaves the implementation to a provider." },
          { for: 3, text: "The operation explicitly declares the service it reaches. The compiler uses that declaration when checking callers." },
          { for: 6, text: "`satisfies` gives this implementation a name and identifies the trait it implements. A test build can select `FakeClock` to make the reading predictable." },
          { for: 13, text: "`timestamp` calls the trait operation. With the test provider selected, it gets 1000. A different provider can read a real clock without changing this call." },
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
    id: "ch-build",
    num: "VII",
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
    id: "ch-6",
    num: "VIII",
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
    num: "IX",
    title: "Memory and allocation",
    standfirst: "How can a list grow when stack space is limited? A vector is a list that keeps its elements together in a separate block of memory. A local vector can keep a fixed-size description of that block on the stack. When the block fills up, the program can move the elements to a larger one.",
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
        title: "Growing a vector from three items to five",
        figure: {
          kind: "vector",
          steps: [
            { action: "Start with three values", block: "A", values: [10, 20, 30], capacity: 4 },
            { action: "Push 40", block: "A", values: [10, 20, 30, 40], capacity: 4 },
            { action: "Move the four values into a larger block", block: "B", values: [10, 20, 30, 40], capacity: 8 },
            { action: "Push 50", block: "B", values: [10, 20, 30, 40, 50], capacity: 8 },
          ],
        },
        notes: [
          { text: "Length counts the values present. Capacity counts all the slots, including the empty ones. Each `u32` takes four bytes, so block A holds four values in 16 bytes." },
          { text: "The core `push` operation uses an empty slot. If you try to push 50 into the full block, it returns the unchanged vector and the value 50." },
          { text: "Here the caller chooses to double capacity and asks for 32 bytes. Both blocks must fit during the move. Together they take 48 bytes of the original 64." },
          { text: "The caller passes B to `grow`, which moves the values and returns the updated vector and the empty block A on success. The caller can return A to its allocator and retry the push." },
        ],
      },
      {
        title: "Checking for a free slot",
        figure: {
          kind: "code",
          code: `use {omega}/language/core/collections/vec.omg;

machine has_room(values: @|vec|::Vec<u32>) -> bool
reaches none
{
    let used: u64 = |vec|::length::<u32>(values);
    let slots: u64 = |vec|::capacity::<u32>(values);
    used < slots
}`,
          highlight: [6, 7, 8],
        },
        notes: [
          { for: 3, text: "`Vec<u32>` is a vector of unsigned 32-bit integers. The `@` lets this machine inspect the vector while its caller keeps ownership." },
          { for: 4, text: "Reading the length and capacity needs no external service." },
          { for: 6, text: "Both calls use `::<u32>` to specify the element type. The capacity calculation uses the size of each element." },
          { for: 8, text: "At the start, `3 < 4` is true. After pushing 40, `4 < 4` is false. Moving to B makes `4 < 8` true before the fifth value is added." },
        ],
      },
      {
        title: "When the allocator runs out of space",
        figure: {
          kind: "prose",
          text: "Suppose another request used 24 bytes after you obtained A. Now only 24 of the 64 bytes remain, and B needs 32. The library’s `try_grow_with_bump` returns `Exhausted` with the original vector. You still have 10, 20, 30 and 40 in A. The caller can process those four values now or report that it needs more space.",
        },
        notes: [
          { text: "A bump allocator hands out blocks in order by advancing a position in its region. A failed request leaves that position unchanged. Returning a block makes its space available again only after the allocator resets." },
        ],
      },
    ],
  },
  {
    id: "ch-7",
    num: "X",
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
          { text: "Run these commands in the folder containing the two files from Chapters I and VII. If Omega asks for package review, inspect the requested dependencies and entry binding before accepting them." },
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
    num: "XI",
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
    num: "XII",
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
use {system}/console.omg;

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
          { for: 6, text: "Use this file in place of the greeting with the build from Chapter VII. It needs the same two services." },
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
];
