// Each step points back to the displayed source, including the build and review
// examples. Different runs always start from independent inputs.
export type Step = [
  line: number, node: number, values: string[], heading: string, why: string,
  cells?: string,
];
export interface Walkthrough {
  title: string;
  source?: string;
  lines: number[];
  fields: string[];
  layout: "path" | "fork" | "loop";
  nodes: string[];
  runs: { label: string; steps: Step[] }[];
}

// Lines 8–20 of Chapter II's separately embedded, approved Counter lesson.
export const counterExcerpt = `machine bump(counter: @mutable Counter) -> bool {
    transition counter.count < counter.limit {
        true -> advance(counter),
        false -> false,
    }

    machine advance(counter: @mutable Counter) -> bool
    requires counter.count < counter.limit
    {
        counter.count = counter.count + 1;
        true
    }
}`;

export const walkthroughs: Record<string, Walkthrough> = {
  "ch-1": {
    title: "Printing the greeting",
    lines: [1, 2, 3, 5, 6, 7, 8, 9, 10],
    fields: ["Output lines", "Exit status"],
    layout: "path",
    nodes: ["start", "write_line", "Hello, Omega.", "Exit process"],
    runs: [{ label: "Application entry", steps: [
      [5, 0, ["0", "—"], "Enter start", "The build selects this machine to run first. The imports above give names to the services it uses."],
      [8, 1, ["0", "—"], "Call the console", "Console selects the operation. The text in quotes is the argument passed to write_line."],
      [8, 2, ["1", "—"], "Print one line", "The console writes Hello, Omega. followed by a line ending. Control returns to start."],
      [9, 3, ["1", "0"], "Exit with status 0", "The exit service ends the process. The status goes to whoever started the program."],
    ] }],
  },
  "ch-execution": {
    title: "Two tickets and a fee",
    lines: [1, 2, 3, 4, 5, 6, 8, 9, 10, 11],
    fields: ["Ticket price", "pair", "Total"],
    layout: "path",
    nodes: ["cost", "twice(12)", "12 + 12", "Bind pair", "Add fee", "Return 25"],
    runs: [{ label: "Example call · cost()", steps: [
      [8, 0, ["12", "—", "—"], "Call cost", "The caller asks for cost(). To add the fee, cost first needs the price of two tickets."],
      [9, 1, ["12", "—", "—"], "Pass 12 to twice", "The call supplies n. The compiler can already prove that 12 fits the stated limit of 127."],
      [5, 2, ["12", "—", "—"], "Double the price", "The final expression adds 12 to itself and returns 24 to the waiting call."],
      [9, 3, ["12", "24", "—"], "Name the result", "The caller binds 24 to pair. The local parameter n belonged to twice."],
      [10, 4, ["12", "24", "—"], "Add one booking fee", "The fee applies once to the pair. Adding it inside twice would give a different calculation."],
      [10, 5, ["12", "24", "25"], "Return the total", "The value 25 goes back to the caller of cost."],
    ] }],
  },
  "ch-numbers": {
    title: "From a byte to a digit",
    lines: [1, 2, 3, 4, 5, 6],
    fields: ["byte", "Zero code", "Digit"],
    layout: "path",
    nodes: ["Caller", "digit_value", "Subtract 48", "Return 7"],
    runs: [{ label: "Example input · ASCII 7", steps: [
      [2, 0, ["55", "48", "—"], "Prove the input range", "Before execution the compiler checks that the example argument 55 lies between 48 and 57."],
      [1, 1, ["55", "48", "—"], "Pass the byte", "At run time, the machine receives 55. That is the ASCII code for the character 7."],
      [5, 2, ["55", "48", "—"], "Measure the distance from zero", "ASCII digits occupy consecutive codes. Subtracting the code for 0 leaves the digit’s value."],
      [5, 3, ["55", "48", "7"], "Return 7", "55 − 48 gives 7. The upper bound in ensures applies to every permitted input."],
    ] }],
  },
  "ch-3": {
    title: "Renaming a room",
    lines: [1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13],
    fields: ["Owner", "Access", "first"],
    layout: "path",
    nodes: ["main", "rename", "Write byte 0", "Read byte 0"],
    runs: [{ label: "One room · four bytes", steps: [
      [10, 0, ["main", "Local", "—"], "Create the room", "The four bytes spell hall. The first byte is 104, the code for lowercase h.", "h a l l"],
      [11, 1, ["main", "Exclusive", "—"], "Lend the same room", "The caller keeps ownership. The mutable borrow lets rename change the caller’s label.", "h a l l"],
      [6, 2, ["main", "Exclusive", "—"], "Replace h with H", "The write stores 72 in slot zero. The other three bytes stay in place.", "H a l l"],
      [12, 3, ["main", "Local", "72"], "Read the updated byte", "The borrow has ended. The caller reads the capital H from its own room.", "H a l l"],
    ] }],
  },
  "ch-cases": {
    title: "Copying a traffic light phase",
    lines: [1, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20],
    fields: ["initial", "Argument", "Result"],
    layout: "path",
    nodes: ["Set initial", "next(Red)", "once", "next(Green)", "twice", "Reuse initial"],
    runs: [{ label: "Three calls from main", steps: [
      [17, 0, ["Red", "—", "—"], "Keep the starting phase", "Phase permits copying. Passing the phase by value leaves initial available."],
      [18, 1, ["Red", "Red", "—"], "Pass a copy", "Inside next, the parameter phase holds Red. The match chooses one case."],
      [9, 2, ["Red", "Red", "Green"], "Red selects Green", "The selected value becomes following. Returning it gives once the value Green."],
      [19, 3, ["Red", "Green", "—"], "Use the first answer", "The second call receives once, so this time the input is Green."],
      [10, 4, ["Red", "Green", "Yellow"], "Green selects Yellow", "The caller binds this answer to twice. The original Red is still available."],
      [20, 5, ["Red", "Red", "Green"], "Pass initial again", "Calling next with the original Red gives Green again. The earlier calls never changed initial."],
    ] }],
  },
  "ch-4": {
    title: "Calling previous safely",
    lines: [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13],
    fields: ["n", "n > 0", "Result"],
    layout: "fork",
    nodes: ["reduce", "n > 0", "previous(n)", "Return 0"],
    runs: [
      { label: "Example call · reduce(3)", steps: [
        [8, 0, ["3", "—", "—"], "Enter with 3", "The caller of reduce can supply any byte. The helper previous has a stricter requirement."],
        [9, 1, ["3", "true", "—"], "Compare 3 with zero", "This test runs now. The compiler has already proved that taking the true arm satisfies the helper’s requirement."],
        [10, 2, ["3", "true", "—"], "Call previous", "The argument is positive, so subtracting one cannot take it below zero."],
        [5, 2, ["3", "true", "2"], "Return 2", "The answer is smaller than the input, as promised by ensures."],
      ] },
      { label: "Example call · reduce(0)", steps: [
        [8, 0, ["0", "—", "—"], "Start a separate call", "This time the argument is zero. No state carries over from the call with 3."],
        [9, 1, ["0", "false", "—"], "Zero fails the test", "The false arm runs. The requirement on previous matters only for calls that reach it."],
        [11, 3, ["0", "false", "0"], "Return zero directly", "This arm supplies the result without subtracting anything."],
      ] },
    ],
  },
  "ch-domains": {
    title: "Labeling a distance in kilometers",
    lines: [1, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14],
    fields: ["Value", "Type", "Route.distance"],
    layout: "path",
    nodes: ["main", "120 as +Km", "plan_trip", "Route"],
    runs: [{ label: "Call from main · 120 km", steps: [
      [11, 0, ["120", "u32", "—"], "Start in main", "120u32 is just a plain unsigned integer. Nothing in its type says what unit it represents yet."],
      [12, 1, ["120", "u32 in Km", "—"], "Attach the Km domain", "as +Km labels 120 as kilometers. The compiler checks 120 > 0 at compile time—at run time it is still the same 4-byte integer."],
      [13, 2, ["120", "u32 in Km", "—"], "Call plan_trip", "plan_trip only accepts u32 in Km. Passing a bare u32 or a u32 in Miles would be rejected before the program runs."],
      [8, 3, ["120", "u32 in Km", "120 km"], "Store it in Route", "Route keeps the Km domain on its distance field, so any later code reading trip.distance knows it is positive kilometers."],
    ] }],
  },
  "ch-loops": {
    title: "Counting down from three",
    lines: [1, 2, 3, 4, 7, 8, 9, 11, 12, 13, 14, 20],
    fields: ["n", "next", "Result"],
    layout: "loop",
    nodes: ["countdown", "next > 0", "tick(next)", "Return 0"],
    runs: [{ label: "Call from main · countdown(3)", steps: [
      [20, 0, ["3", "—", "—"], "Start with 3", "The initial argument is positive, so countdown calls tick with 3."],
      [11, 1, ["3", "2", "—"], "Compute the next value", "The first subtraction gives 2. The transition asks whether there is more work."],
      [13, 2, ["2", "—", "—"], "Continue with 2", "The next call takes 2 as its own n. The old call has no more arithmetic to do."],
      [12, 1, ["2", "1", "—"], "One more call remains", "Subtracting one gives 1. The test is still true."],
      [13, 2, ["1", "—", "—"], "Continue with 1", "The argument has decreased again. The compiler checks this progress using terminates by n."],
      [12, 1, ["1", "0", "—"], "Reach zero", "The next value is 0, so the transition takes the remaining arm."],
      [14, 3, ["1", "0", "0"], "Return the answer", "The last step returns 0 directly. There is no call to tick with zero."],
    ] }],
  },
  "ch-errors": {
    title: "Recognizing a digit",
    lines: [1, 2, 3, 4, 6, 7, 8, 9, 10, 11],
    fields: ["byte", "In range", "Payload"],
    layout: "fork",
    nodes: ["parse", "48 to 57?", "Digit", "Invalid"],
    runs: [
      { label: "Example input · character 0", steps: [
        [6, 0, ["48", "—", "—"], "Read the code for 0", "The caller passes the byte 48. Any byte is allowed here."],
        [7, 1, ["48", "true", "—"], "Include the lower bound", "48 passes both tests, so the digit calculation is safe."],
        [8, 2, ["48", "true", "0"], "Return a valid zero", "The Digit case carries 0. The caller can tell that parsing succeeded."],
      ] },
      { label: "Example input · character A", steps: [
        [6, 0, ["65", "—", "—"], "Read a letter", "This separate call receives the ASCII code for A."],
        [7, 1, ["65", "false", "—"], "65 exceeds 57", "The range test fails. The subtraction on the other arm never runs."],
        [9, 3, ["65", "false", "65"], "Keep the original byte", "The Invalid case carries 65 so a caller can report the offending character."],
      ] },
    ],
  },
  "ch-6": {
    title: "Reading two slices",
    lines: [1, 2, 3, 4, 5, 7, 8, 9, 10, 11],
    fields: ["Slice", "Length", "First byte"],
    layout: "path",
    nodes: ["Whole label", "first", "Range 1..4", "first"],
    runs: [{ label: "One array · two views", steps: [
      [9, 0, ["hall", "4", "—"], "Lend the entire label", "The shared view begins at index 0 of the array. It covers all four bytes.", "h a l l"],
      [4, 1, ["hall", "4", "104"], "Read h", "The first view starts at h, so whole gets 104.", "h a l l"],
      [10, 2, ["all", "3", "—"], "Change the starting index", "This view starts at array index 1 and stops before 4. The label itself stays intact.", "h a l l"],
      [4, 3, ["all", "3", "97"], "Read a", "Index 0 is relative to the slice. The first byte of all is 97, which becomes part.", "h a l l"],
    ] }],
  },
  "ch-memory": {
    title: "Checking buffer capacity",
    lines: [1, 2, 3, 4, 5, 6, 7, 8, 9],
    fields: ["used", "slots", "Has room"],
    layout: "path",
    nodes: ["has_room", "length", "capacity", "used < slots"],
    runs: [
      { label: "Example buffer · one free slot", steps: [
        [2, 0, ["—", "—", "—"], "Borrow the buffer", "The caller supplies a buffer with three values and one free slot. The dotted slot has no value.", "10 20 30 _"],
        [3, 1, ["3", "—", "—"], "Count the live values", "The length is three. Vacant space contributes nothing to that count.", "10 20 30 _"],
        [7, 2, ["3", "4", "—"], "Count all the slots", "The buffer’s 16 bytes of element storage can hold four 32-bit values.", "10 20 30 _"],
        [8, 3, ["3", "4", "true"], "One slot remains", "3 is less than 4. An append has space in the existing block.", "10 20 30 _"],
      ] },
      { label: "Example buffer · full block", steps: [
        [2, 0, ["—", "—", "—"], "Inspect a full buffer", "This call starts after the caller has filled the last slot with 40.", "10 20 30 40"],
        [3, 1, ["4", "—", "—"], "Read the new length", "All four slots now contain values.", "10 20 30 40"],
        [7, 2, ["4", "4", "—"], "Read the same capacity", "Using the final slot did not change the size of the block.", "10 20 30 40"],
        [8, 3, ["4", "4", "false"], "The current block is full", "This comparison says nothing about available memory elsewhere. The caller decides whether to request more.", "10 20 30 40"],
      ] },
      { label: "Example buffer · after reuse", steps: [
        [2, 0, ["—", "—", "—"], "Borrow the same block", "The caller has processed the four readings and reset the length.", "_ _ _ _"],
        [3, 1, ["0", "—", "—"], "Read the new length", "No readings belong to the next batch yet.", "_ _ _ _"],
        [7, 2, ["0", "4", "—"], "Read the same capacity", "The four slots are still there.", "_ _ _ _"],
        [8, 3, ["0", "4", "true"], "Room for the next reading", "0 is less than 4. The caller can now store 50 in the first slot.", "_ _ _ _"],
      ] },
    ],
  },
  "ch-cleanup": {
    title: "Cancelling a reservation",
    lines: [1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13],
    fields: ["Ticket owner", "Seat", "available"],
    layout: "path",
    nodes: ["Create ticket", "cancel", "Take apart", "Return seat"],
    runs: [{ label: "One linear ticket · seat 12", steps: [
      [11, 0, ["main", "12", "—"], "Reserve seat 12", "The binding held owns the ticket. Every normal path has to account for this linear value."],
      [12, 1, ["cancel", "12", "—"], "Move the ticket", "The parameter ticket takes ownership. The old binding can no longer supply the reservation."],
      [6, 2, ["Consumed", "12", "—"], "Take the ticket apart", "The pattern consumes the wrapper and binds its numeric field to seat."],
      [7, 3, ["Consumed", "12", "12"], "Return the seat number", "The caller receives a number. Using it to update a booking system would be a separate operation."],
    ] }],
  },
  "ch-5": {
    title: "Calling a clock service",
    lines: [1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13],
    fields: ["Service", "Provider", "Reading"],
    layout: "path",
    nodes: ["Define Clock", "Declare now", "FakeClock", "timestamp", "Clock::now", "Return 1000"],
    runs: [{ label: "From the declaration to a test call", steps: [
      [1, 0, ["Clock", "—", "—"], "Define the service", "This line gives our boundary trait the name Clock. We can now use that name in the rest of the example."],
      [2, 1, ["Clock", "—", "—"], "Read the signature", "The service promises a machine called now. It takes no arguments, returns a u64 and declares its dependency on Clock."],
      [5, 2, ["Clock", "FakeClock", "—"], "Choose a provider for the test", "This declaration offers FakeClock as an implementation. A separate build setting selects it for this example."],
      [11, 3, ["Clock", "FakeClock", "—"], "Call timestamp", "At run time, timestamp needs a reading. Its signature allows it to use Clock, even when the selected provider lives in this file."],
      [12, 4, ["Clock", "FakeClock", "—"], "Call Clock::now()", "The caller names the operation on Clock. The build’s choice sends this call to FakeClock."],
      [7, 5, ["Clock", "FakeClock", "1000"], "Return 1000", "FakeClock returns a fixed number without asking the operating system for the time. The caller gets 1000."],
    ] }],
  },
  "ch-input": {
    title: "Reading across a buffer boundary",
    source: "ch-reader",
    lines: [27, 28, 29, 30, 31, 32, 33, 34, 35, 43, 44, 45, 51, 52],
    fields: ["Read", "Count", "seen"],
    layout: "path",
    nodes: ["Read", "Full", "Check digits", "Read again", "LineComplete", "Exclude LF"],
    runs: [{ label: "Reader excerpt · 20265 followed by LF", steps: [
      [30, 0, ["1", "—", "false"], "Lend four writable bytes", "The console can write up to four bytes. Dotted cells are outside the reported input.", "_ _ _ _"],
      [32, 1, ["1", "4", "false"], "Receive 2026", "The buffer fills before a line feed arrives. The remaining input is still waiting.", "2 0 2 6"],
      [43, 2, ["1", "4", "false"], "Check the first four bytes", "All four are digits. The reader can discard the chunk and keep one fact about it.", "2 0 2 6"],
      [45, 3, ["2", "—", "true"], "Continue with seen set", "The next call has another four-byte window. Its first read continues where the previous read stopped.", "_ _ _ _"],
      [34, 4, ["2", "2", "true"], "Receive 5 and LF", "The count includes the line feed. Only the first two slots belong to this read.", "5 LF _ _"],
      [52, 5, ["2", "2", "true"], "Pass one byte to finish", "Subtracting the line feed leaves the character 5 to check. The count reported by the console was 2.", "5 LF _ _"],
    ] }],
  },
  "ch-concurrency": {
    title: "Writing to disjoint slices",
    lines: [1, 2, 3, 4, 5, 6, 8, 9, 10, 11],
    fields: ["Left indexes", "Right indexes"],
    layout: "path",
    nodes: ["Allocate cells", "Lend halves", "Write left", "Write right"],
    runs: [{ label: "One worker · two exclusive views", steps: [
      [9, 0, ["—", "—"], "Start with four bytes", "The local array starts at zero. The positions run from 0 on the left to 3 on the right.", "0 0 0 0"],
      [10, 1, ["0, 1", "2, 3"], "Split at index 2", "The compiler checks that the exclusive ranges do not overlap. This call runs on one worker.", "0 0 0 0"],
      [4, 2, ["0, 1", "2, 3"], "Write to left at index 0", "The first slot of the left view is array slot 0.", "1 0 0 0"],
      [5, 3, ["0, 1", "2, 3"], "Write to right at index 0", "The first slot of the right view is array slot 2. The left half keeps its value.", "1 0 2 0"],
    ] }],
  },
  "ch-build": {
    title: "Preparing the greeting",
    lines: [1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
    fields: ["Product", "Dependency", "Linux entry"],
    layout: "path",
    nodes: ["Set product", "List services", "Add system", "Bind start"],
    runs: [{ label: "Build excerpt · Linux x86-64 binding", steps: [
      [7, 0, ["Application", "—", "—"], "Choose an application", "The build machine fills in a plan. Building the greeting does not print it."],
      [11, 1, ["Application", "—", "—"], "List two services", "The array holds references to standard output and process exit. Its declared length is two."],
      [15, 2, ["Application", "system", "—"], "Register the dependency", "The plan records the bundled system package and the services permitted through it."],
      [16, 3, ["Application", "system", "start"], "Bind the Linux entry", "This call picks start for Linux x86-64. The remaining bindings in the full file cover five more targets."],
    ] }],
  },
  "ch-7": {
    title: "Checking a call to previous",
    source: "ch-4",
    lines: [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13],
    fields: ["Input range", "Call allowed"],
    layout: "path",
    nodes: ["Requirement", "Guard", "Positive arm", "Zero arm"],
    runs: [{ label: "Compile-time reasoning · both arms", steps: [
      [2, 0, ["1 to 255", "If positive"], "Read the helper’s contract", "Every call to previous needs an argument above zero. We are inspecting the proof before running the program."],
      [9, 1, ["0 to 255", "Depends"], "Consider every byte", "The caller accepts zero too. The guard separates positive arguments from zero."],
      [10, 2, ["1 to 255", "Yes"], "Check the call site", "On this arm the comparison establishes exactly the fact that previous requires."],
      [11, 3, ["0", "No call"], "Check the other arm", "This arm returns a constant. Both paths are covered by the proof. At run time only one executes."],
    ] }],
  },
  "ch-8": {
    title: "Reviewing the zero limit",
    source: "ch-2",
    lines: [8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20],
    fields: ["count", "limit", "Return"],
    layout: "fork",
    nodes: ["bump", "count < limit", "advance", "Return false"],
    runs: [{ label: "Counter excerpt · test input 0 of 0", steps: [
      [8, 0, ["0", "0", "—"], "Test the smallest full counter", "Start with both fields at zero. The rule count ≤ limit allows this input."],
      [9, 1, ["0", "0", "—"], "Compare equal values", "0 is not less than 0. The branch that would write the count is unreachable for this input."],
      [11, 3, ["0", "0", "false"], "Check all three observations", "Expect false, count 0 and limit 0. Checking just the fields would miss an incorrect return value."],
    ] }],
  },
  "ch-capstone": {
    title: "Counting the digits of 2026",
    lines: [9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20],
    fields: ["n", "digits", "Result"],
    layout: "loop",
    nodes: ["count", "Continue?", "Divide by 10", "Return digits"],
    runs: [{ label: "Application call · count(2026, 1)", steps: [
      [9, 0, ["2026", "1", "—"], "Count the first digit", "Even a single digit needs one position. Each division removes one more digit."],
      [16, 1, ["2026", "1", "—"], "Check both limits", "2026 is at least 10 and the count is below 20. The loop can continue."],
      [17, 2, ["202", "2", "—"], "Remove the final 6", "Integer division drops the remainder. Pass 202 and the increased count to the next call."],
      [16, 1, ["202", "2", "—"], "Test 202", "The remaining number still has at least two digits."],
      [17, 2, ["20", "3", "—"], "Remove the final 2", "Dividing 202 by 10 leaves 20. The count rises to 3."],
      [16, 1, ["20", "3", "—"], "Test 20", "Both conditions still hold, so there is one more division."],
      [17, 2, ["2", "4", "—"], "Remove the final 0", "Now only the leading 2 remains."],
      [16, 1, ["2", "4", "—"], "Stop at one digit", "2 is below 10. The remaining arm supplies the answer."],
      [18, 3, ["2", "4", "4"], "Return 4", "The caller prints its message and uses the answer as the process exit status."],
    ] }],
  },
  "ch-reader": {
    title: "Validating a second chunk",
    lines: [17, 19, 21, 30, 32, 33, 34, 35, 43, 44, 45, 52, 60, 61, 62],
    fields: ["seen", "Result", "Exit"],
    layout: "fork",
    nodes: ["read", "All digits?", "Valid", "BadDigit"],
    runs: [
      { label: "Reader excerpt · 20265 followed by LF", steps: [
        [45, 0, ["true", "—", "—"], "Keep the first success", "The reader checked 2026 and will read again. It only needs to remember that it saw digits.", "2 0 2 6"],
        [52, 0, ["true", "—", "—"], "Finish the final chunk", "The second read supplies 5 and LF. Pass one byte to finish after excluding LF.", "5 LF _ _"],
        [60, 1, ["true", "—", "—"], "Check the last digit", "The byte for 5 is 53. It lies inside the accepted range.", "5 LF _ _"],
        [61, 2, ["true", "Valid", "—"], "Accept the line", "Both chunks passed. The result travels back to start."],
        [19, 2, ["true", "Valid", "0"], "Print digits", "The match chooses the success message and status 0. The entry passes that status to process exit."],
      ] },
      { label: "Reader excerpt · 2026x followed by LF", steps: [
        [45, 0, ["true", "—", "—"], "Start with a valid prefix", "In this separate run the first four digits also pass. The second chunk changes the outcome.", "2 0 2 6"],
        [52, 0, ["true", "—", "—"], "Pass the remaining letter", "The next read contains x and LF. The digit check will examine x alone.", "x LF _ _"],
        [60, 1, ["true", "—", "—"], "Reject the letter", "The ASCII code 120 falls outside 48 through 57.", "x LF _ _"],
        [62, 3, ["true", "BadDigit", "—"], "Return BadDigit", "One invalid byte makes the whole line invalid."],
        [21, 3, ["true", "BadDigit", "2"], "Print invalid", "The program reports bad input with status 2. A failed read would have its own message and status."],
      ] },
    ],
  },
};
