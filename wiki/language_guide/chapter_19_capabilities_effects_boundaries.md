# Chapter 19: Capabilities, reach, and boundaries

Omega code cannot touch the outside world by accident. Files, the console,
clocks, and hardware sit behind boundary traits. Your code declares which
services it uses, and the build chooses what implements each one.

## Declare and call a service

```omega
boundary trait Readable {
    machine read(path: [u8]::Utf8, output: @mutable Vec<u8>) -> ReadResult
        reaches Readable
        suspends?;
}

machine read_configuration(path: [u8]::Utf8, output: @mutable Vec<u8>) -> ReadResult
    reaches Readable
    suspends?
{
    suspends? Readable::read(path, output)
}
```

Call a boundary trait by path, like `Console::write_line`; there is no service
handle to thread through your code. `reaches Readable` records that
`read_configuration` uses that service.

## Select a provider

A Build selects which implementation backs a boundary trait on a target:

```omega
use {system}/console/console.omg;
use test_console.omg as provider;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "terminal_tests" };
    Build::select_provider::<|console|::Console, |provider|::TestConsole>(builder, linux_x86_64);
}
```

Target packages supply default providers for ordinary platforms, so most
programs never write this line.

```text
application -> library -> boundary trait -> selected provider -> syscall or firmware
```

## Limit the services a machine uses

The compiler infers a machine's reach from what it calls. Add a `reaches`
clause to set an upper bound that later edits cannot exceed:

```omega
machine greet() {
    Console::write_line("Hello");
}

machine greet_bounded() reaches StandardOutput {
    Console::write_line("Hello");
}

machine pure_math(value: u32) -> u32 reaches none { ... }
```

`reaches FirstService + SecondService` allows either service; `reaches none` allows none. `Console`
splits reading (`StandardInput`) from writing (`StandardOutput`), so a filter
declares `reaches StandardInput + StandardOutput`. Parameterized boundary
traits are named with their arguments, such as `reaches Sensor<17u64>`
([effects](../spec/language/effects.md#boundary-services-with-parameters)).

## Two providers and testable substitutes

One boundary trait is one provider slot. To select two independent providers
for the same operations, share an ordinary trait and declare a boundary trait
for each:

```omega
boundary trait TimeObservation {}

trait ClockOperations<State> {
    machine now(state: @mutable State) -> u64
        reaches TimeObservation;
}

data NoState {}

boundary trait WallClock: ClockOperations<NoState> {}
boundary trait SteadyClock: ClockOperations<NoState> {}
```

Code that calls `WallClock::now(@mutable none)` is tied to that slot. Code you
want to test against a fake takes `ClockOperations<State>` as a parameter instead:

```omega
data Entry { at: u64; }

machine stamp<State, const Clock: ClockOperations<State>>(clock: @mutable State, entry: @mutable Entry) {
    entry.at = Clock::now(clock);
}

data SimulatedClock { ticks: u64; }
Simulated satisfies ClockOperations<SimulatedClock> {
    machine now(state: @mutable SimulatedClock) -> u64 {
        state.ticks = state.ticks +% 1;
        state.ticks
    }
}

stamp::<NoState, WallClock>(@mutable none, @mutable entry);                   // real clock
stamp::<SimulatedClock, Simulated>(@mutable simulated_clock, @mutable entry); // fake
```

A boundary trait can be passed wherever a trait it inherits is expected, so
`WallClock` needs no wrapper. Because `ClockOperations` sets `reaches TimeObservation`
as a ceiling rather than a requirement, `stamp::<SimulatedClock, Simulated>` reaches
nothing.

## Forward reach and waiting through callbacks

A generic machine inherits whatever its callback reaches or waits on:

```omega
public data ApplyValue = machine(value: u32);

public machine apply<const Action: ApplyValue>(value: u32) {
    Action(value);
}

public data SuspendingTransform = machine(value: u32) -> u32 suspends?;

public machine transform<const Transform: SuspendingTransform>(value: u32) -> u32
    suspends?
{
    suspends? Transform(value)
}

public machine local(value: u32) -> u32 { value }

public machine example() -> u32 {
    transform::<local>(42)      // local never suspends, so no marker is needed
}
```

Leaving `reaches` off `ApplyValue` accepts callbacks with any reach; adding
`reaches none` would allow only pure callbacks. Likewise, `suspends?` accepts
both suspending and non-suspending callbacks, and calling `transform::<local>`
needs no marker.

## Pass authority as data

Reaching a service does not grant permission to touch a specific resource.
Permission to write one folder is a value, so a machine can only act on what it
was handed:

```text
save_cache(folder, bytes)        receives a writable folder, writes inside it
choose_and_save(bytes)           asks the user for a folder, then writes inside it
```

A domain with an access policy
([Chapter 8](chapter_8_domains.md#read-and-write-authority)) makes that
permission impossible to forge ([authority](../spec/resources/authority.md)).
Package review lists the services, authority, and foreign code each dependency
uses; only the root project can accept them ([package tools](packages.md)).

## Foreign code and native borrows

Providers keep conversions in checked Omega and bind only the native call. A
callback handed to foreign code declares the requirement and calling convention
it satisfies:

```omega
boundary trait WindowProcedure: Calling<MicrosoftX64Policy> {
    machine call(window: HWnd, message: u32, word: WParam, long: LParam) -> LResult
        reaches none;
}

boundary machine ApplicationWindow::dispatch(
    window: HWnd, message: u32, word: WParam, long: LParam
) -> LResult
    satisfies WindowProcedure::call
{
    ...
}
```

See [foreign bindings](../spec/build/foreign_bindings.md),
[callback registration](../spec/build/private_callbacks.md#registration-and-lifetime),
and [Chapter 20](chapter_20_memory_layout_abi.md).

Use `@mutable Value` for ordinary mutation. When a native interface hands you only
a raw `address`, `borrow_at::<Value>` and `borrow_mutable_at::<Value>` turn it into a
checked borrow, and `upgrade_mutability::<Value>` promotes a shared borrow:

```omega
use {omega}/language/core/memory/unsafe.omg as native;

machine clear_status(location: address) {
    let status: @mutable u16 = |native|::borrow_mutable_at::<u16>(location);
    $status = 0u16;
}
```

The caller vouches for alignment, valid contents, lifetime, and exclusive
access. Each unsafe operation requires explicit `Build::enable_unsafe`
admission, and the Psi interpreter refuses address-to-borrow calls. Treat any
`Unsafe` use in a library as malicious
([native borrows](../spec/resources/native_borrows.md)).

## Where next

For bounded console reads, see
[bounded input](../spec/resources/bounded_input.md); for immediate exit without
cleanup (`ProcessExit::exit_process`), see
[process exit](../spec/language/process_exit.md).
[Chapter 20](chapter_20_memory_layout_abi.md) covers layout and foreign data.
The complete rules are in [effects](../spec/language/effects.md) and
[provider selection](../spec/build/provider_selection.md).
