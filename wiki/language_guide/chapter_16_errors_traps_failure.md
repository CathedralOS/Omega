# Chapter 16: Errors, traps, and failure

Omega has no exceptions. Recoverable failures are ordinary return values;
unrecoverable failures are crashes declared in the machine's header.

## Return a sum

```omega
data ParseResult {
    case Parsed(value: u32);
    case BadDigit(byte: u8);
}

machine parse_digit(byte: u8) -> ParseResult {
    transition byte >= 48 && byte <= 57 {
        true -> ParseResult::Parsed { value: (byte - 48) as u32 },
        false -> ParseResult::BadDigit { byte: byte }
    }
}

machine digit_or_zero(byte: u8) -> u32 {
    let parsed: ParseResult = parse_digit(byte);
    transition parsed {
        ParseResult::Parsed { value } -> value,
        ParseResult::BadDigit { byte } -> 0
    }
}
```

Callers must handle every case, and `value` exists only in `Parsed`. There is
no `?` operator: each layer matches and returns its own sum (or a generic
`Result<Value, Error>`). Write `_ = call();` to ignore a non-linear result. OS errors
and task cancellation ([Chapter 18](chapter_18_concurrency.md#cancel-a-task))
use the same pattern.

## Proof-carrying results and checked branches

A result case can carry a domain fact so callers skip repeat checks, and
operations that could fail (like dividing by zero) require a checked branch
first:

```omega
domain u32::TableIndex requires self < 16;
data Slot { case Found(index: u32 in TableIndex); case Full; }

data Division { case Quotient(value: u32); case ZeroDivisor; }

machine try_divide(numerator: u32, denominator: u32) -> Division {
    transition denominator {
        0 -> Division::ZeroDivisor,
        _ -> Division::Quotient { value: numerator / denominator }
    }
}
```

## Crashes

A crash stops execution immediately without cleanup. Omitting a crash clause
always means the machine cannot crash; `?` permits crashing, and a bare clause
guarantees every path crashes:

| Clause | Meaning |
| --- | --- |
| `crashes? Trap` | May fault (for example, trapping addition `+!`). |
| `crashes? Abort` | May abort execution. |
| `crashes Abort` | Guaranteed to abort; never returns normally. |

```omega
machine require_ready(ready: bool8) crashes? Abort {
    transition ready {
        true -> {},
        false -> { crash Abort; }
    }
}
```

If a helper starts crashing, every caller must declare the same cause (or prove
the crashing path unreachable).

## Machines that never return

A machine that can never return uses `Never` as its return type:

```omega
public machine fail() -> Never crashes Abort {
    crash Abort;
}

machine port_or_fail(parsed: bool8, port: u16) -> u16 crashes? Abort {
    transition parsed {
        true -> port,
        false -> fail()
    }
}
```

Because `fail()` never returns, it fits any branch type; code after it warns as
unreachable. See
[published no-return](../spec/language/state_contracts.md#published-no-return).

## After a crash and stack bounds

A crash abandons everything in flight and ends the execution domain without
unwinding—surviving another component's crash needs an isolation boundary
([recovery](../spec/language/effects.md#recovery-and-execution-domains)).
Stack overflow is not a runtime failure because the compiler bounds total stack
usage statically ([Chapter 3](chapter_3_machines.md#loops-are-recursion)).

## Where next

[Chapter 17](chapter_17_drops_and_cleanup.md) covers cleanup. Complete rules
live in [guarded crashes](../spec/language/effects.md#guarded-crashes).
