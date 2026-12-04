# Chapter 11: Invariant windows

Some updates need more than one write, leaving a type's invariant temporarily
broken in between. Omega allows that gap—an **invariant window**—as long as
nothing else can observe the broken state.

```omega
data Span
requires start <= end
{
    start: u32;
    end: u32;
}

machine shift(span: @mutable Span, delta: u32)
requires span.end <= 1000
requires delta <= 1000
{
    span.start = span.start + delta; // start may now exceed end
    span.end = span.end + delta;     // valid again
}
```

With `{ start: 2, end: 5 }` and `delta = 10`, the span briefly holds
`{ start: 12, end: 5 }`. Because `shift` holds exclusive access and restores
`start <= end` before returning, the compiler accepts it. For small values, you
can avoid a window altogether by constructing and returning a new `Span`.

## Close the window before handing the value on

```omega
machine width(span: @Span) -> u32 {
    span.end - span.start
}

machine unfinished_shift(span: @mutable Span, delta: u32)
requires span.end <= 1000
requires delta <= 1000
{
    span.start = span.start + delta;
    let width_now: u32 = width(span); // Rejected: span may be invalid here.
    span.end = span.end + delta;
}
```

`width` assumes a valid `Span`, so calling it while the window is open fails.
Move `width(span)` after the second write.

## Split a repair across helpers

A type's own `requires` must hold whenever another machine receives it—you
cannot pass a broken `Span` to a helper, even one meant to fix it. That gives a
simple design rule:

- Put a property in the type's `requires` if every helper can assume it.
- Put it in a [domain](chapter_8_domains.md) if helpers need to handle the value
  while the property is false.

```omega
data Pair { low: u32; high: u32; }
domain Pair::Ordered requires self.low <= self.high;

machine reset(pair: @mutable Pair, value: u32)
ensures pair in Pair::Ordered
{
    pair.low = value;
    transition { _ -> finish(pair, value) }

    machine finish(pair: @mutable Pair, value: u32)
    requires pair.low == value
    ensures pair in Pair::Ordered
    {
        pair.high = value;
    }
}
```

`finish` takes a plain `Pair` and proves `Ordered`. A caller holding a
`Pair in Pair::Ordered` lends `@mutable pair as -Pair::Ordered` and gets it back
ordered.

## Rules while a window is open

- **Each write must still be safe.** A window suspends only the type's
  invariant, not overflow or bounds checks.
- **Unrelated calls are fine.** Calling a helper that cannot read or alias the
  broken value works; any call that sees it is rejected.
- **Every exit must close the window.** That includes error returns, so do
  fallible work before the first coupled write
  ([Chapter 16](chapter_16_errors_traps_failure.md)).

## Where next

[Chapter 12](chapter_12_dependent_types.md) covers fields whose validity depends
on other fields. Complete rules live in
[invariant windows](../spec/language/dependent_values.md#invariant-windows) and
[contract-based repair](../spec/language/dependent_values.md#contract-based-repair).
