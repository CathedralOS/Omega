# Named domain casts

Ratified 2026-11-09. Previously, a value could gain or lose a domain silently:
an annotated `let` attached one to a literal, predicate-only domains vanished
wherever a plain type was expected, and a proved `requires value in Domain` could change
what `+` meant. Readers could not tell from a line what domains a value
carried. Now, a declared type gains or loses a domain only through a cast that
names every domain the value carries: `value as =Keep -Remove +Add`.

```omega
let trip: i32 in Km & Positive = 5 as +Km +Positive;
let length: i32 in Km = trip as =Km -Positive;
let plain: i32 = trip as -Km -Positive;
```

Normative rules live in [domain casts](../../spec/language/domains.md#domain-casts),
with related rules in [semantic roles and operators](../../spec/language/domains.md#semantic-roles-and-operators),
[policy domains](../../spec/language/numeric_values.md#policy-domains),
[operator declarations](../../spec/language/expressions.md#operator-declarations),
and [contract-based repair](../../spec/language/dependent_values.md#contract-based-repair).

## Why

The old rules varied by domain kind: predicate-only domains dropped silently,
semantic and routed domains required an explicit `as` to a bare type, and plain
tag domains attached via type annotations. Readers had to remember each
domain's kind just to know what a line did, and adding a predicate silently
changed which conversions needed casts. One uniform rule removes that mental
lookup.

Each cast names the entire domain set, not just the delta. Listing only
removals hid what survived; restating the target type hid what was dropped.
With `=`, `-`, and `+`, every cast shows both—and adding a domain to a
declaration later turns every outdated cast into a compile error.

## Decisions

1. A declared type gains or loses a domain only via a cast naming it. Proved
   facts never attach, remove, or select domains; nothing weakens implicitly,
   including predicate-only domains.
2. Domain-only casts account for every attached domain: `=Domain` keeps, `-Domain`
   removes, `+Domain` adds. Parents, alias expansions, and compiler-owned domains
   all count. Entries apply simultaneously in any order; any mismatch rejects.
   "Carries" means attached to the static type, not merely provable.
3. `+Domain` enforces `Domain`'s establishment rules (proving predicates, checking
   routes). `-Domain` drops no facts and never widens access; owned claims, cleanup
   rules, and access policies cannot be cast away.
4. A carrier cast accepts only an unqualified operand and may only add domains:
   `near as -Metres as i64 +Metres`. `near as i64`, `near as i64 =Metres`, and
   `near as i64 -Metres +Metres` all reject.
5. Whole-type targets `value as BaseType in Domain` and `value as BaseType::Domain` are retired.
6. Child domains travel with all ancestors, each named in the cast, producing
   an ancestor-complete set. Naming an alias names its expansion.
7. Literals gain domains only via casts. Expected types choose carriers and
   never insert casts at `let`, arguments, fields, returns, or arms. Arms and
   joins must match exact domain sets.
8. Builtin operators and comparisons (including suffixed policy ops) accept
   only unqualified operands in code and contracts. Inside a domain's own
   `requires`, `self` has the plain carrier type.
9. Declared operators match only when parameter types equal the operands' exact
   qualified types. Domains' operators never compose; a domain may declare an
   operator mixing itself with a plain operand.
10. On a mutable reference, a cast may remove a domain exactly when the lender
    could re-add it. Ending the loan acts as an implicit `+Domain`, checked on the
    final contents under invariant-window rules.
11. Unbracketed `as` takes an optional carrier followed by the longest run of
    entries. Parsing does no name lookup, so arithmetic after a cast needs
    parentheses.
12. Open remains the default and `access` restricts. Result-domain overloads
    stay unchanged: expected types pick a declared machine without inserting a
    cast.

## What changes for source

- Literals going into qualified places need casts: `5 as +Km`.
- Silent drops of predicate-only domains need casts: `text as -Utf8`. A text
  search of `source/library` found ~250 machines taking `@[u8] in Path`,
  affecting callers passing plain bytes and bodies calling plain-byte helpers
  (count not re-verified here).
- Whole-type casts change syntax: `value as i32` on qualified `value` becomes
  `value as -Domain`, and changing a qualified value's carrier takes two casts.
- `value as u32 + 1` becomes `(value as u32) + 1`, since `+` and `-` after `as` start
  cast entries.
- Operators and comparisons on qualified operands need an exact-match
  declaration or a cast. Core declares policy-domain ops for two qualified
  operands and for one qualified plus one plain operand, so `counter + 1` still
  works, while `Km & Wrapping` matches neither.
- Indexing qualified collections or using qualified indices follows the same
  exact-match rule.
- Helpers editing governed storage must take the qualified type; unqualified
  write views of routed domains no longer exist.

## Implementation order

1. Parse cast entries after `as` in both parsers; reject retired whole-type
   targets with a diagnostic showing the replacement.
2. Check domain accounting against the normalized attached set; route `+` to
   establishment checks and `-` to access, ownership, and cleanup checks.
3. Remove implicit predicate weakening and implicit attachment at `let`,
   assignment, argument, field, return, arm, and join sites.
4. Restrict builtin ops to unqualified operands, enforce exact matching on
   declared ops, and add core's policy-domain operand shapes.
5. Allow `-Domain` on mutable references when the lender can re-add `Domain`, checking
   each removed domain again when the loan ends as an invariant-window debt.
6. Migrate `source/library`, then `samples` and `tests/fixtures`. `source/psi`
   is off the product path and can follow last.

The non-reference build used during design (`eb37f41`, stable toolchain)
silently attached and dropped plain tag domains, silently dropped predicate
domains, and already required `as` to drop operator-owning domains. Existing
programs therefore start rejecting in steps 3 and 4.

## Fixtures and acceptance

One pass/fail pair per behavior, within the six-file limit per change:

- Accounting: `=`, `-`, and `+` on a two-domain value pass; omitting an
  attached domain, `+` on a present domain, or `-` on an absent domain rejects
  and names it.
- Literals: `5 as +Km` passes; bare literals in annotated `let`, arguments, and
  field initializers reject.
- Carrier: remove, convert, add passes; a carrier cast on a qualified value
  rejects.
- Ancestors: keeping parent while dropping child passes; keeping child while
  dropping parent rejects.
- Operators: builtin comparisons on qualified operands reject; the same
  comparison declared by the domain against a plain operand passes.
- Mutable views: removing a tag or predicate via `@mutable` passes when a
  callee postcondition or later write re-proves it; unrepaired predicates fail
  at the next use; removing a routed domain fails outside authorized routes.

Acceptance: these pass native and Psi checks, existing weakening fixtures still
reject, and no whole-type cast targets remain in `source/library`, `samples`,
or `tests/fixtures`.

The later [slice element cast decision](../../spec/language/domains.md#slice-element-domain-casts)
handles removal on borrowed slices: `samples as [-Km]` lends `@[f32 in Km]` as
`@[f32]`.

## Left open

- Shorthand for forwarding every comparison to a domain's carrier instead of
  declaring each operator separately.
- Which qualified operand shapes core should declare for indexing.
- Terminal Psi representation for casts that both remove and add (today's
  qualification-change edges only add or only erase).
- Whether generic operator declarations can quantify over a domain set (today
  each exact set needs its own declaration).
