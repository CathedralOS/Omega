# Numeric values and bounds

Numeric bounds are propositions proved from data-level `requires`, callable
contracts, named domains, and ordinary control-flow facts. Scalar carriers do
not take separate bracketed range annotations. Fields and case payloads get
their interval bounds from their owning `requires`, parameters from `requires`,
results from `ensures`, and locals from live flow facts. Explicit nominal
qualification follows [domains](domains.md#declaration-and-membership);
internal interval analysis adds no new source type form.

## Library numeric helpers

[Fixed-width SIMD values](simd.md) apply integer operations independently to
each lane of a fixed-size vector.

`min`, `max`, `abs`, `clamp`, and `sqrt` are ordinary bundled-library machines,
not language keywords or compiler-known source builtins. They live in `core`'s
math surface (`source/library/core/math/math.omg`), which holds foundational
language-facing helpers; `system` holds only execution-environment adapters.
They resolve through normal imports and declaration identity and publish their
types, preconditions, and postconditions as ordinary contracts. A missing
library declaration fails name resolution rather than falling back to compiler
recognition.

The checker derives result bounds and mathematical meaning from those contracts
and checked bodies, never from name-specific proof rules or source-call
expansions. `core` must spell out signed-minimum `abs`, inverted clamp bounds,
floating NaNs and signed zeros, and square-root domain and rounding behavior in
its contracts. Existing implementations never define unspecified behavior —
`abs(value)` is not universally `max(value, 0 - value)`.

Ordinary numeric operators and their admitted target realizations remain
available for library code. An optimization may lower a checked operation to a
hardware instruction, but that never makes these five names intrinsic or
bypasses the ordinary call path. There is no reserved-name, qualified-name, or
implicit-import fallback for these helpers, and placing them in `core` never
allows `core` to depend on `system`.

## Core integer and float APIs

Carrier queries and floating representation utilities live in the ordinary core
modules `{omega}/language/core/numeric/integer.omg` and
`{omega}/language/core/float/float.omg`, not a catch-all limits module or an
auto-imported primitive namespace. Importing both with their default aliases
provides `|integer|::max::<u32>()` and `|float|::max::<f32>()`. These
zero-argument carrier queries are separate from two-argument comparison helpers
like `max(left, right)` above.

These APIs are ordinary checked library machines that compute answers from
authoritative semantic carrier/format metadata or exact type-equality
refinement. The compiler supplies general refinement, evaluation,
representation, and contract checking — it never recognizes these API names,
substitutes unproved facts, or searches for implicit providers. Physical layout
size is not semantic integer width. Spellings like `u32::MAX` and
`i32::Maximum` are not aliases, keywords, or a supported primitive-member
lookup path.

Extrema and width queries accept admitted unqualified fixed integer carriers of
every positive static width, and format queries accept the permanent
`f32`/`f64` formats; unsupported types reject. They neither compute the maximum
of an arbitrary domain, mint qualifications, nor assign extrema to unbounded
integers. Carrier-family classification below is a separate total query, not an
extrema query or a compiler-recognized name per width.

Ordinary checked declarations in `{omega}/language/core/numeric/integer.omg`
provide the integer query surface, including exact carrier refinement and
static evaluation, and `{omega}/language/core/float/float.omg` provides the
floating query and representation surface below.

### Integer carrier queries

| Core call | Result | Meaning |
| --- | --- | --- |
| `\|integer\|::min::<Carrier>()` | `Carrier` | Least representable carrier value; zero for unsigned integers. |
| `\|integer\|::max::<Carrier>()` | `Carrier` | Greatest representable carrier value. |
| `\|integer\|::width_bits::<Carrier>()` | `u64` | Semantic fixed integer width, not stored field width or an ABI register size. |
| `\|integer\|::is_signed::<Carrier>()` | `bool8` | Whether the carrier has signed integer meaning. |

For width `WIDTH`, unsigned bounds run from `0` through `2^WIDTH - 1`, and signed
bounds run from `-2^(WIDTH - 1)` through `2^(WIDTH - 1) - 1`. Arithmetic policy never
changes these carrier bounds, and a constrained or routed type does not inherit
a constructor just because its carrier has those endpoints.

### Floating values and format queries

`|float|::min::<Format>()` and `|float|::max::<Format>()` return the least and greatest
finite values of `Format`, never infinities (`min` is the most-negative finite
value, not the smallest positive value). The value queries below return `Format`:

| Core call | `f32` value or exact representation |
| --- | --- |
| `\|float\|::min::<Format>()` | Finite endpoint with bits `0xFF7F_FFFF`. |
| `\|float\|::max::<Format>()` | Finite endpoint with bits `0x7F7F_FFFF`. |
| `\|float\|::min_positive_normal::<Format>()` | `2^-126`, bits `0x0080_0000`. |
| `\|float\|::min_positive_subnormal::<Format>()` | `2^-149`, bits `0x0000_0001`. |
| `\|float\|::max_subnormal::<Format>()` | `2^-126 - 2^-149`, bits `0x007F_FFFF`. |
| `\|float\|::epsilon::<Format>()` | Gap from `1` to its next greater representable value: `2^-23`, bits `0x3400_0000`. Not a universal comparison tolerance. |
| `\|float\|::infinity::<Format>()` | Positive infinity, bits `0x7F80_0000`. |
| `\|float\|::negative_infinity::<Format>()` | Negative infinity, bits `0xFF80_0000`. |
| `\|float\|::quiet_nan::<Format>()` | One canonical positive quiet NaN: `f32` bits `0x7FC0_0000`, `f64` bits `0x7FF8_0000_0000_0000`. |

Format properties are library queries with the exact values below. Counts and
magnitudes return `u64`; the three signed exponent queries return `i64`.

| Query in `float` | `f32` | `f64` |
| --- | --- | --- |
| `radix::<Format>()` | 2 | 2 |
| `precision_bits::<Format>()` | 24 | 53 |
| `fraction_bits::<Format>()` | 23 | 52 |
| `exponent_bits::<Format>()` | 8 | 11 |
| `min_normal_exponent::<Format>()` | -126 | -1022 |
| `max_normal_exponent::<Format>()` | 127 | 1023 |
| `min_subnormal_exponent::<Format>()` | -149 | -1074 |
| `decimal_digits::<Format>()` | 6 | 15 |
| `roundtrip_decimal_digits::<Format>()` | 9 | 17 |

Precision includes the implicit leading bit. `decimal_digits` gives guaranteed
significant decimal digits for in-range decimal -> Format -> decimal round trips;
`roundtrip_decimal_digits` suffices for finite Format -> decimal -> Format round trips
under correctly rounded conversion. Neither promises a specific formatting
algorithm or NaN payload encoding.

### Floating representation and classification

Value-level bit wrappers use ordinary typed overloads:
`|float|::to_bits(f32) -> u32`, `|float|::to_bits(f64) -> u64`,
`|float|::from_bits(u32) -> f32`, and `|float|::from_bits(u64) -> f64`. They
preserve exact representation bits — including signed zeros, NaN sign, payload,
and quiet/signaling state — without numeric conversion, quieting,
canonicalization, or establishing qualifications. They wrap
[representation views](../layouts/recasts.md) and scalar reads rather than
acting as an unchecked transmute or a general owned-aggregate cast primitive.

`|float|::classify::<Format>(value)` returns an ordinary library sum with `Zero`,
`Subnormal`, `Normal`, `Infinity`, and `NaN` cases. Every case keeps the sign,
and `NaN` also keeps its `Quiet` or `Signaling` kind and unsigned payload
(excluding the quiet bit), using `u32` for `f32` and `u64` for `f64`.
`|float|::is_nan::<Format>(value)`, `|float|::is_signaling_nan::<Format>(value)`,
`|float|::is_finite::<Format>(value)`, and `|float|::sign::<Format>(value)` inspect
representation bits directly without arithmetic that could quiet a signaling
NaN. Sign and kind are ordinary library cases, not keywords or primitive types.

Parameterized constructors `|float|::quiet_nan::<Format>(sign, payload)` and
`|float|::signaling_nan::<Format>(sign, payload)` assemble exact bits using the
payload carriers above. Only the low 22 bits for `f32` or 51 bits for `f64` may
be set, and signaling payloads must be nonzero so the result is not infinity.
Callers prove those preconditions or use a failure-returning adapter;
constructors never silently truncate. These are library conveniences rather
than compiler mechanisms or selectable policies; exact bit composition and its
validity and access obligations are foundational.

`|float|::quiet::<Format>(value)` sets a signaling NaN's quiet bit while preserving
sign and payload, leaving all other values unchanged.
`|float|::canonicalize_nan::<Format>(value)` replaces any NaN with the canonical
encoding above and preserves all non-NaN bits. Both are explicit library calls;
ordinary transport and bit wrappers never insert them automatically.

Exact bit construction, classification, and transport do not strengthen
arithmetic NaN guarantees. Arithmetic may still return any representation its
contract allows, and proof-only `FloatMeaning` still erases NaN payload and
sign. Observing bits of a computed possibly-NaN value at compile time still
requires non-NaN proof, explicit canonicalization, or exact-bit refinement — a
wrapper cannot launder that into cross-target reproducibility. Hardware
exceptions stay masked; signaling-state APIs neither promise hardware traps nor
replace Omega's result-based `Trapping` policy.

## Width-indexed Booleans

A Boolean has two logical values, `false` and `true`. Bare `bool` is a concrete,
width-independent computational type. It is unsized. Use it for truth in
mathematical definitions, machine parameters and results, local computations
and generic applications that do not require a sized type. Omitting the width
never requests inference, a default width or a zero-bit representation.

Sized Boolean types are `boolN`, where N is a positive decimal bit width,
or `bool<WIDTH>` for a static width expression. Use the same width grammar, positivity obligation,
substitution and canonical width identity as [width-indexed integers](#width-indexed-integers).
Thus `bool8` and `bool<8>` are the same type. `bool`, `bool1`, `bool8` and
`u8` are four distinct types. No Boolean is an integer.

A truth literal, built-in comparison or logical result takes its carrier from
the expected Boolean type, including a parameter, field, local or result.
A guard or proposition needs only truth. Neither bare `bool` nor a default
width breaks an overload tie or supplies a missing type annotation. The
width of a comparison's result does not select or convert its operands.
An authored operator's signature still fixes its result type.
Existing typed values retain their carrier identity; truth in a guard does
not make different-width storage interchangeable.

```omega
machine greater(left: u32, right: u32) -> bool {
    left > right
}

machine stored_result(left: u32, right: u32) -> bool8 {
    greater(left, right) as bool8
}

machine below<const Width: u64>(value: u32, limit: u32) -> bool<Width>
    requires Width > 0
{
    value < limit
}
```

### Boolean conversions and storage

An explicit `as bool` or `as bool<WIDTH>` (including `as bool1` and
`as bool8`) converts between Boolean carriers by truth, with no range
obligation. Check the destination width and any additional domain or
qualification requirements. A typed value keeps its carrier until converted.
The conversion gives no integer cast, byte-copy guarantee or permission to
materialize proof-only evidence.

Reading a sized Boolean tests its N value bits: zero means false and **any
nonzero value means true**. Padding is not a value bit. Assigning a
Boolean value writes zero for false and one for true in those bits.
Reading is not a write-back. A raw representation copy is not a Boolean
assignment. For example, a `bool8` read from the byte `0x80` yields true;
assigning that truth to another `bool8` writes `0x01` and leaves the original
byte alone. Compare Boolean values by truth, not by raw encoding.
This rule neither makes integers conditions nor permits skipping a
boundary's additional representation or domain checks.

An implementation may choose an internal realization for a local `bool`
or an internal call carrying one. This choice supplies no observable layout.
Reject `bool` wherever a sized type or storage contract is required, including
stored record fields and array elements, foreign ABI parameters and results,
raw representation views and recasts, `size_of::<bool>()` and
`align_of::<bool>()`. Diagnose the use requiring layout and suggest an
explicit width. A generic declaration that stores its parameter must enforce
that requirement on substitution.

Psi preserves the distinction between bare and sized carriers and the
selected width wherever typed storage or calls observe it. In proofs, the
[two-element interpretation](../proofs/inductive_profile.md#primitive-rules)
maps false to zero and true to one for every Boolean carrier. Truth equality
does not imply equality of stored bytes or interchangeability of source types.

Width is observable in type identity, reflection and layout contracts.
The [selected layout](../layouts/plans.md#derived-consumers) determines
storage, alignment, packing and array stride. An optimizer may choose any
internal representation that preserves those observations, including
the specified writes, access units and foreign calling contracts.

## Width-indexed integers

`u<WIDTH>` and `i<WIDTH>` are unsigned and signed computational integer carriers whose
width is a positive proof-static `u64`. Decimal spellings such as `u13`, `i257`,
and the standard fixed-width names are exact abbreviations — `u32` and `u<32>`
are the exact same type, not convertible wrappers. Bare `u` and `i` keep their
unbounded meaning; omitting the width never requests inference. Zero widths and
runtime widths reject. One-bit carriers are valid: `u1` holds 0 and 1; `i1`
holds -1 and 0; neither is a Boolean. These spellings name types only, so a value
binding such as a local `i1` may share the name under
[builtin type names](modules.md#builtin-type-names).

Unsigned values satisfy `0 <= value < 2^WIDTH` and signed values satisfy
`-2^(WIDTH - 1) <= value < 2^(WIDTH - 1)`, with `WIDTH`-bit two's-complement semantics for word
operations. Width defines numeric meaning independently of target registers or
storage layout. Generic formation proves positivity from the declaration's
static requirements. Signedness and normalized width determine carrier identity
under ordinary [index rules](generics.md#applications-and-specialization),
without merging unrelated nominal carriers.

Literal suffixes accept concrete widths including `17u13`. Symbolic widths use
an expected `u<WIDTH>`/`i<WIDTH>` type or an explicit exact conversion. Literal
formation, anonymous arithmetic landing, and qualification keep their normal
rules. Narrow widths get no exceptions: generic code admitting `i1` cannot
assume positive 1 fits in the carrier.

All fixed-integer operations run at semantic width `WIDTH` rather than a convenient
machine register width. Exact stays the default, alongside Wrapping,
Saturating, and Trapping operators. Every intermediate checks its own contract;
a wider result type never widens operands retroactively. Wrapping arithmetic
reduces modulo `2^WIDTH`, and wrapping shift counts reduce by Euclidean modulo `WIDTH`
even for non-power-of-two widths (hardware register masking is not equivalent).
Unsigned right shifts zero-fill, signed right shifts sign-extend, and bitwise
operations act on exactly `WIDTH` semantic bits, never padding. Zero-divisor, signed
`MIN / -1`, remainder, and shift-count rules apply unchanged, including at
`WIDTH = 1`.

Comparisons compare exact mathematical values across integer carriers, while
arithmetic still demands one common typed carrier. Exact numeric conversion
preserves value and proves destination fit (including signedness changes); it
never reinterprets bits. Explicit wrapping, saturating, and trapping
conversions keep their contracts. Conversion and query libraries generalize
over widths instead of listing handwritten width-pair tables. `embed` preserves
the exact source value and range.

### Storage and realization

Width-indexed integers are ordinary fixed-size values. Home storage takes
target-selected size and alignment and may span multiple words without implicit
heap allocation when `WIDTH` exceeds a register. Width `WIDTH` never guarantees tightly
packed array elements or `size_of` equal to a rounded byte count. Extra
physical bits are padding with no guaranteed zero- or sign-extension, and they
never affect numeric equality, arithmetic, or value-based hashing. Byte
observation and serialization require their own layout/encoding contracts;
matching storage sizes alone never permit a recast or a reference to a packed
field.

Full integer support covers runtime parameters, results, locals, records,
arrays, copies, comparisons, arithmetic, bit operations, and numeric
conversions for every width within implementation resource limits. Lacking a
single hardware instruction is never a semantic limit: implementations use
multiword lowering or software helpers. Result storage, scratch space, and
helper calls count under normal resource and stack budgets; helpers cannot hide
heap allocation, undeclared failures, or effects. Foreign ABI placement and
atomic access separately require supported, validated realizations rather than
following from integer formation.

Check bounds and realization limits before allocating huge endpoints, masks,
limb arrays, or layout products — fitting in `u64` does not promise unlimited
compile or storage resources. Resource limits must be diagnosed explicitly and
must never truncate the width or alter semantics. Checker, proof evidence records, Psi
execution, and native lowering must keep the exact width and values even beyond
host scalar limits, and published encodings must preserve them losslessly.

### Integer carrier families

Ordinary checked machines in `{omega}/language/core/numeric/integer.omg`
provide these total type queries taking a type argument and returning `bool8`:

| Query | Accepted computational carriers |
| --- | --- |
| `is_integer::<Carrier>()` | Every `i<WIDTH>`, `u<WIDTH>`, unbounded `i` and `u`. |
| `is_signed_integer::<Carrier>()` | Every `i<WIDTH>` and unbounded `i`. |
| `is_unsigned_integer::<Carrier>()` | Every `u<WIDTH>` and unbounded `u`. |
| `is_fixed_width_integer::<Carrier>()` | Every `i<WIDTH>` and `u<WIDTH>`, not unbounded `i`/`u`. |

Every other carrier returns false, including bare and sized Booleans, addresses, floats, and
proof-only `Int`/`Nat`. Transparent aliases keep their underlying carrier's
classification, while unrelated nominal types backed by an integer do not
become integers. Classifying a qualified carrier never strips its domains,
access, custody, or operation-selection obligations.

These queries read authoritative semantic type metadata and check through
ordinary refinement machinery — never function-name recognition, implicit
implementation search, or per-width trait implementations. A function returning
true grants no carrier fact unless its checked contract proves it.
`is_signed::<Carrier>()` stays the fixed-carrier property query rather than becoming
a total type classifier.

Carrier-family facts can constrain generic machines and domains, exposing only
operations common to the admitted carriers with their normal preconditions and
explicit operation selections. The checker verifies symbolic families directly
without enumerating widths. Fixed-width operations and width/extrema queries
require a fixed-width premise; an integer-family premise alone neither enables
word operations on unbounded integers nor supplies a finite maximum. Domain
application checks carrier eligibility before forming the value predicate,
under [generic carrier constraints](generics.md#integer-carrier-constraints).

## Unbounded computational integers

`i` holds any signed integer and `u` holds any nonnegative integer, with
literals like `7i` and `7u`. They are concrete types — not anonymous numbers,
inferred finite widths, or placeholders for an unchosen layout — and their
domains and operations never change with realization. An expected `i32` cannot
reinterpret `7i` as an `i32` literal.

| Operation | `i` | `u` |
| --- | --- | --- |
| `+`, `*` | Exact integer result, without numerical overflow. | Exact nonnegative integer result, without upper overflow. |
| `-` | Exact signed difference. | Requires right <= left. |
| `/` | Integer quotient, truncating toward zero. | Nonnegative integer quotient. |
| `%` | Remainder corresponding to that quotient. | Corresponding nonnegative remainder. |
| Division or remainder by zero | Must be excluded before formation. | Must be excluded before formation. |

Unary negation on `i` yields the exact signed negation. On `u`, negation must
prove the result stays nonnegative; convert to `i` first for a negative result.
A cast after an invalid subtraction or negation cannot fix it.

Computational arithmetic requires matching typed carriers on both sides, while
an anonymous operand can land in the other side's carrier: `7i + 2` has type
`i`, whereas `7i + 2u` and `7i32 + 2i` require an explicit carrier choice.
Non-integral anonymous operands cannot land in `i` or `u`. There is no
automatic widening or signed/unsigned promotion.

### Computational conversions

`as i` and `as u` are exact, value-preserving conversions. Any computational
integer converts to `i`; converting to `u` requires proving nonnegativity.
Converting from `i` or `u` to a bounded carrier proves destination range and
ordinary validity. None of these conversions round, truncate, wrap, or
saturate, and source qualifications and authority obey ordinary
[cast rules](domains.md#domain-casts).

Converting a bounded integer to `i` or `u` removes its finite bound without
turning integer arithmetic into rational arithmetic. `embed` instead projects a
computational integer into mathematical `Int` (carrying nonnegativity facts for
unsigned inputs), preserving the already-computed value without altering later
operator tokens. Bounded integers embed directly without going through `i` or
`u`. There is no general mathematical-to-computational conversion: a cast cannot
manufacture executable computation from an arbitrary mathematical value.

### Realization and word operations

Static evaluation and specifications share the same exact numeric meaning.
Executable uses additionally require an admitted realization with its resource,
effect, failure, custody, and calling contracts. An implementation may back a
computation with fixed storage only after proving correctness for all admitted
inputs — never by silently narrowing `i` or `u`, wrapping, or approximating with
floats. Resource exhaustion reports the applicable bounded-evaluation outcome
rather than changing numeric type or meaning.

`i` and `u` have no wrap modulus, finite maximum, or backend-selected width.
Fixed-width rotations, leading-zero counts, complement, shifts, and policy
operators do not apply to them; unbounded bitwise and shift operations need
separate contracts. Arbitrary finite widths like `i200` follow
[width-indexed integers](#width-indexed-integers), never layouts that redefine
`i`.

## Mathematical division

Mathematical `/` on `Nat`, `Int`, and `Rat` performs exact rational division
and always returns `Rat`, even when the quotient happens to be an integer.
Mathematical integer operands enter through checked exact inclusion into
rational arithmetic, and anonymous operands contribute their exact rational
value directly instead of landing in `Int` or `Nat` first. The divisor must be
proved nonzero before formation, even when symbolic.

Thus `embed(7u32) / 2` equals rational `7/2`, `embed(6u32) / 2` equals rational
`3` (still typed `Rat`), and `embed(7u32) / 0.5` equals rational `14`. Neither
an expected integer type nor a proof context turns mathematical `/` into
truncation, and computational-to-mathematical crossings stay explicit via
`embed`.

This rule governs `/` alone, not a general promotion system. Other mathematical
operators, parameters, fields, generic arguments, and branch joins follow their
declared signatures; unsupported combinations reject without inventing
inclusions or retrying another arithmetic meaning. A typed `Rat` keeps its type
through folding and requires explicit exact narrowing before any integer-only
use, even when known integral (proving integrality, plus nonnegativity for
`Nat`).

The rational interface provides one source-visible `Rat` type with exact
semantics, checked integer inclusions, and stable result types. There is no
compiler-fiat normalization of a library representation, no implicit runtime
rational materialization, and no unchecked bridge to `IntPair`.

## Literal landing and destinations

A suffixed integer or float literal keeps its chosen carrier or format across
storage, call arguments, terminal transfers, and returns; incompatible
destinations reject instead of erasing the suffix. Anonymous numeric arguments
land at the explicit parameter they fill, unaffected by any implicit receiver.
Anonymous arithmetic keeps exact rational intermediates until a destination
checks the completed value.

A [local annotation](ownership.md#local-type-annotations) supplies a numeric
initializer's destination: both `let count: u8 = 5;` and
`let count: u8 = 5u8;` are valid, while `let count = 5u8;` is missing its type.
A named constant can take its carrier from a typed initializer like
`const limit = 5u8;`, whereas an anonymous initializer like
`const limit = 2 + 3;` requires an explicit type annotation. Later uses never
choose a declaration's type.

Landing picks a carrier, never a domain. Cast literals for qualified
destinations like any other value — such as `5 as +Km` — under
[literals and expected types](domains.md#literals-and-expected-types).

Decimal literals and wholly anonymous arithmetic represent exact rationals, so
anonymous integer-literal division is rational division rather than truncation:
the destination checks or rounds the finished value without changing
intermediate operations. Float landing rounds once to the chosen format;
computational integer landing requires an integral result, destination range
when bounded, and explicit `as` if any intermediate was fractional;
mathematical integer landing requires final integrality (and nonnegativity for
`Nat`) without that acknowledgment. An already-typed operand applies its
operator's rules: computational arithmetic lands an anonymous peer in its
carrier, whereas mathematical `/` takes its exact rational value. None of this
introduces runtime rational arithmetic.

Landed `f32` and `f64` values never implicitly change format at scalar
destinations. Named values, fields, indexes, call results, and cast outputs
keep their types, and binary results take the selected operator's return type
rather than guessing from operands. Explicit casts remain conversion
boundaries.

Builtin remainder requires integer operand meaning before folding or
destination checking. A wholly anonymous expression never gets that meaning
from its destination, even when an intermediate division is fractional; range
bounds and contract expressions follow the same rule. Declared operators and
proof-level mathematical terms keep their own rules.

Landing picks a semantic type once, independently of layout. A suffix lands its
literal immediately; a contract comparison gets its destination from a typed
operand or the callable's declared result, never a verifier guess. Parentheses,
constant folding, and compile-time evaluation never shift the landing boundary,
ordinary machine parameters stay landing boundaries during semantic evaluation,
and folding never turns a landed value anonymous again.

An evaluator may represent internal exact rationals as reduced fractions with
unbounded numerator, positive denominator, and zero as `0/1`, without fixing
the source-visible `Rat` layout or needing nested/runtime rational carriers.
Anonymous division by zero has no numeric value anywhere (including proofs and
comparisons), and no destination policy — Saturating, Wrapping, or Trapping —
can invent one, truncate an anonymous fraction, or rescue an out-of-range
initial value.

### Fractional-intermediate diagnostics

Landing a fractional final value into an integer rejects with the exact value
and destination type, explaining that typing a computational integer operand
requests integer division while typing only the destination does not.

An anonymous calculation containing a fractional intermediate rejects at an
implicit computational integer landing (including `i` and `u`) even when the
final value is an in-range integer. The diagnostic names the fractional origin,
exact final value, and integer destination, suggesting `as` around the full
anonymous expression for exact math followed by integer landing, or typing an
operand for integer arithmetic. A destination annotation alone never
acknowledges the fractional intermediate.

Mathematical `Int` and `Nat` destinations accept any anonymous expression whose
final exact value is integral (and nonnegative for `Nat`), with no
acknowledgment needed for fractional intermediates. This depends on the
destination type wherever mathematical terms appear, not on `ensures`. Typed
rationals still require explicit exact narrowing.

Applying `as Target` (for a computational integer `Target`) to an anonymous expression
explicitly lands its full operand: the compiler evaluates that operand with
exact rational math, then checks final integrality, range, and target predicate
and authority obligations. Fractional intermediates inside that operand are
acknowledged without truncating or retroactively typing them, and the cast
cannot repair division by zero, a fractional final value, or overflow. Carrier
casts that also add domains, such as `as u32 +Small`, obey the same rule.

```omega
let implicit: u32 = (5 / 2) * 2;          // Reject: explicit landing required.
let exact: u32 = ((5 / 2) * 2) as u32;    // 5.
let truncated: u32 = (5u32 / 2) * 2;      // 4: typed integer division.
let fractional: u32 = (5 / 2) as u32;    // Reject: 5/2 is not integral.
let overflow: u8 = (256 / 2 * 2) as u8;  // Reject: 256 is out of range.
```

Acknowledgment applies only to the cast's direct operand. Because `as` binds
tighter than multiplication, `(5 / 2) * 2 as u32` casts only `2`, forcing
`5/2` to land as `u32` and rejecting; parenthesize the whole anonymous
expression instead. An outer cast neither bypasses earlier landing boundaries
at machine arguments or typed operators nor turns typed values anonymous again.

What triggers the rule at computational landing is an actual fractional
intermediate, not comparison with hypothetical truncating evaluation.
Simplification keeps its source origin so algebraic cancellation never erases
the requirement. Decimal spelling gives no exemption (`5` and `5.0` are the
same number). Typed integer division and float landing do not trigger it, and
exact carrier coercions keep their rules. This is a hard admission error with
no warning-suppression escape. Once accepted, the result is an ordinary typed
integer: fractional history never becomes part of integer identity or later
arithmetic.

## Arithmetic and comparisons

An operation's meaning comes from its resolved declaration, operand carriers,
and arithmetic policy — matching an operator token alone never licenses builtin
arithmetic or order laws. A negated guard keeps the original operator selection
before deriving consequences, since integer order complements do not hold for
IEEE floats. Early const-argument normalization keeps unresolved operator
applications intact instead of folding them as builtins, without promising
later const evaluation.

Every Exact operation must prove its own representability in its carrier,
including unsigned values outside a signed analysis range. Neither a safe final
result, mathematical substitution, nor an unknown analysis bound excuses an
unsafe intermediate. Wrapping loop updates need an independent no-wrap proof
before inferring monotonicity; a proposed descent cannot prove its own premise.
Runtime signed remainder is not mathematical Euclidean modulo.

There is no implicit widening: Exact arithmetic in `u8` must fit `u8`, and
widening requires an explicit exact conversion. Each node applies its own
policy at its declared width before its parent sees the result — Wrapping
reduces there, Saturating clamps there, and Trapping traps there. A proved
overflow inside an already-landed Trapping operation remains a runtime trap,
not an Exact compile error, while demanded compile-time evaluation separately
checks [invocation admission](evaluation.md#invocation-admission).

Adding or removing a policy domain uses a
[domain cast](domains.md#domain-casts) and affects future operations without
changing existing payloads. A bare binding cannot accept a Wrapping value
without `as -Wrapping`, after which Exact operations act on the actual stored
value rather than a mathematical pre-wrap value. A machine naming no policy
publishes Exact; caller-selectable policies must appear in the contract.
Omitting a policy never picks a weaker
one, and incompatible policies never mix implicitly. A
[policy operator](#policy-operators) selects a policy for one operation and
leaves operands and result unqualified. Having Exact as the default for plain
operations does not confine plain values to Exact: a
[declared mixed policy-domain overload](#policy-domains) can accept a plain
operand without converting or qualifying it.

### Integer equality and order

Builtin comparisons on computational integers — including `i` and `u` — compare
exact mathematical integer values. Operands may
differ in width, signedness, or both. `<`, `<=`, `>`, `>=`, `==`, and `!=` test
that exact relation and produce truth with no common carrier, implicit cast, or
cross-carrier representability requirement. Equality here compares values, not
types; for two operands of the same builtin integer type, proving `==` true and
proving typed identity imply each other under the
[equality bridge](../proofs/contracts.md#equality-bridges-and-comparison-facts).

Carrier ranges are target-independent: `u32` spans `0` through `2^32 - 1` and
`i32` spans `-2^31` through `2^31 - 1` on every target. Register width, bit
patterns, padding, sign/zero extension, and C-style promotion never govern
comparisons — a negative signed value stays negative when compared against an
unsigned value.

| Left operand | Right operand | `<` | `==` | `>` |
| --- | --- | --- | --- | --- |
| `-1` of type `i32` | `10` of type `u64` | true | false | false |
| `10` of type `i32` | `10` of type `u64` | false | true | false |
| `0` of type `i8` | `0` of type `u64` | false | true | false |
| `9223372036854775807` of type `i64` | `18446744073709551615` of type `u64` | true | false | false |

`<=`, `>=`, and `!=` obey the same exact integer order and equality. The
comparison itself is total for admitted integer operands, while forming each
operand still checks its own obligations. Typed operands keep their types and
anonymous operands follow normal literal landing. This adds no implicit
arithmetic widening or conversion at assignments, calls, or returns. Under the
[operand rule](domains.md#operands), it applies only to unqualified operands:
qualified operands resolve a declared comparison or cast first. It never
overrides a user/domain operator or permits mixed float, address, or Boolean
comparisons. Arithmetic policies govern how operands are computed, never
reinterpreting their resulting values during comparison, and computational
operands never implicitly embed for comparison with mathematical operands.

Contracts, constant evaluation, checked and Terminal interpretation,
optimization, and native execution all share this exact relation. Terminal
normalization and native lowering implement it directly without substituting
unsigned promotion or rejecting mismatched integer carriers. Operands evaluate
in ordinary order, once each, and source-independent verification keeps the
exact operand subjects, carriers, relation, and polarity.

For a signed index, `index < length` gives only an upper bound since negative
values also satisfy it when `length` is nonnegative; indexing separately needs
`0 <= index` under [collection bounds](#collection-bounds).

### Overflow policies

Exact, Wrapping, Saturating, and Trapping are distinct policies. Wrapping
reduces overflow modulo the carrier, Saturating clamps to carrier bounds, and
Trapping triggers the primitive's exact crash predicate. No overflow policy
invents a result for undefined inputs like division by zero. A type may carry
any number of value qualifications but at most one arithmetic policy. Qualified
operands resolve operators under
[exact operator matching](domains.md#semantic-roles-and-operators).

For Trapping, each executable operation owns its crash site
under the primitive's exact predicate. Terminal Psi represents it as one
`TrappingInteger` operation per primitive (add, subtract, multiply, divide,
remainder, shift left, shift right, conversion) that is its own `Trap` site,
recorded in the [observation profile](../terminal-psi/observations.md)'s
operation-crash group with the exact primitive denotation rather than a
fabricated edge. Trap predicates cover: result outside the
carrier, zero divisor, signed `MIN / -1` (including `MIN % -1`), shift count
below zero or at least the operand width, or unrepresentable conversion. Checking, verification,
interpretation, and lowering preserve exact denotation, cause, and
path-conditioned site.

### Policy operators

Code can choose a policy on one operation instead of on a binding's type. Each
integer arithmetic and shift operator has three suffixed forms while the bare
operator stays Exact:

- Wrapping: `+%`, `-%`, `*%`, `/%`, `%%`, `<<%`, `>>%`
- Saturating: `+|`, `-|`, `*|`, `/|`, `%|`, `<<|`, `>>|`
- Trapping: `+!`, `-!`, `*!`, `/!`, `%!`, `<<!`, `>>!`

```omega
let next: u64 = cursor +! width;   // traps when the sum leaves u64
let mixed: u32 = hash *% 31;       // reduces modulo 2^32
let raised: u8 = level +| step;    // clamps to the inclusive bounds 0 and 255
```

Each suffixed operator applies its policy's overflow,
[quotient/remainder](#integer-quotient-and-remainder), and
[shift-count](#shift-counts) rules at that node alone, unaffected by binding
qualifications: `left +% right` on two `u32` values means the same as `+` on two
`u32 in Wrapping` operands.

Both operands share the same fixed-integer carrier under Exact operand rules
(shifts keep their own count rule). At least one operand must already be
integer-typed so the other can land; wholly anonymous expressions reject
because they have no carrier. Under the [operand rule](domains.md#operands),
both operands must be unqualified — suffixed operators neither inspect nor
strip domains, so cast qualified operands first, as in
`(distance as -Km) +% step`. The result is the bare carrier with no policy
domain, so the next bare operation is Exact.

`%` and `|` forms handle overflow totally and add no crash site, but still
require a nonzero divisor, and `|` shifts still require the Exact count proof.

`!` forms are Trapping operations: each is its own `Trap` site under the
primitive's predicate (including zero divisor and out-of-range shift count) and
contributes that route to the machine's
[crash contract](effects.md#guarded-crashes). Path facts disproving the trap
predicate eliminate the route. On normal return, the result equals the exact
mathematical result of the unsuffixed primitive (with truncating integer
quotient rather than mathematical rational `/`; see
[proof correspondence](../proofs/contracts.md#total-arithmetic)), and that
equality becomes a live fact.

Suffixed forms are compiler-owned integer primitives: `machine` declarations
cannot bind them, floats have none, and there are no compound-assignment forms.
[Operator declarations](expressions.md#operator-declarations) define their
lexical rules.

#### Policy domains

Core declares `Wrapping`, `Saturating`, and `Trapping` as ordinary domains. To
use one from another file, import its module and qualify it through that alias
under [ordinary import rules](modules.md#foreign-attached-declaration-paths).
Bare domain names must resolve in scope; unresolved names reject even if they
match a core policy's spelling. Short names below stand for the core
declarations.

For every fixed integer carrier, core declares unsuffixed arithmetic
(`+`, `-`, `*`, `/`, `%`) for two qualified operands and for one qualified
operand with one plain operand of the same carrier in either order, so
`counter + 1` needs no cast. Each overload removes the domain, runs the
matching suffixed primitive, and re-applies the domain to its result. Core
declares comparisons for the same shapes, comparing stored values and returning
a Boolean result. `Trapping` arithmetic and shift overloads publish `crashes? Trap`,
whereas comparisons and bitwise operators have no crash routes.

The plain operand can be any expression — literal, local, parameter, field, or
call result. For addition on fixed carrier `Carrier`, each policy domain `Policy` provides
`(Carrier in Policy, Carrier in Policy)`, `(Carrier in Policy, Carrier)`, and `(Carrier, Carrier in Policy)`, all returning `Carrier in Policy`,
while plain-plus-plain stays Exact returning `Carrier`. Mixed comparisons return
truth over stored values.

Core also declares fixed-width integer bitwise operators for these shapes (`Policy`
stands for each of the three core policies without introducing generic-policy
syntax):

| Operators | Operand types | Result |
| --- | --- | --- |
| `&`, `\|`, `^` | `(Carrier in Policy, Carrier in Policy)` | `Carrier in Policy` |
| `&`, `\|`, `^` | `(Carrier in Policy, Carrier)` | `Carrier in Policy` |
| `&`, `\|`, `^` | `(Carrier, Carrier in Policy)` | `Carrier in Policy` |
| `~` | `(Carrier in Policy)` | `Carrier in Policy` |

Each bitwise overload strips the parameter's policy, runs the ordinary bitwise
primitive under the [fixed-width bitwise rules](#shift-counts), and re-applies
the policy to the result. Bitwise operations never overflow or trap, even on
`Trapping` values, though evaluating their operands still checks operand
obligations and may trap.

Unsuffixed `<<` and `>>` declarations are asymmetric. For every admitted
integer count carrier `Count` (regardless of width or signedness), each shifted
value below has all four count signatures — `Count`, `Count in Wrapping`,
`Count in Saturating`, and `Count in Trapping` — giving all sixteen combinations:

| Shifted value | Shift policy | Result |
| --- | --- | --- |
| Plain `Carrier` | Exact | `Carrier` |
| `Carrier in Wrapping` | Wrapping | `Carrier in Wrapping` |
| `Carrier in Saturating` | Saturating | `Carrier in Saturating` |
| `Carrier in Trapping` | Trapping | `Carrier in Trapping` |

Each overload strips both parameter policies, applies the shifted value's Exact
or suffixed shift, and re-applies the result's policy. The count contributes
only its stored integer value: its policy never selects shift behavior, never
propagates to the result, and never proves the count is in range. The
[count laws](#shift-counts) and left-shift representability obligations still
apply. For example, with a `u64 in Wrapping` count holding `33`,
`1u32 << count` fails the Exact count check, while
`(1u32 as +Wrapping) << count` returns `2` of type `u32 in Wrapping`.

All of this is exact parameter matching, never implicit conversion or a
"winning policy" rule: the caller's plain input stays plain, and core provides
no mixed-policy overloads for arithmetic, comparisons, or binary bitwise
operations. Extra domains or other carrier combinations require a matching
declaration or an explicit cast/conversion — a count typed
`Wrapping & SomeOtherDomain` matches none of the four count overloads.

Selection is local to each operator. With `hash` of type `u32 in Wrapping` and
`byte` of type `u32`, `hash + (byte + 1)` uses Exact for `byte + 1` and
Wrapping for the outer addition; the inner sum must fit `u32`, and the outer
policy cannot relax it. Writing `byte +% 1` wraps the inner sum and still
returns plain `u32`.

These overloads obey
[exact operator matching](domains.md#semantic-roles-and-operators), so an
operand carrying an extra domain like `u32 in Km & Wrapping` matches none of
them. Add or remove policy domains only through a
[domain cast](domains.md#domain-casts).

Prefer a suffixed operator when only one operation needs a policy. A qualified
binding drives arithmetic and shifts where it is the shifted value, whereas
using it as a shift count changes no other value's policy. `as -Wrapping`
removes the domain explicitly. A `Trapping` qualification says nothing about
the stored value itself — a returned Trapping value is always the exact result.

### Integer quotient and remainder

Builtin `%` requires at least one integer-typed operand so the other lands to
that integer type; fractional operands reject. Destination annotations, proof
contexts, positive operands, or known zero remainders never type an anonymous
`%`. Its diagnostic asks for a typed operand in valid source syntax, not a
destination annotation or a nonexistent Euclidean helper. Already-typed
incompatible operands follow normal resolution rules.

Computational `/` on bounded integers and `i`/`u` computes truncating quotient,
whereas mathematical `/` obeys [exact division](#mathematical-division).
Mathematical integer quotient and remainder live at `|integer|::quotient` and
`|integer|::remainder`, taking integer operands, requiring a nonzero divisor,
and following the truncation rule below (as checked mathematical APIs separate
from runtime realization). For nonzero divisor `divisor`, `quotient` and
`remainder` satisfy:

```text
dividend = quotient * divisor + remainder
|remainder| < |divisor|
remainder = 0 or sign(remainder) = sign(dividend)
```

So `-7` divided by `2` gives quotient `-3` and remainder `-1`; negating the
divisor flips the quotient's sign without changing the dividend-sign remainder
rule. Both operations require a nonzero divisor. Exact rational division is not
this `quotient`, and proof algebra preserves operand kinds and operation identities.
Mathematical `%` uses this integer remainder rule: `Nat % Nat` yields `Nat` and
`Int % Int` yields `Int`. Other typed combinations require declared signatures
with no general mathematical promotion, and rationals never narrow implicitly
even when integral. An anonymous operand with integral final value lands at a
mathematical integer parameter or `%` operand without fractional-history
acknowledgment; wholly anonymous `%` still needs an integer anchor, while a
named quotient/remainder call's parameter supplies its own destination. The
library's `IntPair` is a distinct nominal type rather than builtin `Int`, and
these rules neither expose its operators nor give proof-only values a runtime
representation.

Fixed-width integer division uses the same truncation rule. Under Exact, signed
`MIN / -1` and `MIN % -1` both reject because the quotient overflows. Wrapping
returns quotient `MIN`, Saturating returns `MAX`, and both return remainder
zero; neither permits a zero divisor. The mathematical identity never proves
safety of machine intermediates or overrides overflow policies.

The [policy operators](#policy-operators) follow those exact rows: `/%` and
`%%` return `MIN` and zero for signed `MIN` by `-1`, while `/|` and `%|` return
`MAX` and zero, all still requiring a nonzero divisor. On unsigned carriers,
where no quotient overflows, they equal `/` and `%`. `/!` and `%!` trap on a
zero divisor and on signed `MIN / -1` or `MIN % -1`.

Omega has no dedicated Euclidean modulo operator; `%` never switches meaning by
context, and untyped `%` rejects.

#### Core unary natural division

Core implements `div(dividend, divisor)` and `mod(dividend, divisor)` for unary mathematical naturals
with one structurally recursive helper requiring a positive divisor. For
`divisor = Succ(predecessor)`, initialize `quotient` to zero and `countdown` to `predecessor`. Each step
consumes one successor of the dividend: if `countdown` is zero, increment the
`quotient` and reset `countdown` to `predecessor`; otherwise decrement `countdown`. When the
dividend reaches zero, the `quotient` is accumulated directly and the remainder
is `predecessor - countdown`.

After `step_count` successors, the invariant `countdown <= predecessor` and
`step_count = quotient * divisor + (predecessor - countdown)` holds, so projecting the two results gives
`mod(dividend, divisor) < divisor` and `div(dividend, divisor) * divisor + mod(dividend, divisor) = dividend`.
[Core arithmetic](../../../source/library/core/math/nat.omg) ·
[Rocq algorithm](https://github.com/rocq-prover/rocq/blob/master/theories/Corelib/Init/Nat.v#L268-L295)

### Shift counts

These word-operation rules apply only to fixed-width carriers; they neither
infer a width nor extend shift or bitwise operators to `i` or `u`.

| Policy | Count law |
| --- | --- |
| Exact | Prove `0 <= count < value_width` before formation. |
| Wrapping | Reduce signed or unsigned count by Euclidean modulo `value_width`. |
| Saturating | Prove `0 <= count < value_width`; saturation defines value overflow, not invalid counts. |
| Trapping | An out-of-range count is an executable trap condition. |

Exact left-shift representability is checked separately. Hardware masking never
discharges the Exact count proof or alters semantics; check or reduce the
original count before any narrowing. Wrapping reduces modulo the value's
semantic width, including non-power-of-two widths like `u13`. The count
expression evaluates under its own operators unaffected by the enclosing shift
(see [declared count signatures](#policy-domains) for policy-qualified counts).

Suffixed shifts follow the matching row: `<<%` and `>>%` reduce the count,
`<<|` and `>>|` keep the Exact count proof, and `<<!` and `>>!` trap on
out-of-range counts. Because right shifts never overflow their value, `>>|`
means the same as `>>` and exists for suffix uniformity.

Fixed-width bitwise AND, OR, XOR, and complement keep their signed or unsigned
carrier and are total at its width (signed complement flips all two's-complement
bits). They gain no Boolean bounds and add no overflow-policy requirement,
though nested and surrounding arithmetic still checks its own obligations;
Boolean negation likewise never skips operand validation. Interval endpoints
alone are never a sound bound for AND, OR, or XOR.

Total proof-term formation, `embed`, policy removal, and FloatMeaning live in
[mathematical proof contracts](../proofs/contracts.md#mathematical-values-and-quantification).
Portable operation rules and checked proof evidence records live in
[integer proof evidence records](../terminal-psi/integer_proof_evidence.md).

## Floating formats and operations

`f32` always means IEEE binary32 and `f64` always means IEEE binary64 on every
target providing them. Any new format needs its own carrier identity rather
than reinterpreting an existing name. Formats are target-independent semantic
data:

| Core format | Radix | Precision | Normal exponent range | Minimum subnormal exponent |
| --- | --- | --- | --- | --- |
| `FloatFormat::BINARY32` | 2 | 24 | -126 through 127 | -149 |
| `FloatFormat::BINARY64` | 2 | 53 | -1022 through 1023 | -1074 |

Both formats include signed zeros, subnormals, infinities, NaNs, and
round-to-nearest-ties-to-even. Format records specify the leading-digit
exponent range for normals and the minimum subnormal exponent.

Finite nonzero floats represent exact signed rationals; operations compute
their exact mathematical value and round under the selected format with defined
special-value rules. Core `FloatSemantics` is the single executable definition
shared by proofs, static evaluation, folding, interpretation, software
emulation, and target validation; host `f64` arithmetic never defines `f32`.

Primitive spellings resolve through ordinary operand-driven lookup over the
complete static carrier/domain tuple, picking the exact requirement and the
target's declared realization. There is no float-only resolver, runtime
operation tag, `FloatOperations<Format>` bundle, dynamic dispatch table, or ambient
mode. Arithmetic, comparison, classification, conversion, directed rounding,
and fused/unfused operations each have distinct requirement identities.

```text
multiply_then_add(left, right, addend) = round(round(left * right) + addend)
fused_multiply_add(left, right, addend) = round(left * right + addend)
```

The compiler never contracts the first into the second. Ordinary operations
round nearest-even, while directed rounding modes are separate named
requirements. There is no ambient fast-math flag or build switch; any relaxed
operation requires an explicit per-operation contract.

These contracts specify result values, not runtime execution via `Rat` —
hardware or checked software must match the contract. Optimization settings in
`build.omg` can never weaken arithmetic facts assumed by checking; relaxed
arithmetic would need an explicit contract visible to both checking and
lowering.

### Meaning, comparisons, and representation

`Float::meaning32` and `Float::meaning64` project floats into proof-only
`FloatMeaning`: finite nonzero `Rat::NonZero`, signed zero, signed infinity, or
payloadless NaN. Subnormals are nonzero rationals, rational zero is excluded
from the finite case, infinities and NaNs have no rational embedding, and the
sum has no runtime ABI.
[FloatMeaning identity and equality](../terminal-psi/mathematical_values.md#floatmeaning)
define structural proof equality, distinct from IEEE runtime comparison.

Under IEEE comparison, ordered comparisons on NaN are false, `==` is false,
`!=` is true, and `-0.0` equals `+0.0`, so integer order complements and
unconditional self-comparison folding do not hold. Use `is_finite` as the
portable wellness check; `value != value` is an IEEE-specific NaN test.

`minimum(left, right)` returns `left` only when `left < right`, and `maximum(left, right)` returns `left`
only when `left > right`; both return the second operand on unordered or equal inputs
(including equal signed zeros). NaN results depend on operand order rather than
using IEEE-2019 NaN-propagating `minimum` or non-NaN-wins rules.

Sorting and keying use `F32::TotalOrder` or `F64::TotalOrder` in
`{omega}/language/core/float/float_order.omg`, implementing IEEE totalOrder over raw
representation bits (including NaN sign/payload order and `-0.0 < +0.0`)
without changing arithmetic comparison.

Proof meaning drops NaN payloads, but runtime storage keeps them. A runtime
[recast](../layouts/recasts.md) reads actual bits without promising cross-build
or cross-target identity. Observing raw bits of a computed possibly-NaN value
at compile time requires non-NaN proof, canonicalization, or an exact NaN-bit
refinement, enforced by [constant materialization](constants.md#materialization)
separately from proof-only use.

### Value qualifications and policy adapters

Value qualifications like `Finite` and float ranges are invariant-window facts,
not runtime tags or arithmetic modes. `Finite` rules out NaN and both
infinities (and any finite float range implies `Finite`). Value facts compose
with up to one policy, and range windows are not limited to the quiet default.

| Float policy | Meaning |
| --- | --- |
| Unqualified | Quiet format semantics, including non-finite results. |
| Trapping | Trap when the semantic result is NaN or infinity, including propagation from an operand. |
| Saturating | Clamp finite-operand magnitude overflow to the signed largest finite value; do not repair invalid operations or division by signed zero. |
| Wrapping | No candidate; floats have no modular overflow meaning. |

Finite operands alone do not make division finite: both signed zeros must be
excluded from the divisor and the rounded quotient must not overflow (underflow
to signed zero stays finite). `Finite & Saturating` removes magnitude-overflow
obligations, not the nonzero-divisor check; `0/0`, infinity subtraction, and
negative square roots stay non-finite under saturation. Trapping is a result
adapter rather than unmasked hardware exceptions, and any fused adapter must
prove the same contract.

### Destination-owned conversion

Named conversion requirements belong to the destination type — such as
`F32::from_f64`, `F32::from_i64`, and `I32::from_f64`. Generic code names the
exact machine requirement rather than a universal `Convert<From, To>` bundle.

Float-to-float and integer-to-float conversions round nearest-even.
Float-to-integer conversion rounds toward zero; dropping a fractional part is
lossy, not an error. Unqualified float-to-integer conversion requires finite
input and a representable truncated value; `Trapping` traps on failure,
`Saturating` clamps to integer bounds and maps NaN to zero, and `Wrapping` has
no float-to-integer candidate. The result keeps its policy domain until a cast
like `as -Trapping` removes it, returning later arithmetic on the bare carrier
to Exact.

Overload selection follows the
[result-domain overload rule](domains.md#result-domain-overloads): named
predicate domains in the expected return type participate in the exact
domain-set key, whereas proved membership and flow facts do not, and selection
never establishes a predicate. Operator syntax stays operand-directed. Without
an expected return type, selection picks the unqualified overload, and a failed
finiteness or range proof lists the available qualified overloads.

Directed one-step conversions are separately named and ignore ambient rounding
modes. A wrapper composing rounding with conversion must prove identical
semantics rather than replacing one rounding with two. Bare format conversion
is total, including infinity. Standard conversions do not generate extra
variants for refinements like `Finite` — prove and attach the domain to the
result explicitly. Same-format qualification belongs to `as`.

### Target realization and control state

Every checked activation runs under canonical floating controls: nearest-even,
gradual underflow, and masked exceptions — excluding FTZ/DAZ on x86 and
enforcing the matching FPCR state on AArch64. Sticky status flags are not part
of this invariant. Directed operations may temporarily change controls only if
they restore them, never exposing a source-visible ambient mode, so schedulers
never switch semantic float modes between Omega activations.

Foreign bindings must prove control preservation or save and restore controls;
callback entry sets Omega controls and exit restores foreign controls. Stating
a calling-policy predicate alone does not prove those steps execute.

Canonical `f32` and `f64` operations keep their declaration identities and
`FloatSemantics` contracts, realized via the selected target's realization table
instead of Build provider selection. For each canonical operation, a target
package declares one entry: a catalog intrinsic, a checked Omega machine meeting
the contract, or unsupported. The realization plan records that entry along with
its ISA-feature and floating-control obligations. Using an unsupported
operation on a target rejects with the operation and target constraint. Build
programs neither choose nor override canonical float realizations; code needing
a specific algorithm calls a named machine. Format records never teach machine
encodings — new instructions belong in the checked instruction catalog.
Hardware semantics rely on admitted vendor evidence, while checked software
verifies against the same executable contract. Differential tests keep exact
identities across normal/subnormal boundaries, ties, overflow/underflow, signed
zeros, infinities, NaNs, and policy edges; exact NaN bit checks apply only to
claimed raw-bit refinements, and image reproducibility never substitutes for
hardware execution evidence.

Optional ISA features such as x86 AVX+FMA3 enter through the target realization
table and stay in the realization plan. FMA runs through the ordinary operation
and instruction pipeline: native images need no separate FMA fragment,
occurrence, digest, or provider-custody record, and emission neither decodes
nor replays them. Encoding and execution tests still verify the chosen
realization, feature admission, and floating controls without weakening any
arithmetic guarantee or introducing a loader-facing ISA-feature manifest.

Libraries can define encoded float carriers and checked software operations
without new primitives. First-class literal and evaluation support needs an
admitted format record (fixed-precision radix-2 records do not describe tapered
precision), and hardware integration needs supported lowerings. Additional
floating formats require their own admitted format records and carrier
identities, never rebinding `f32`.

## Collection bounds

Scalar indexing and range windows carry separate bounds obligations, and nested
array indexing checks each level against its own element type's extent.
Unsupported collection shapes supply no proof.

Upper bounds against collection length or endpoint ordering never prove that
signed indices are nonnegative. Unknown-length scalar accesses and all range
windows also need lower-bound evidence from enforced types, constants, or live
facts (a nonnegative start plus endpoint ordering can prove a nonnegative end).
Omitted endpoints default to zero and length, and all value-dependent bounds
obey [live-fact invalidation](state_contracts.md#mutation-and-subject-identity).

Indexed operator syntax may adapt a fixed array or slice shell to a shared
slice parameter, while element bindings, other operands, domains, ambiguity,
and extra requirements stay exact; named calls get no such adaptation. Bounds
follow the selected operator's contract rather than another declaration with
the same token, and bounds evidence grants no element-domain, borrow, mutation,
or transfer authority.

The [core indexing contract](expressions.md#contract-gated-core-operations)
checks ordinary call contracts for every selected requirement. Bounds
strategies establish reusable propositions over live operand identities without
bypassing the declaration's contract. Fixed and generic extents, saved
selectors, assignment-length facts, and normalized range endpoints all use this
interface, storing proof evidence per emitted access separately from loan and
access authority.

## Policy realization

Integer `as` coercions preserve exact value under every target policy and
require representability. Named machines in `core/numeric_conversion.omg`
provide explicit wrapping, saturating, and trapping conversions across signed
and unsigned fixed carriers. Boolean-to-integer conversion and Trapping
arithmetic and shifts lower through Terminal Psi. Trapping integer operations
keep their operation-level `Trap` sites, and native lowering checks each
predicate in place and halts through the same architectural trap as a `Crash`
terminator on x86-64 and AArch64 across all fixed-width integer carriers.

The checker validates Trapping float result adapters against the published
`Trap` ceiling at their exact operation site, while raw-result finiteness proofs
keep the selected operation and original operands.
