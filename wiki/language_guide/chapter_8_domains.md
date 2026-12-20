# Chapter 8: Domains

A domain is a named subset of a type's values. Putting a value in a domain
records a fact in its type so it travels with the value instead of being proved
again at every use.

```omega
data Player {
    health: i32;
    in_cutscene: bool8;
}

domain Player::Valid
    requires self.health >= 0 && self.health <= 100;

domain Player::Alive
    requires self in Player::Valid && self.health > 0;

domain Player::Dead
    requires self in Player::Valid && self.health == 0 && !self.in_cutscene;
```

`Player in Alive` (shorthand `Player::Alive`) has the exact same bytes as a
plain `Player`—domains cost nothing at run time. They work in contracts just
like any other predicate:

```omega
machine respawn(player: @mutable Player)
requires player in Player::Dead
ensures player in Player::Alive
{
    player.health = 100;
}
```

## Putting a value in a domain

Only an explicit cast adds a domain, and the compiler proves the domain's
`requires` at that cast:

```omega
domain u16::Small requires self <= 10;

let small: u16::Small = 7 as +Small;
let bad: u16::Small = 11 as +Small; // Rejected: 11 exceeds 10.
let bare: u16::Small = 7;           // Rejected: no cast adds Small.
```

For runtime input, check once in a branch and cast inside the passing arm:

```omega
data SmallResult {
    case Accepted(value: u16::Small);
    case TooLarge;
}

machine classify(value: u16) -> SmallResult {
    transition value <= 10 {
        true -> SmallResult::Accepted { value: value as +Small },
        false -> SmallResult::TooLarge
    }
}
```

## The cast lists every domain

A cast accounts for every domain on the value: `+Domain` adds `Domain`, `-Domain` removes it,
and `=Domain` keeps it.

```omega
domain i32::Kilometers;
domain i32::Positive requires self > 0;

let trip: i32 in Kilometers & Positive = 5 as +Kilometers +Positive;
let length: i32::Kilometers = trip as =Kilometers -Positive;
let raw: i32 = length as -Kilometers;
let lost: i32::Kilometers = trip as =Kilometers; // Rejected: Positive is unaccounted for.
```

`Kilometers` has no predicate—it is a pure label that stops you mixing units. Put
parentheses around a cast before an operator: `(length as -Kilometers) + 1`. Record
omission (`..`) zero-fills a domain field only when `0` satisfies its
`requires`.

## Lending a plainer view

Cast off domains on a mutable borrow to call a plain helper:

```omega
machine reset(value: @mutable i32) ensures $value == 1 { $value = 1; }

mutable trip: i32 in Kilometers & Positive = 5 as +Kilometers +Positive;
reset(@mutable trip as -Kilometers -Positive);
// trip is i32 in Kilometers & Positive again.
```

When the loan ends, the domains return; `reset`'s `ensures` proves `Positive`
still holds.

## Operators on a domain

Built-in operators work on plain values. A domain's owning package can define
operators for its qualified types:

```omega
domain u32::Degrees requires self < 360;

machine + Degrees::add(left: u32::Degrees, right: u32::Degrees) -> u32::Degrees {
    let sum: u32 = (left as -Degrees) + (right as -Degrees);
    (sum % 360) as +Degrees
}
```

Now `left + right` on `u32::Degrees` wraps at 360. The arithmetic policies in
[Chapter 5](chapter_5_expressions_evaluation.md#integer-arithmetic) (`Wrapping`,
`Saturating`, `Trapping`) are domains of this kind. Combined domains need an
operator matching their exact combined type; see
[operator families](../spec/language/expressions.md#operator-families) and
[domain composition](../spec/language/domains.md#domain-composition-and-operators).

## Matching, combining and text

You can branch on predicate domains, nest child domains, combine domains with
`&` or `|`, or alias a combination:

```omega
machine status(player: @Player) -> u32 {
    transition player {
        Player::Dead -> 0,
        Player::Alive -> 1,
        _ -> 2
    }
}

domain Player::Alive::InCutscene requires self.in_cutscene;
public domain Socket::Usable = Socket::Connected & Socket::Authenticated;
```

Text is just bytes in an encoding domain—there is no separate string type:

```omega
@[u8] in Utf8     // borrowed UTF-8 bytes
FixedVec<u8, 64> in Utf8  // owned, at most 64 bytes
[u8; 64] in Utf8  // fixed 64 bytes
```

Validate incoming bytes once into `Utf8` or `Ascii` and pass them around
without rescanning; slicing a `Utf8` slice must stay on character boundaries.

## Read and write authority

A domain's `access` policy restricts which machines may create, read or write
its values, even when the underlying type's fields are public. When you only
want to restrict who can issue the domain, use the stock policy `IssuedBy`:

```omega
domain Folder::Writable
    access IssuedBy<|reflect|::callable(choose_folder)>;
```

For full control over issuance, reads and writes, attach an `AccessPolicy`:

```omega
public data Cell { value: u32; }

public domain Cell::Controlled access CellAccess;

CellAccess satisfies AccessPolicy {
    machine plan(subject: |reflect|::TypeSchema) -> AccessPlan {
        mutable plan: AccessPlan = |access|::new_plan(
            @subject,
            Issuance::Only { routes: [|reflect|::callable(create)] }
        );
        |access|::allow_readers(@mutable plan, subject, [|reflect|::callable(read)]);
        |access|::allow_writers(@mutable plan, subject, [|reflect|::callable(write)]);
        plan
    }
}

public machine create(value: u32) -> Cell in Controlled { Cell { value: value } as +Controlled }
public machine read(cell: @Cell in Controlled) -> u32 { cell.value }
public machine write(cell: @write Cell in Controlled, value: u32) { cell.value = value; }
```

```omega
mutable cell: Cell in Controlled = create(0);
write(@write cell, 7);
let seen: u32 = read(@cell);

let leaked: u32 = cell.value;                       // Rejected: not a listed reader.
let forged: Cell in Controlled = Cell { value: 1 } as +Controlled; // Rejected: not the issuer.
```

This is a compile-time authority rule, not secrecy—the layout stays public. See
the [access reference](../spec/language/domains.md#domain-owned-read-and-write-authority).

## Domains with parameters

```omega
domain<Value, const Measure: Unit> Value::Quantity<Measure>;
domain<Frame> Point::Coordinates<Frame>;
```

`Coordinates<World>` and `Coordinates<Screen>` are distinct domains on `Point`,
so mixing them is a type error.

## Where next

[Chapter 9](chapter_9_proof_obligations.md) explains how the compiler checks
proof obligations. Full rules live in [domains](../spec/language/domains.md).
