# Operation-record implementations

Ratified 2026-11-09 as documentation. An implementation is an ordinary checked
record of callable selections and evidence: a trait declares its schema, and a
`satisfies` block builds a named value of it. Rules live in
[conformances](../../spec/language/conformances.md#implementations-are-operation-records)
and [static callable selections](../../spec/language/machine_values.md#static-callable-selections),
superseding `inline-conformance-members` (2026-10-16). This claims no compiler
support or test results; delete it once `OPERATION-RECORD-IMPLEMENTATIONS` in
[TASKS.md](../../../TASKS.md) lands and the spec uses this model directly.

The 2026-11-11 decisions `operation-record-source-forms` and
`implementation-telescope-identity` complete the source rules below, adding
ordinary fields and constraints to trait schemas rather than special law,
lemma, or brand syntax. Examples state required behavior, not test runs.

The 2026-11-14 [same-family record transport](../../spec/proofs/contracts.md#exact-matching-and-evidence-transport)
decision allows passing explicit implementation records across provably equal
indices without wrapper members. A generated requirement field stays bound to
the same requirement at a provably equal application rather than rebinding.
Dependent evidence and mutable handback obey the full record contract
(tracked by `SAME-FAMILY-RECORD-TRANSPORT`, separate from earlier construction
tests).

## Context

On 2026-11-06 runtime dispatch became ordinary records of machine values, while
compile-time dispatch stayed separate—named implementation maps passed through
evidence parameters. Authors therefore declared every interface twice (once as
a trait, once as an operations record). Reusing an existing machine required a
forwarding wrapper whose laws had to be re-proved, dictionary adapters had to
be generic conformances, and derived implementations needed reflection
selection contexts because implementations were not values.

## Decisions

1. A trait declares named callable requirements (keeping their identities) plus
   a record schema holding one selected operation per requirement alongside any
   explicit ordinary fields and constraints. An implementation is a value of
   that schema that ordinary code can build, pass, project, and return,
   including at compile time.
2. The new value form is a static callable selection: an exact declaration with
   its static arguments, full contract, remaining generic parameters, and any
   requirement binding. It is a canonical static value keyed by declaration and
   static arguments, with no runtime layout.
3. Selection rows return: `Trait::member = Existing::machine;` in a `satisfies`
   block (or a record literal field) selects an existing machine and preserves
   its identity. Inline bodies still declare new machines.
4. Every `machine` member adds a selection bound to its requirement, even when
   resultless or used as a theorem. Ordinary fields store values of their type;
   `[erased]` drops runtime storage only. Schema `requires` clauses constrain
   the assembled record. Callable bindings, operator selections, and authority
   routes stay explicit.
5. Value identity is the schema application plus canonical relevant field
   values. Names and unused constructor arguments add no identity, even for
   empty or generic implementations. Schema indices, chosen machine
   applications, and carried lifetimes still count. Intentional distinctions
   use schema parameters or relevant fields, never hidden brands.
6. Explicit evidence fields follow their math types: strict proofs of the same
   proposition are indistinguishable, relevant witnesses keep identity when
   erased, and selected machines keep declaration/application identity.
   Checked citations supply evidence in ordinary records and traits alike
   without storing callables or dropping trust dependencies.
7. Construction checks every constraint against the final selected operations.
   Swapping an operation requires re-proving dependent evidence and constraints
   before reuse. No partial guarantee is assumed, and fields never add hidden
   receivers or captured state.
8. One schema serves both static and runtime uses. Static parameters like
   `const Order: Ranked<Element>` expose exact selections; runtime values carry
   callable descriptors under checked envelopes. Open generic callables cannot
   be materialized at runtime. Normalized field types record whether contracts
   are open, record refinements supply finite runtime bounds, omitted items are
   never reinterpreted by use site, and contracts stay per operation.
9. Defaults compute from already-selected prerequisites, never from the record
   being built, and capture nothing. A default needing runtime-selected
   siblings takes the record or context explicitly.
10. Inheritance adds one field per originating member instead of merging parent
    records. Qualified labels disambiguate distinct origins; short labels must
    be unique. Construction gives one final initializer per field, and
    conflicting defaults need an explicit choice—parent order never breaks
    ties. Projected callable fields keep their bindings.
11. Transparent refinements are domains over the record; adapters are checked
    record-to-record functions; derivation is compile-time code returning
    records under ordinary reflection and access rules.
12. Operator tokens stay tied to named requirements. Static selection picks the
    operator; runtime records use explicit field calls.
13. Authority stays with its source. `Build::select_provider`'s Provider
    argument accepts a fully evaluated static record directly (no naming
    wrapper) and checks exact slots, realizations, and admission. Building a
    record never registers a provider or grants satisfaction, construction, or
    cleanup authority.
14. No associated-type syntax: related types are parameters and hidden types
    use `some`. Selection stays explicit with no ambient defaults.

## Sketch

```omega
trait Codec<Item> {
    machine encode(value: @Item, output: @mutable [u8]) -> u64;
    machine decode(input: @[u8], output: @mutable Item) -> bool;
}

WireCodec satisfies Codec<Message> {
    Codec::encode = lib_a::encode;
    Codec::decode = lib_b::decode;
}

machine save_static<Item, const Format: Codec<Item>>(value: @Item, output: @mutable [u8]) -> u64 {
    Format::encode(value, output)
}

machine save_dynamic<Item>(format: @Codec<Item>, value: @Item, output: @mutable [u8]) -> u64 {
    (format.encode)(value, output)
}
```

## Migration

- Add static callable-selection atoms and their canonical encoding.
- Lower `trait` to requirements plus schema and `satisfies` to record
  construction, accepting selection rows and record literals.
- Express evidence binders, row identity, contract dependencies, and result
  relations over static record parameters and field IDs.
- Track open vs. closed field contracts in normalized types; enforce runtime
  materialization and record refinement checks.
- Move reflection-derived implementations to compile-time functions returning
  records; drop selection contexts once replaced.
- Finish ordinary fields, erased evidence, and schema constraints in traits and
  constructors using general evidence application instead of hidden
  resultless-member rules.
- Finish result identity where constructors still compare by constructor rather
  than value: instantiated defaults, two generic constructors of one schema
  application, and implementations passed as static call arguments. Selection
  and empty constructors already compare by value
  (`pass/traits/implementation_value_unused_const_one_value`,
  `run/traits/implementation_value_same_selections`); keep schema-index,
  selected-machine, and lifetime/ownership mismatch negatives.
- Audit empty-marker and same-selection users; move intended distinctions into
  schema parameters or relevant fields (a wrapper's distinction does not
  survive projecting identical operations).
- Accept computed provider records in Build's existing argument while keeping
  every supply and admission check.

## Explicit evidence construction

Both containers below use the same expected-evidence application. The trait's
machine member is a bound selection, while the ordinary record takes that
selection as a static parameter. Neither treats a resultless return as proof
data.

```omega
let positive_number(value: u32): core::Strict<0> = value > 0;

trait PositiveCodec {
    machine encode(value: u32) -> u32
        reaches none
        crashes none
        terminates;
    positive [erased]: (value: u32) -> positive_number(encode(value));
}

machine encode_one(value: u32) -> u32
    reaches none
    crashes none
    terminates
    ensures result == 1
{ 1 }

machine prove_positive(value: u32)
    reaches none
    crashes none
    terminates
    ensures positive_number(encode_one(value))
{}

const selected_encode = (encode_one satisfies PositiveCodec::encode);

const OneCodec: PositiveCodec = PositiveCodec {
    encode: selected_encode,
    positive: prove_positive,
};

data EncoderEvidence<const Encode: PositiveCodec::encode> {
    positive [erased]: (value: u32) -> positive_number(Encode(value));
}

const ordinary: EncoderEvidence<selected_encode> = EncoderEvidence {
    positive: prove_positive,
};
```

In both initializers, the expected field type introduces an arbitrary `u32` and
checks the citation's postcondition against the installed encoder. Swapping in
an encoder returning zero fails—a proof for another operation does not count.
Adding a premise not guaranteed for all valid inputs also fails, and an
operational reset cannot replace mathematical evidence.

To store a specific proof-producing machine instead, declare a
`machine positive(...) ...;` requirement and pass its bound selection; two
different declarations then yield distinct values. Relevant witnesses likewise
follow their type (`core::Identity` is never silently collapsed into strict
evidence). A simple positivity fact can instead live directly in `encode`'s
`ensures` with no separate evidence field.

## Acceptance

- A codec built from two existing machines and their proof needs no forwarding
  wrappers, and existing laws apply directly to the selections.
- One trait serves both static parameters and runtime records without a second
  operations record.
- Two names for equal records denote one implementation, including empty and
  generic constructors with different unused arguments. Schema indices and
  relevant fields distinguish values; projecting equal operations drops wrapper
  identity.
- Two citations proving the same complete strict-evidence field yield one value
  in both ordinary records and traits; relevant witnesses keep identity, and
  distinct proof-machine selections stay distinct.
- Reject wrong-encoder evidence, extra premises, and operational-reset supply.
  Keep assumption and supply dependencies across equal-value canonicalization.
- Reject runtime materialization of records with open generic members; accept
  once closed.
- Reject defaults that specialize against the record under construction.
- Diamonds produce one field per shared origin; distinct origins sharing a name
  need qualification. Qualified initialization accepts bound selections;
  conflicting defaults fail without one. Reject evidence tied to a discarded
  operation.
- Construction, projection, forwarding, and mutation obey ordinary dependent
  record rules. Updating an operation invalidates dependent evidence; ordinary
  fields never add implicit receivers or captures.
- Computed provider records passed to Build's Provider argument undergo full
  schema, constraint, native-supply, target-realization, and admission checks
  with no naming wrapper or constructor-granted authority.
