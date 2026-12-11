# Boundary signature shapes

A [calling policy](calling_plans.md) classifies a semantic type directly only when its public normalized structure fixes every ABI fact; otherwise the native leaf must declare the concrete foreign shape. Private compiler layout is never a public ABI.

## Public aggregates

Fixed arrays and records expose element/field types, counts, size, alignment, and public layout. Policies classify them recursively—matching size never implies matching ABI class—and place or reject the aggregate under target rules.

Darwin arm64 separates non-HFA integer composites from same-sized scalars as `IntegerAggregate`. Those composites keep AAPCS64 whole-eight-byte stack slots and eight-byte minimum alignment, while scalar stack arguments use Apple's natural-alignment packing. Plan identities, retained inputs, and review preserve this distinction.

An erased field keeps its semantic/proof identity but adds no ABI field, offset, size, alignment, register/stack piece, or transfer. Omission is recursive, while Terminal Psi tracks erased type identity separately. A record of only erased fields has no by-value ABI carrier and rejects. Case-bearing and unresolved generic aggregates also reject without a public ABI shape; private layout never substitutes.

`BoundarySignature` is a bounded flat graph: parameter/result roots index shape nodes, fixed-array nodes name an element root and count, and record nodes name a contiguous field range with child roots and byte offsets. The ordered native telescope projects semantic parameters and interleaves native-only callbacks (target function-pointer shape, no semantic runtime node). The policy returns ABI shape and placement per native entry; the compiler checks both against graph and telescope.

Opaque by-value roots first need their exact [representation application](opaque_representations.md), whose declaration, source, target-semantics version, closed shape, movement, lifecycle, and evidence origin enter boundary-application identity.

## Foreign declarations

Omega has no implicit C array decay: `[Element; COUNT]` passes an aggregate by value, and `@[Element; COUNT]` passes a reference. If C writes a parameter as an array but passes a pointer, declare the matching pointer or reference contract.

Slices, text views, vectors, and bounded text omit foreign length type, nullability, retention, ownership, terminator, and descriptor layout, so default native policies reject them bare at a leaf. For separate pointer and length arguments, declare both:

```omega
boundary machine NativeConsole::write(bytes: Ptr<u8>, length: u64) -> i32;
```

For a terminator or descriptor, declare that shape instead. A pointer-length record is not interchangeable with two native parameters. A custom policy can explicitly define a slice/text ABI; the compiler never infers one from its own carrier.

A checked adapter exposes the safe Omega view; [foreign storage](foreign_storage.md) covers inert pointers, checked marshaling, access, and custody. Synchronous non-retaining leaves use call-scoped borrowed-out contracts whose loans calling plans cannot extend; retention needs a pinned loan, ownership transfer, or registration. Outbound text drops its `Utf8` qualification; inbound text validates bytes before claiming `Utf8`. Proof objects never cross foreign boundaries.

A process entry's selected requirement fixes its exit-status scalar—not the name `main`. Firmware and other boundaries may return aggregates when their policy allows. See [entry roots](entry_roots.md).
