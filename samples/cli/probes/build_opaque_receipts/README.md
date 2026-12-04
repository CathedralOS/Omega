# build_opaque_receipts

Two `boundary data` carriers (`Token`, `Seal`) each with an authorized
`OpaqueRepresentation` view, exercised under a freestanding multi-target
`--check`. The satisfies declarations land in different module orders, so
per-target admission receipts derive in differing orders.

The question pinned: do opaque-property receipts stay well-formed per
target when the declaration order differs from the request's target
order, without ProgramEntry binds?

The probe is a package, since an application must bind an entry. Its Build
selects both representations, and `exercise` takes the two carriers as
parameters: opaque data has no zero value, so `let token_value: Token;` is
refused with "opaque initialization requires boundary-supplied contents".
