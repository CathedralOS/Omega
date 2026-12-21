# pr810_affine_rec_domain

Positive and fail-closed negative twins for affine (non-`[copy]`, non-`[linear]`) records holding multi-domain-qualified `[linear]` fields (such as `VacantExtentParts` in `source/library/core/memory/extent.omg:75`): the owning record transitions through `VisitingBorrowOnly` -> `BorrowOnly` with `field_types[slot] == 0` so `[copy]` containers, duplicate fields, private domains, field projections, and value construction all fail closed.
