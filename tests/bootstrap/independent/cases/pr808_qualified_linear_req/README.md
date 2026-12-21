# pr808_qualified_linear_req

Positive and fail-closed negative twins for `requires` clauses on `[linear]` records that contain at least one domain-qualified zero-`field_types` field (such as `Builder [linear]` in `source/application/saved_program/identities.omg`): `self.<field>` roots are verified against declared fields, only pure `embed(...)` calls are accepted, ordinary `[linear]` records without zero-`field_types` fields keep the full existing requirement checker, and projections fail closed.
