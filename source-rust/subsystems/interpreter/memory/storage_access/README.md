# Live storage access

[ResourceProfileGrant](storage_access.rs) binds a profile to a live extent's
address space, root, lineage, origin, era, and rights. `AdmittedResourceProfile`
keeps those permissions and restricts them to an actual loan; failure returns
the unused grant. Its constructors and private fields are unchanged.

[AccessAuthorization](authorization.rs) checks an operation against an admitted
field's permissions, observation model, current borrow, and source loan,
producing an `AuthorizedFieldAccess` with private fields. Region access asks
`access-admission` to check the requested geometry first, then runs the same
live operation checks.

Descriptive access records and static placement checks stay separate. A resource
receipt ID describes a receipt rather than issuing one, so compiler code reading
those records does not depend on live extent permissions.
