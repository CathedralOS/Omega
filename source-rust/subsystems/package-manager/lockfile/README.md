# Accepted project lock

The [lock specification](../../../../wiki/spec/packages/locks.md) defines what
the lock means to users; this note documents the current text format and reader
API.

`PackageLock` is inert project state storing immutable source pins, compact
normalized policy acceptances, accepted compilation inputs, and past decisions.
It is not an old checkout, compiler session, proof evidence, evaluator
receipt, or native replay. Loading it writes no files, resolves no selectors,
fetches no sources, certifies no audit, and approves no changed candidate.

Each `PackageLockTarget` stores a canonical source subject, one
`PackagePolicyOccurrence` per source package and purpose (ordered by source then
purpose), and past decisions tied to that source subject's fingerprint. Each
occurrence holds a `PackageCheckedContext`: purpose, checked target, and
optional build execution profile. Product targets match the section target;
Build targets match its required execution profile, which all occurrences in a
section share. The source roster must match these records one to one; one
acceptance never covers two purposes.

Each occurrence also requires an `AcceptedPackageCompilation`: a nonzero BLAKE3
compiler input digest and the accepted semantic bindings. Each binding records
its role, owning package, declaration path, normalized service-schema digest,
optional selected-provider-plan digest, and explicit terminal permissions.
`from_accepted_policies` takes an explicit compiler identity and checks policy
source membership and boundary owners before storing inputs, never guessing
permissions or compiler identity. Target sections sort strictly by canonical
target identity and share the root request, role, package identities, immutable
resolutions, navigations, authored dependency projections, and selected edges;
only occurrence acceptances, compilation inputs, and decisions differ. The lock
records only the targets given to it, neither discovering deployment sets nor
defining a support matrix.

For editable local packages, source capture skips the root `omega.lock` so
writing acceptance state cannot alter the source pin stored inside it. Nested
lock-named files and exact repository captures still enter source identities.
The manager reads the lock separately so edits to stored policy and bindings
surface even when source identity is unchanged.

Each `PackageAcceptanceRow` keeps the canonical readable meaning of one
admission-claim or external-implementation callable, external supply, dangerous
capability, terminal permission, restricted build request, or independent
component assumption. A `component_assumption` row names the component package,
its assumption digest, and covered description rows; root Product admission
rejects any fresh row absent from the lock. Coordinate keys identify rows, and
comparing exact meaning—not only a digest—catches policy changes. Stored records
stay separate from a fresh `PackagePolicyBaseline`; reading a lock never invents
compiler evidence.

The lock omits the full public API, ordinary checked callables,
selected-provider tables, representation snapshots, source dependency graphs,
and symbolic demands. Explicit review, acceptance, and update workflows generate
those findings and compare fresh risk rows without recompiling old source. The
small binding list is a compiler input, not a review snapshot.

Per the owner ruling of 2026-10-03, ordinary compilation checks every accepted
occurrence's source and compiler identities (including the root) before using
its stored bindings. On a match, it skips package-review discovery and bound
passes; on a mismatch, it fails with the package name and
`omega packages update` without auditing or updating acceptance. The compiler
input digest combines the compiler's embedded build-input identity with the
selected toolchain library content to catch stale acceptance, not to vouch for
the compiler, host, or reviewer. See
[ordinary compilation](../../../../wiki/spec/packages/acceptance.md#ordinary-compilation).

## Version 4 text

The outer format is line-based ASCII with unsigned decimal counts and byte
lengths (no signs or leading zeroes). Target identities come from the trusted
toolchain catalog. Every row ends in LF, with nothing after the last line.

```text
omega_lock 4
targets <count>
target <canonical target identity>
source <byte length>
<verbatim canonical source text>
occurrences <checked occurrence count>
occurrence <source package index> <product|build> <execution profile|none> <checked target>
acceptance <byte length>
<verbatim canonical acceptance text>
compilation <byte length>
<verbatim accepted compilation text>
decisions <byte length>
<verbatim historical decision text>
end_target
end
```

Occurrence, acceptance, and compilation groups repeat in source-package then
purpose order; target sections repeat in canonical target order. Each child text
ends in LF with no added separator. Byte lengths frame children so graphs and
policies are never escaped into opaque strings. Each child owner validates its
own format while the manager checks outer framing and cross-child links.
Acceptance children use:

```text
acceptance_schema 82
rows <count>
row <callable|terminal_permission|external_supply|dangerous_capability|restricted_build_request|service_audit|native_binding|component_assumption|domain_issuance>
key <BLAKE3 of canonical row coordinate bytes>
meaning <byte length>
<complete canonical readable risk-row text>
end_acceptance
```

Row, key, and meaning groups repeat in strict kind then key order, each meaning
ending in LF. Keys are lowercase hex, and duplicates fail. The occurrence's
source-package index gives the package identity, and its checked context gives
the target identity. Saved text never becomes fresh analysis.

Each occurrence requires this compilation child:

```text
compiler <64 lowercase hexadecimal digits>
package <occurrence package identity digest>
purpose <product|build>
target <canonical checked target identity>
execution <canonical execution profile|none>
bindings <count>
role <semantic binding role tag>
owner <binding package identity digest>
declaration <byte length>
<declaration path bytes>schema <service schema digest>
plan <selected provider plan digest|none>
permissions <count>
schema <permission service schema digest>
requirement <byte length>
<requirement identity bytes>classes <count>
class <terminal authority class tag>
[native_bindings_v1 <lowercase hexadecimal compiler record>]
end_compilation
```

Binding groups repeat in roster order, permission groups per binding, and class
rows per permission. Length-framed declaration and requirement strings have no
trailing LF; the next field starts immediately after their bytes. Permission
requirements and authority classes must be strictly ordered without duplicates.
Tags use the closed wire vocabularies of the compilation-input and
terminal-authority owners rather than raw Rust enum ordinals. Digests are 32
bytes in 64 lowercase hex digits, with a nonzero compiler identity. Repeated
package, purpose, target, and profile fields must match the enclosing
occurrence, and binding owners must belong to the source graph. Typed
constructors validate role/plan and permission/schema pairs; no permission is
inferred from a role or name.

A Product occurrence with evaluated native bindings includes the optional
`native_bindings_v1` row carrying each binding's checked callable and service
contract, supplier, target locator, and Build evaluation receipt. Older locks
without this row supply zero native bindings. A receiver selects a reviewed
application lock via `OMEGA_HOST_PACKAGE_LOCK` (an absolute path) and
`OMEGA_HOST_PACKAGE_LOCK_BLAKE3` (the host-approved file digest), taking
semantic permissions from the root Product occurrence. To interpret saved Psi
with these bindings, the host sets both variables and runs
`omega run --target <target> <program.psi>`. The pin is the 64 hexadecimal
digits of the BLAKE3 hash of the complete lock file. Native compilation of
saved Psi also requires separate producer trust.

Compilation, review, and update all read outer version 4 and the current
acceptance schema (`PACKAGE_POLICY_ROW_VERSION`). Every stored occurrence
provides checked compilation inputs. Archive obsolete locks before reviewing
current declarations from scratch.

## Decision history

Past comparison choices use this child section:

```text
omega-policy-decisions 2
source <candidate source-subject fingerprint>
baseline <prior source-subject fingerprint or none>
comparison <complete comparison fingerprint>
decisions <count>
decision root-role <accept or reject>
decision source-replacement <change fingerprint> <accept or reject>
decision row <change fingerprint> <accept or reject>
end
```

Only recorded choices appear, strictly ordered: root role, then source
replacements by fingerprint, then policy rows by fingerprint. The comparison
ties each choice to the reviewed change, including removed packages and replaced
roots, without using candidate-package indices. A first or unchanged comparison
may require no choices.

`HistoricalPackagePolicyDecisions::capture_policy` validates the finished
resolution's comparison and candidate-source link before recording both
acceptances and rejections, without writing files. Reading history checks
framing, order, duplicates, limits, and the candidate-source link. It neither
rebuilds old comparisons nor certifies careful review: the project trusts
whoever lands the lock. The prior source hash is context, not a requirement to
keep that checkout or a second graph.

## Resource accounting

`PackageLockRecoveryLimits` can lower, but not raise, these aggregate caps:

| Resource | Maximum |
| --- | ---: |
| Input text | 128 MiB |
| Requested recovery-owned storage | 256 MiB |
| Target sections | 32 |
| Source package rows, across target sections | 16,384 |
| Authored plus selected dependency-request rows | 262,144 |
| Policy entries, semantic bindings, permissions, and authority classes | 1,048,576 |
| Semantic identity traversal nodes | 268,435,456 |
| Historical decisions | 65,536 |

The identity-node cap scales with input text: a nominal name opens at most two
scopes per byte (atom and owner), so 128 MiB yields at most 268,435,456 nodes. A
fixed 1,048,576-node cap previously rejected a 17-package application.

Child sections have separate caps: source text 64 MiB, acceptance or compilation
text 32 MiB each, decision section 8 MiB, and source identity/request fields 1
MiB. Counts never reset between targets. Version 2 decisions allocate only the
stored decision vector; strict ordering eliminates duplicate-check scratch.

Owned-storage accounting charges requested vector, string, and box allocations,
typed constructor allowances, stored source binary, and validation scratch,
excluding borrowed input, already-owned values, and allocator overhead. Each
child reports its usage and the lock subtracts it before reading the next. Outer
target and occurrence vectors charge before reservation; compilation decoding
also charges its full text length before copying strings and charges binding,
permission, and class vectors before reserving them. All charges share the
enclosing lock's remaining budget. Occurrence vectors hold at most two entries
per source package. Full-policy construction also bounds source-owner identity
traversal, while compact reading builds no full policy.

`canonical_text_with_limits` enforces the same child accounting so serialization
never exceeds the chosen limits, dropping each rebuilt child before checking the
next without holding a second lock or comparing compiler results.
`canonical_text` uses default limits. This check neither converts rejections
into acceptances nor replaces fresh review. Source fetching and atomic
install/update publication are separate operations.
