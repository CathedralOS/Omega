# Standalone Omega compiler request

The bootstrap compiler and the Omega compiler share this logical request and
observable wire contract. Each can choose its own representations and algorithms.
The [construction contract](../../../bootstrap/CONTRACT.md#source-subjects) defines
which sources the bootstrap compiler must be able to build. The tables below
define the wire encoding independently of Rust compiler objects.

**Incomplete physical specification:** the outer framing, semantic contents,
commitment preimage, validation order, publication rules, outcome frame
layout, coordinate spaces, diagnostic phases, scalar-resource table, the
subject/invocation field/tag tables for named packages,
the assigned `Reject` inventory
below — including the syntax distinction granularity and the checking codes —
and the named `Incomplete` coverage provisions are settled. Refusals publish
frames only once producers record the assigned codes. Neither implementation may
claim a complete interoperable V1 boundary before it implements the semantic
phases over the decoded fields. The [bootstrap board](../../../TASKS_BOOTSTRAP.md#interpreted-variant-and-omega-self-hosting)
tracks work on the two compilers.

## Logical inputs

| Section | Contents |
| --- | --- |
| `OmegaCompilationSubject` | Resolved source graph, explicit selected root and role, requester-local aliases/edges, declaration owners with separate immutable resolutions, and complete build-visible snapshots. Owners may be named packages or content-identified anonymous roots. |
| `OmegaInvocation` | Explicit requested product, canonical target profile, canonical external admissions, and exact subject commitment. |

Bootstrap Alpha tape is an ordinary explicit product, never inferred from a
filename, host, or first discovered entry. Its product tag does not require the
Rust reference compiler to implement Alpha compilation; the
[bootstrap contract](../../../bootstrap/CONTRACT.md#selected-execution-chain)
places that obligation on the bootstrap compiler and the Omega compiler for the Alpha route. Package instances, locks, and source
resolution do not certify compiler artifacts. V1 accepts resolved source, not
preaccepted compiled dependency instances; adding the latter requires an explicit
request-format change, not a zero or omitted row interpreted as acceptance.

[Default builds and anonymous owners](declarations.md#default-builds-and-anonymous-owner-identity)
are part of this logical contract. Source preparation closes and deduplicates
the graph and supplies default configuration for a root without a build file;
the compiler validates the supplied identity inputs, not a catalog of past
compilations. Missing build source must remain distinguishable from a malformed
authored build declaration. Default configuration cannot add ambient dependencies,
authority or executable-entry discovery.

The physical OCREQ v1 package rows below encode only named name/lineage owners;
they do not encode the anonymous-owner record and default-build provenance.
Both compilers require an explicit request extension to support that logical input.
A fabricated name, host-path lineage or repurposed tag cannot identify an anonymous owner.
This wire limitation does not revoke anonymous compilation or require an authored
build file in the language.

External admissions cover the assumptions and authority required by the requested
compilation, including actual build execution. Ordinary artifact production does
not require ecosystem receiving-policy input or claim permission to execute the
result. Explicit receiver admission remains a separate operation under
[service permission](permissions.md#artifact-production-versus-receiver-admission).

When the caller requests component verification, the receiver supplies its
exact accepted assumptions through those canonical external admissions. The
[version 4 lock](../packages/locks.md) carries the consuming project's decisions
on the legacy package route. Staged builds have no plugin-approval input for
ordinary artifact production.
[Build attenuation](component_publication.md#consumer-acceptance-and-build-attenuation)
can only narrow the selected product's accepted ceiling; it cannot manufacture
admissions or replace them with a source-authored digest list. Preserve subject,
profile, occurrence, purpose, and target identity. Product acceptance does not
authorize executing a component during Build. The retired
`Build::accept_component_assumption` call adds no separate request input or
approval channel. This clarifies logical admission ownership, not new physical
wire tags or permission to infer a missing accepted row.

Discovery, retrieval, ambient traversal, and ambient host defaults are outside the
standalone compiler. Compiler-injected build vocabulary belongs to compiler
identity, not host-supplied source. The compiler derives providers, roots,
generated source, subsystem, and optimization choices by admitted build
execution, or the specified default configuration when no build file is selected;
the request cannot supply unvalidated conclusions in their place. See
[build execution](execution.md) for checkpoint, authority, and dependency handoff.
Completed dependencies contribute durable bundles and evidence, not a graph-wide
collection of live half-compiled checkpoints.

## OCREQ v1 framing

| Offset | Encoding |
| --- | --- |
| 0 | Eight identity bytes: `4F 43 52 45 51 01 00 00`. |
| 8 | Little-endian `u32` subject byte length. |
| 12 | Little-endian `u32` invocation byte length. |
| 16 | Exact subject section, then exact invocation section, then exact end. |

There is one flat version. Sections have no independent nested versions.
Before release, format changes update request producers, both compilers and
shared request vectors together. Each revision uses a single encoding. The v1 label is not a pre-release stability promise.
Once released, incompatible representation changes revise the outer version
atomically. Variable bytes are length-framed; tables have explicit counts;
graph indices are zero-based;
variants have assigned numeric tags. Reserved slots are zero, including identity
bytes 6–7. Counts, lengths, indices, and coordinate-producing extents are at most
`INT32_MAX`. Language names use their specified UTF-8 grammar; snapshot paths,
file contents, and link targets are raw bytes. Enum order, serde, pointers,
report fingerprints, and private re-encodings cannot define wire bytes.

## Canonical subject

In OCREQ v1, package rows are strictly ordered by recomputed
`PackageKeyIdentity`. A row contains structural name/lineage, separate exact revision/tree/content
resolution, role, and snapshot. Recompute key identities from structural fields;
a supplied digest does not establish them. Graph references index the validated
table. Dependency rows are ordered by requester index and local alias.

Duplicate, dangling, foreign, unreachable, cyclic, role-inconsistent,
identity-mismatched, and noncanonically ordered rows reject. Alias spelling is
local name-resolution syntax, not package identity; one requester cannot rename
an alias inside another package. [Source acquisition](../packages/sources.md)
defines selection and lineage separately from this encoding.

### Shared package identity

The request carries the same canonical structured source-lineage record used
by package acquisition and package identity. It does not replace that record
with a request-specific origin string or define a second package key. Acquisition
resolves and canonicalizes the source; the standalone compiler decodes the
record and recomputes the same `PackageKeyIdentity` without contacting the
origin. This shares logical fields and identity rules, not a Rust memory layout.

For named packages, only the declared name and canonical lineage determine the
key. Requester-local aliases remain dependency-edge fields; revision, tree and
content identify the exact resolution, not a different lineage. Identical
canonical name/lineage inputs must produce identical keys in package management,
the bootstrap compiler and the Omega compiler. Their canonical identity encoding and hashing must be specified once
and exercised by shared vectors, not independently invented per consumer.

The row's `lineage` field is one length-framed `bytes` value. Its payload is
the package acquisition lineage encoding below. All discriminants occupy one
byte. Each text field uses a little-endian `u32` byte length and canonical
UTF-8 bytes. A digest occupies exactly 32 bytes. Consume the payload exactly.

| Tag | Family | Payload after the tag, in order |
| --- | --- | --- |
| 0 | GitHub | owner, repository |
| 1 | GitLab | repository path |
| 2 | Git | transport byte (0 HTTPS, 1 SSH URL, 2 SCP-like), optional user, host, optional port, repository path |
| 3 | Workspace | workspace identity digest, relative member path |
| 4 | External local | source-context digest, canonical absolute path |
| 5 | Bundled | library digest, directory |

An option starts with a one-byte tag. Zero ends an absent option. One precedes
the user text or the unsigned little-endian two-byte port. Phase 2 rejects an
unknown discriminant at that byte, a missing inner byte at the lineage end,
and trailing bytes at the first extra byte. Canonical source spellings are
checked during semantic validation. The row has no opaque origin-text form.

For a named package, compute BLAKE3 over the following sequence. A hash field
is an eight-byte unsigned big-endian length followed by the value bytes.

1. Append the hash fields `omega-package-key-identity-v1` and the declared package name.
2. Append the family as a hash field using respectively `github`, `gitlab`, `git`,
   `workspace`, `external-local`, or `bundled`.
3. Append the family's fields in table order. Hash each text or raw digest as
   one field. For Git, hash transport as `https`, `ssh-url`, or `scp-like`.
   For each option append a single raw byte 0 or 1, followed when present by
   the hash field. Encode a present port in shortest unsigned decimal ASCII.

Source acquisition defines canonical values for these fields. Both compilers
must recompute the digest from those values. For the declared name `program`,
the following locators yield these keys after canonicalization.

| Locator | Package key (BLAKE3, hexadecimal) |
| --- | --- |
| `https://github.com/example/pkg` | `42be2ebbc6b873a7a921b50fb98f11e61a1b876cc1e5dad7437dd3b8871da6f2` |
| `ssh://git@git.example:2222/org/pkg` | `f4bbd55786769fc5cd7dc84ccdf017db1e7ee6ce55348837c1d05e94524192fa` |

The invocation's subject commitment separately covers the exact wire bytes.

### Source snapshots

Each snapshot is a complete deterministic virtual filesystem. Its closed rows
are directories, regular files with executable state and exact bytes, and
symbolic links with exact target spelling. Validate root directory, parent
closure, unique raw paths, metadata-policy limits, and exact aggregate content.
Rows follow raw-path order. Absence is the complement of the complete set;
direct-child enumeration, lengths, and canonical metadata derive from the rows
and payload. Do not serialize those derived facts a second time.

An external-local canonical path in lineage is identity data only: the compiler
never dereferences it. Ambient environment, clocks, randomness, network state,
or a prior build-operation trace cannot replace snapshot facts. Delegated
filesystem observations and private writable/CoW backing retain their exact
execution context under [staged Build execution](scoped_execution.md#execution-contexts-and-reuse).
Compiler publication captures immutable bytes; a mutable overlay or a library
changeset is not itself a successful product receipt. Retained schemas must preserve
these contexts; old snapshot/facet records must not be reinterpreted as the new
meaning.

### Subject field/tag table

The subject section is one positional field sequence; there are no skipped or
self-delimiting fields. Every `u32` is little-endian and at most `INT32_MAX`.
Every `bytes` field is a `u32` length followed by that many bytes. Every table
is a `u32` count followed by that many rows in the order its rule assigns.
The section layout is:

| Order | Field | Encoding |
| --- | --- | --- |
| 1 | `packages` | `u32` count, then that many package rows |
| 2 | `edges` | `u32` count, then that many dependency edge rows |
| 3 | `root_package` | `u32` index into the package table |
| 4 | `root_role` | `u32` tag: 1 `package`, 2 `application` |

The selected root is a package index plus its role because roots and entry
selection are derived by admitted build execution, not supplied by the
request. The explicit root role must agree with the root row's declared
`role` field; a workspace is never a root role.

Each package row is, in order:

| Order | Field | Encoding |
| --- | --- | --- |
| 1 | `name` | `bytes`, the declared package name |
| 2 | `lineage` | `bytes` containing the [structured source lineage](#shared-package-identity) |
| 3 | `revision` | `bytes`, exact selected revision resolution |
| 4 | `tree` | `bytes`, exact tree resolution |
| 5 | `content` | `bytes`, exact content resolution |
| 6 | `member` | `bytes`, member projection path; empty selects the repository root |
| 7 | `role` | `u32` tag: 1 `package`, 2 `application`; the row's declared role |
| 8 | `snapshot` | `u32` count, then that many snapshot rows |

The declared name and structural lineage supply `PackageKeyIdentity`
recomputation; package rows are ordered by unsigned lexicographic comparison
of its 32 digest bytes. Resolution remains separate. Source canonicalization
is acquisition-owned, but the compiler must decode and validate the canonical
identity structure rather than treating it as unspecified text.

Each snapshot row is, in order:

| Order | Field | Encoding |
| --- | --- | --- |
| 1 | `kind` | `u32` tag: 1 `directory`, 2 `regular_file`, 3 `symbolic_link` |
| 2 | `path` | `bytes`, the row's raw path |
| 3 | payload | `directory`: none; `regular_file`: `u32` `executable` tag (0 or 1) then `bytes` content; `symbolic_link`: `bytes` target |

Each edge row is, in order:

| Order | Field | Encoding |
| --- | --- | --- |
| 1 | `requester` | `u32` index into the package table |
| 2 | `scope` | `u32` tag: 1 `product`, 2 `build` |
| 3 | `alias` | `bytes`, the requester-local alias spelling |
| 4 | `target` | `u32` index into the package table |

Edge rows are ordered by requester index, then local alias, then scope.

### Invocation field/tag table

The invocation section is likewise one positional field sequence:

| Order | Field | Encoding |
| --- | --- | --- |
| 1 | `product` | `u32` tag: 1 `check`, 2 `terminal_artifact`, 3 `native_artifact`, 4 `alpha_bootstrap_tape` |
| 2 | `target_profile` | `bytes`, the canonical target profile name |
| 3 | `admissions` | `u32` count, then that many admission rows |
| 4 | `subject_commitment` | exactly 32 bytes, the binding below |

Each admission row is a `u32` `kind` tag then `bytes` `data`. No admission
kind is assigned yet, so a canonical V1 request's admission table is empty
until this contract gains entries; a present row's unassigned kind rejects at
phase 6 like every other unassigned tag.

Field/tag shape checking is phases 2 and 6: extents, counts, `u32` bounds,
variant/tag membership, and the exact section end. Content rules — name and
alias grammar, package-key recomputation and strict ordering, graph checks,
snapshot row semantics, admission checks, and the commitment binding — remain
in their assigned phases.

The invocation's 32-byte subject commitment is:

```text
BLAKE3("omega.ocreq.subject.blake3.v1\0" || exact subject-section bytes)
```

Validate outer framing and subject canonicality before checking this binding.
The V1 reader recomputes the digest over the received subject bytes and rejects
an invocation paired with a different subject, even within one frame. This
checks that the sections agree. A sender can construct both, so agreement
alone establishes neither who sent the request nor permission to execute it.
Package-key validation still applies.

## Outcomes

Compilation preserves four outcome distinctions:

| Outcome | Meaning for the requested product |
| --- | --- |
| `Complete` | Every requested artifact is produced and validated. |
| `Reject` | Invalid request/evidence, violated checking/admission rules, or an established violation of a required guarantee. Name which subject failed. |
| `Incomplete` | A named resource/search limit or unsupported valid case prevents completion; no claim that the unproved conclusion is false. |
| `InternalFailure` | A compiler/checker malfunction or violated implementation invariant; no artifact authority. |

Failure to find a proof is not proof of falsehood. Rejecting a submitted proof
does not refute its conclusion. Failure to admit assumptions does not refute
the theorem either. Contradictory branch premises may legitimately discharge an
unreachable path; inconsistent admitted axioms may derive falsehood. Neither is
automatically an implementation failure. Diagnostics distinguish failed source
checking, invalid proof, unavailable evidence and receiving-policy refusal.

These semantic outcomes do not invent new wire tags or host exit codes. The
halt tags and failure frames below represent them for this request; another
consumer follows its owning interface.

### Unproved goal form publication

Named decision: `unproved-goal-form-publication`, settled 2026-11-11.

When the prover has no rule for a required proof goal's form, the compiler
reports `Incomplete` and identifies the obligation it could not prove; the
truth of that obligation is undecided. A supported goal that cannot be
established from the program's stated premises reports `Reject`;
exhausting a named proof-search provision reports that provision's
`Incomplete` code instead.

The unsupported-form case uses the dedicated scalar-resource code 36,
`coverage_proof_goal_forms`, with limit 0, requested amount 1 and coordinate
space 3 (internal row), naming the obligation left unproved. It uses the
existing `Incomplete` halt tag and OCOUT frame, not a new outcome or exit
code. No checked artifact publishes while a required obligation is unproved.
This diagnostic does not relax the
[required automatic-discharge floor](../proofs/contracts.md#required-automatic-discharge).

## Validation and failures

Validate identity/reserved bytes, encoded high bits, and exact end before any
ceiling. Compare each length against the remaining extent subtractively; never
form a potentially trapping `16 + subject_length + invocation_length` sum.
A short stream declaring a huge body rejects; an exact huge frame may exceed a
provision. Then validate capacities, fields, package identities/order, graph,
snapshots, admissions, and commitment before source tokenization and build work.

| Halt tag | Outcome | Publication |
| --- | --- | --- |
| 0 | `Complete` | Unwrapped requested artifact. |
| 1 | `Reject` | Invalid/noncanonical request or ordinary source/build/checking refusal. |
| 2 | `Incomplete` | Named private provision exceeded; no verdict on unexamined source. |
| 3 | `InternalFailure` | Compiler malfunction or implementation-invariant violation after input admission; no artifact authority. |

Every failure publishes only its closed OCOUT frame, never an artifact prefix.

Search exhaustion is `Incomplete`, an invalid certificate is `Reject`, and
deriving a contradiction from admitted logical premises is not by itself
`InternalFailure`.

The failure frame's eight-byte identity is `FF 4F 43 4F 55 54 01 00`; its common header is 40
bytes. Its outcome must match the halt tag. The assigned common-header layout is:

| Offset | Encoding |
| --- | --- |
| 0 | Eight identity bytes: `FF 4F 43 4F 55 54 01 00`. |
| 8 | Outcome tag `u8`; equals the process halt value. |
| 9 | Coordinate space `u8`, from the assigned table below. |
| 10 | Two reserved zero bytes. |
| 12 | Outcome code, little-endian `u32`. |
| 16 | Primary coordinate, little-endian `u64`. |
| 24 | Selected limit, little-endian `u64`. |
| 32 | Requested amount, little-endian `u64`. |

Each outcome tag owns an independent code table. `Reject` codes name
request/source refusals; `Incomplete` codes are the scalar-resource table
below; `InternalFailure` codes name named invariant violations. Assigned codes
so far:

| Tag | Code | Name | Space | Coordinate | Limit/requested |
| --- | --- | --- | --- | --- | --- |
| 1 `Reject` | 1 | `malformed_request` | 1 request | first missing, incorrect, or trailing request byte under the validation order | zero/zero |
| 1 `Reject` | 2 | `invalid_utf8` | 4 canonical source | first byte of the malformed scalar's retained span | zero/zero |
| 1 `Reject` | 3 | `outside_lexical_profile` | 4 canonical source | first byte of the rejected spelling | zero/zero |
| 1 `Reject` | 4 | `unterminated_block_comment` | 4 canonical source | first byte of the comment's opening `/*` | zero/zero |
| 1 `Reject` | 5 | `unterminated_string_literal` | 4 canonical source | first byte of the string's opening quote | zero/zero |
| 1 `Reject` | 6 | `unterminated_string_escape` | 4 canonical source | first byte of the enclosing string's opening quote | zero/zero |
| 1 `Reject` | 7 | `unsupported_escape` | 4 canonical source | first byte of the escape sequence | zero/zero |
| 1 `Reject` | 8 | `unterminated_hex_escape` | 4 canonical source | first byte of the escape sequence | zero/zero |
| 1 `Reject` | 9 | `invalid_hex_escape_digit` | 4 canonical source | first byte of the offending digit | zero/zero |
| 1 `Reject` | 10 | `duplicate_name` | 4 canonical source | first byte of the later declaration's name span | zero/zero |
| 1 `Reject` | 11 | `missing_entry` | 0 none | zero | zero/zero |
| 1 `Reject` | 12 | `integer_literal_out_of_range` | 4 canonical source | first byte of the refused literal | zero/zero |
| 1 `Reject` | 13 | `expected_path_member` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 14 | `expected_path_separator_or_semicolon` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 15 | `expected_data_name` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 16 | `expected_data_body` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 17 | `expected_data_property` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 18 | `expected_data_property_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 19 | `expected_data_member_or_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 20 | `expected_data_case_name` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 21 | `expected_data_case_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 22 | `expected_data_payload_field_or_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 23 | `expected_data_field_colon` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 24 | `expected_data_field_type` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 25 | `expected_data_field_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 26 | `expected_type_domain` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 27 | `expected_type_range_operator` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 28 | `expected_type_range_bound` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 29 | `expected_type_range_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 30 | `expected_array_element_type` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 31 | `expected_array_separator_or_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 32 | `expected_array_length` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 33 | `expected_array_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 34 | `expected_reference_lifetime` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 35 | `expected_unit_type_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 36 | `expected_machine_parameter_or_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 37 | `expected_machine_parameter` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 38 | `expected_machine_parameter_colon` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 39 | `expected_machine_parameter_type` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 40 | `expected_machine_parameter_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 41 | `expected_machine_return_type` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 42 | `expected_machine_return_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 43 | `expected_machine_body` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 44 | `expected_machine_body_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 45 | `expected_expression_path_member` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 46 | `expected_call_path_tail` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 47 | `expected_call_argument` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 48 | `expected_call_argument_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 49 | `expected_call_semicolon` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 50 | `expected_assignment_value` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 51 | `expected_assignment_semicolon` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 52 | `expected_static_argument` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 53 | `expected_static_argument_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 54 | `expected_static_call_open` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 55 | `expected_struct_literal_field_or_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 56 | `expected_struct_literal_field_colon` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 57 | `expected_struct_literal_value` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 58 | `expected_struct_literal_field_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 59 | `expected_state_name` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 60 | `expected_state_body` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 61 | `expected_transition_subject` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 62 | `expected_transition_arm` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 63 | `expected_transition_arrow` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 64 | `expected_transition_target` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 65 | `expected_transition_target_open` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 66 | `expected_transition_target_close` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 67 | `expected_satisfies_trait` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 68 | `expected_satisfies_requirement` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 69 | `expected_external_binding` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 70 | `expected_external_leaf_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 71 | `expected_reach_service` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 72 | `expected_termination_by` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 73 | `expected_termination_subject` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 74 | `expected_termination_arrow` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 75 | `expected_termination_view` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 76 | `expected_termination_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 77 | `expected_indexed_index` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 78 | `expected_indexed_range_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 79 | `expected_indexed_tail` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 80 | `expected_local_data_name` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 81 | `expected_local_data_colon` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 82 | `expected_local_data_type` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 83 | `expected_local_data_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 84 | `expected_local_data_initial_value` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 85 | `expected_cast_type` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 86 | `expected_cast_domain` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 87 | `expected_cast_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 88 | `expected_membership_domain` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 89 | `expected_membership_end` | 4 canonical source | first byte of the retained diagnostic span | zero/zero |
| 1 `Reject` | 90 | `unresolved_call_target` | 4 canonical source | first byte of the call's unresolved target name | zero/zero |
| 1 `Reject` | 91 | `call_arity_mismatch` | 4 canonical source | first byte of the refused call | zero/zero |
| 1 `Reject` | 92 | `unresolved_state_target` | 4 canonical source | first byte of the transition's unresolved target name | zero/zero |
| 1 `Reject` | 93 | `transition_arity_mismatch` | 4 canonical source | first byte of the refused transition row | zero/zero |
| 1 `Reject` | 94 | `missing_state_terminal` | 4 canonical source | first byte of the state name; the machine declaration start for the generated entry state | zero/zero |
| 1 `Reject` | 95 | `uncovered_transition_subject` | 4 canonical source | first byte of the transition block | zero/zero |
| 1 `Reject` | 96 | `arithmetic_result_out_of_range` | 4 canonical source | first byte of the refused operator | zero/zero |
| 1 `Reject` | 97 | `arithmetic_operand_out_of_domain` | 4 canonical source | first byte of the refused operator | zero/zero |
| 3 `InternalFailure` | 1 | `invariant_violation` | 3 internal row | implementation-owned row identity | zero/zero |

`Reject` outcomes carry zero limit and requested fields. `InternalFailure`
outcomes likewise carry zero limit and requested; the coordinate identifies an
implementation-owned internal row, not a source or request offset. The lexical
inventory above is complete: every lexical refusal names one of codes 2–9 at
the first byte of its retained diagnostic span under canonical-source
coordinates, and codes 10–12 name the declaration, entry, and literal
refusals.

Codes 13–89 are the syntax `Reject` inventory. Its distinction granularity is
the expected grammar element: each code names the grammar-terminal element the
input failed to supply — a language-level distinction any conforming parser
produces, not an implementation's private parse state. Every syntax refusal
names one of codes 13–89 at the first byte of the retained diagnostic span
under canonical-source coordinates (source extent for a refusal at end of
input). The row order groups grammar regions — path; data declaration; type
syntax; machine declaration; expression and call; assignment and static call;
struct literal; nested machine and transition; clause and binding; termination;
indexed expression; local data; cast and membership — it is not an enum-order
re-encoding.

Codes 90–97 are the remaining checking `Reject` codes: `unresolved_call_target`
and `call_arity_mismatch` cover machine-call target resolution and argument
count on both statement calls and terminal calls; `unresolved_state_target`
and `transition_arity_mismatch` cover the same on transition rows;
`missing_state_terminal` is a migration-era diagnostic name for a body that
cannot reach its declared result. These state-specific diagnostic identifiers
must migrate with the unified machine checking path; they do not retain a source
`state` construct. `uncovered_transition_subject` names a subjectful transition
block whose folded subject matches no arm; `arithmetic_result_out_of_range`
names a folded operator result unrepresentable in the declared carrier;
`arithmetic_operand_out_of_domain` names an operand outside the operator's
domain — a zero divisor or a shift count at or above the carrier width.
Coordinates follow the selection rule below: declaration start for
declaration failures, the refused name, call, transition row, or operator for
these failures, source extent for EOF. Diagnostics beyond this inventory
stay unpublished until the table assigns them.

Coordinate spaces:

| Space | Meaning | `u64` coordinate | Tail |
| --- | --- | --- | --- |
| 0 | none | zero | none |
| 1 | OCREQ request | request byte offset | none |
| 2 | emitted artifact | artifact byte offset | none |
| 3 | internal row | implementation-owned row identity | none |
| 4 | canonical Omega source | source byte offset | eight bytes |

Coordinate space 4 alone appends eight bytes: little-endian `u32` canonical
package and source-unit ordinals; the header's `u64` coordinate holds the
source byte offset. Other spaces have no tail. The frame's total extent is
exactly 40 bytes for spaces 0–3 and exactly 48 bytes for space 4; any other
extent is noncanonical. Space 0 requires a zero coordinate; spaces other than
4 require zero tail ordinals in the producing record and emit no tail bytes.
Unknown codes, illegal code/coordinate pairs, nonzero reserved slots, and
noncanonical tails reject.

Select diagnostics by fixed phase, then request-byte offset for framing, or
canonical package/source-unit order and byte offset for source. The fixed
phases, in selection order, are:

| Phase | Stage |
| --- | --- |
| 0 | request framing: identity, reserved bytes, encoded high bits, section extents, exact end |
| 1 | capacities: declared section extents and table-count provisions |
| 2 | subject fields: per-row field/tag shape |
| 3 | package identities and strict ordering |
| 4 | dependency graph: indices, duplicates, dangling, unreachable, cyclic, role, alias |
| 5 | snapshots: VFS row order, parent closure, unique paths, metadata limits, content |
| 6 | invocation fields: product, target profile, admission structure |
| 7 | admissions: canonical external-admission checks |
| 8 | subject commitment: the 32-byte binding above |
| 9 | lexical |
| 10 | syntax |
| 11 | checking |
| 12 | product lowering and emission |

A phase is a diagnostic-selection order, not a serialized frame field. An
`Incomplete` or `InternalFailure` outcome belongs to the phase whose check
produced it. Use the first
byte of the primary retained span: declaration start for declaration failures,
token/expression start for those failures, source extent for EOF. A generated
unit failure uses a generated-source reason anchored at the request-resolvable
authored handoff of the [Product source view](execution.md#generated-source-boundary).
Local diagnostics may show the generated file's logical path and internal
offset. Only a source actually present in the incoming request has a request
source ordinal.

Each private capacity has one named scalar resource and one `(limit, requested)`
pair. Public limits, requested amounts, and primary coordinates lie in
`0..INT32_MAX`; their physical `u64` high words are zero. Every selected limit is
strictly below `INT32_MAX`. Publish nonnegative quantities as
`min(exact quantity, INT32_MAX)`, independent of the selected limit.
Epsilon uses `Exact(nonnegative i32) | Overflowed` with pre-operation checks;
Omega may compute wider exact values and normalize only at publication.

The scalar-resource table assigns one `Incomplete` code per named private
provision, whether a capacity or a coverage limitation:

| Code | Resource | Limit | Space | Coordinate |
| --- | --- | --- | --- | --- |
| 1 | `request_subject_bytes` | 67,108,864 | 1 request | subject length field, request offset 8 |
| 2 | `request_invocation_bytes` | 1,048,576 | 1 request | invocation length field, request offset 12 |
| 3 | `parser_roots` | 4,096 | 4 canonical source | first byte of the refused root |
| 4 | `parser_states` | 4,096 | 4 canonical source | first byte of the refused state |
| 5 | `parser_path_members` | 16,384 | 4 canonical source | first byte of the refused member |
| 6 | `parser_data_members` | 16,384 | 4 canonical source | first byte of the refused member |
| 7 | `parser_type_nodes` | 16,384 | 4 canonical source | first byte of the refused type |
| 8 | `parser_type_depth` | 128 | 4 canonical source | first byte of the refused type |
| 9 | `parser_expression_depth` | 128 | 4 canonical source | first byte of the refused construct |
| 10 | `parser_statements` | 16,384 | 4 canonical source | first byte of the refused statement |
| 11 | `parser_expressions` | 16,384 | 4 canonical source | first byte of the refused expression |
| 12 | `tape_payload_bytes` | 16,777,212 | 2 emitted artifact | payload offset at refusal |
| 13 | `tape_fixups` | 1,864,134 | 2 emitted artifact | instruction start of the refused fixup |
| 14 | `tape_labels` | 16,777,212 | 2 emitted artifact | payload offset at allocation |
| 15 | `coverage_source_forms` | 0 | 4 canonical source | first byte of the unretained source span; source extent at end of input |
| 16 | `coverage_non_machine_roots` | 0 | 4 canonical source | first byte of the refused root declaration |
| 17 | `coverage_machine_headers` | 0 | 4 canonical source | first byte of the refused machine declaration |
| 18 | `coverage_entry_signatures` | 0 | 4 canonical source | first byte of the machine declaration |
| 19 | `coverage_state_signatures` | 0 | 4 canonical source | first byte of the machine declaration |
| 20 | `coverage_statement_forms` | 0 | 4 canonical source | first byte of the refused statement |
| 21 | `coverage_call_forms` | 0 | 4 canonical source | first byte of the refused call |
| 22 | `coverage_expression_forms` | 0 | 4 canonical source | first byte of the refused expression span |
| 23 | `coverage_transition_forms` | 0 | 4 canonical source | first byte of the refused transition row |
| 24 | `coverage_empty_subject` | 0 | 0 none | zero |
| 25 | `coverage_request_semantics` | 0 | 0 none | zero |
| 26 | `request_staging_bytes` | 65,536 | 1 request | first request byte the entry could not stage |
| 27 | `proof_search_roster_rounds` | 128 | 3 internal row | identity of the obligation left unproved |
| 28 | `proof_search_candidate_work` | 65,536 | 3 internal row | identity of the obligation left unproved |
| 29 | `proof_search_cyclic_guarantee_work` | 4,096 | 3 internal row | identity of the obligation left unproved |
| 30 | `proof_search_result_guarantee_work` | 4,096 | 3 internal row | identity of the obligation left unproved |
| 31 | `proof_search_divisor_definition_visits` | 128 | 3 internal row | identity of the obligation left unproved |
| 32 | `proof_search_divisor_search_depth` | 32 | 3 internal row | identity of the obligation left unproved |
| 33 | `proof_search_divisor_computed_joins` | 8 | 3 internal row | identity of the obligation left unproved |
| 34 | `proof_obligation_identities` | 65,536 | 3 internal row | identity of the obligation left unproved |
| 35 | `proof_search_integer_certificate_work` | 65,536 | 3 internal row | identity of the obligation left unproved |
| 36 | `coverage_proof_goal_forms` | 0 | 3 internal row | identity of the obligation whose form the prover has no rule for |
| 37 | `proof_search_goal_steps` | 100,000 | 3 internal row | identity of the obligation left unproved |

Code 36 is a coverage provision, not a proof-search budget. Its requested
amount is 1 for the unsupported obligation named by its coordinate. Raising
a search limit does not supply a missing rule. Do not reuse a source-form or
proof-search code for this case; see
[unproved goal form publication](#unproved-goal-form-publication).

Codes 27–35 are the optional proof-search provisions of the lowering stage.
`proof_search_roster_rounds` bounds the scalar block-invariant pass's
aggregate whole-module discovery and proof rounds;
`proof_search_candidate_work` bounds the shared candidate-transport pool the
pass's field-bound and join producers draw from;
`proof_search_cyclic_guarantee_work` bounds the cyclic-guarantee
strengthening pass's separate transport pool;
`proof_search_result_guarantee_work` bounds candidate discovery and equation
transport for optional scalar result relations. The three
`proof_search_divisor_*` provisions bound one integer certificate search's
direct-add conjunction derivation: shared definition visits, nested operand
depth, and add-of-adds certificate joins, each of which nests one bound
certificate. `proof_obligation_identities` bounds the fresh obligation
identities one optional pass mints above the module's registered identities
for its proposals' arrivals and guarantee clauses; reaching the end of the
nonzero identity space declines the same resource.
`proof_search_integer_certificate_work` bounds modeled scope-row work across
one complete canonical or relaxed integer certificate search, including nested
implication and endpoint queries. Each uncached search charges the number of
assumptions and axioms in its scope, with a minimum charge of one. Recursive
searches share that allowance; proof memos are partitioned by invocation so
worker history cannot grant extra work or preserve an exhausted refusal.
A refusal names the obligation
left unproved — an internal row identity — as its coordinate and reports
the declined draw as `requested`: one past the provisioned limit for a unit
draw, or the refused amount for a bulk check. A decline is a search bound,
not a disproof of the module: the unproved obligation publishes
`Incomplete`, and no artifact carrying the request may publish `checked`.

`proof_search_goal_steps` (code 37) bounds one required goal's proof search:
a step for each goal it starts and one for each known fact a case branch
prepares again. Once one machine's checking has spent a full limit on goals
that ran out, each later goal in that machine has 8,192 steps, and the
refusal reports that selected limit. Its coordinate is the obligation left
unproved and its requested amount is one past the selected limit.

The request-extent provisions bound the declared subject and invocation
section lengths; both sit inside the fixed request header and are checked at
phase 1 after complete framing, before either section is interpreted. The
parser capacities bound the fixed tables of the Epsilon implementation. Source depth and length are bounded only by memory and time;
exhausting either publishes `Incomplete` naming the exhausted resource, never a
host stack overflow. The tape capacities bound the emitted artifact's payload and
relocation records; their coordinates are payload-relative byte offsets.
Codes 15–25 are coverage provisions, not capacities: each names a
valid-Omega construct family unavailable under the compiler's provision.
Their limit is 0, indicating no provision for that family, and the
requested amount is the refused occurrence count (one refused construct), or
zero for `coverage_empty_subject`, which reports a subject with no compilable
root declaration. `coverage_source_forms` names source
shapes outside the parser's provision; the other codes identify checking coverage:
non-machine roots, machine header forms, entry and authored-state signatures,
non-call statement kinds, call shapes (explicit value and static arguments),
expression forms (unsupported operators and literal spellings), and
transition forms (subjectless coverage requiring proof beyond a wildcard or
literal `true`, guard/subject class mismatches, post-block statements, and mixed
subjects within a block). `coverage_request_semantics` names the request
boundary's unavailable semantic phases — package-key recomputation,
canonical ordering, graph resolution, snapshot materialization, admission
verification, and commitment — for a request that survives phases 0, 1, 2,
and 6 complete and well-formed: the refusal carries no coordinate and no
requested amount because the provision covers the whole decoded request, not
one field inside it.

`request_staging_bytes` names the OCREQ request entry's private staging
capacity: the entry buffers the request stream before interpreting it, and a
request longer than 65,536 bytes is an `Incomplete` resource refusal anchored
in request space at the first byte that could not be staged (offset 65,536),
with `requested` set to the request's full observed length. The bound is an
entry implementation provision, not a contract limit — the contract's
`request_subject_bytes` and `request_invocation_bytes` rows still bound the
declared sections.

Resource names, limits, and coordinate rules in this table are the same for
both implementations; a private capacity not represented here is added by
extending the table, never by reusing another resource's code.

Both compilers use the same diagnostic selection under the same profile.
A bootstrap compiler may implement the subset needed to compile the actual
Omega compiler sources. It must preserve the specified semantics of each
supported facility. An unsupported valid construct returns the applicable
named `Incomplete` provision. A construct count can use limit zero and its
actual positive requested count. A refusal produces no artifact.

A [completed construction](../../../bootstrap/CONTRACT.md#refinement-and-admission)
runs the resulting Omega compiler on its own sources and reproduces the build
under the declared profile. Agreement on request outcomes alone cannot
establish that result.

Closed tables are checked projections of constants embedded independently in
the offline compilers, never runtime host sidecars. Completion requires matching
exact/adjacent vectors, unknown-tag rejection, phase selection, bounded
arithmetic, and Complete-only publication controls as well as all assigned tables.
