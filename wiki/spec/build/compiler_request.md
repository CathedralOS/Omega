# Standalone Omega compiler request

The bootstrap compiler and the Omega compiler share this logical request and observable wire format, while choosing their own internal representations and algorithms. The [construction contract](../../../bootstrap/CONTRACT.md#source-subjects) lists which sources the bootstrap compiler must build. The tables below specify the wire encoding independently of any compiler's internal types.

Both compilers must run all semantic validation phases over the decoded fields and return a refusal frame carrying the assigned diagnostic code on failure.

[Chi interchange](../chi/chi.md#storage-and-interchange) is a separate
product compiler input. It adds no fields or alternative source payloads
to OCREQ. A bootstrap compiler need not consume Chi.

## Logical inputs

| Section | Contents |
| --- | --- |
| `OmegaCompilationSubject` | Resolved source graph, selected root and role, requester-local aliases/edges, declaration owners with separate immutable resolutions, and complete build-visible snapshots. Owners may be named packages or content-identified anonymous roots. |
| `OmegaInvocation` | Requested product, canonical target profile, canonical external admissions, and exact subject commitment. |

Bootstrap Alpha tape is an explicit requested product—never inferred from a filename, host, or first entry. Its product tag does not require a host reference compiler to compile Alpha; the [bootstrap contract](../../../bootstrap/CONTRACT.md#selected-execution-chain) assigns Alpha compilation to the bootstrap compiler and the Omega compiler. Package instances, locks, and source resolution never certify compiler artifacts: the request supplies resolved source, and an empty or omitted row never implies acceptance of a compiled dependency.

[Default builds and anonymous owners](declarations.md#default-builds-and-anonymous-owner-identity) belong to this logical contract. Source preparation closes and deduplicates the graph and provides default configuration when a root has no build file; the compiler validates those identity inputs rather than a catalog of past builds. Missing build source must stay distinguishable from malformed build declarations, and default configuration cannot inject ambient dependencies, authority, or executable-entry discovery.

Package rows distinguish named and anonymous owners independently of Build selection. A named dependency without a local Build keeps its package key. An anonymous root has no name, acquisition lineage, or sender-chosen owner key.

External admissions cover the assumptions and authority the requested compilation needs, including build execution. Ordinary artifact production needs no ecosystem receiving policy and claims no execution permission; receiver admission stays a separate step under [service permission](permissions.md#artifact-production-versus-receiver-admission).

For [external installation conditions](external_roots.md#external-installation-conditions),
the compiler derives the conditional requirements from the selected boundary
contracts. The receiver supplies its acceptance to the separate deployment
compatibility check. Neither step needs an OCREQ admission kind. A request
with zero admissions can produce a conditional artifact and conveys no
acceptance of its launch conditions.

When verifying a component, the receiver passes its accepted assumptions through those canonical external admissions. For lock-managed projects, the [version 4 lock](../packages/locks.md) carries the consuming project's decisions; staged builds take no plugin-approval input for ordinary artifact production. [Build attenuation](component_publication.md#consumer-acceptance-and-build-attenuation) can only tighten the product's accepted ceiling—never manufacture admissions or swap them for a source digest list—while keeping subject, profile, occurrence, purpose, and target identity intact. Accepting a product does not authorize running a component during Build.

Discovery, fetching, ambient filesystem walks, and host defaults sit outside the standalone compiler. Compiler-injected build vocabulary is part of compiler identity rather than host-supplied source. The compiler derives providers, roots, generated source, subsystem, and optimizations by running the admitted build (or the default configuration when no build file is selected); the request cannot supply unvalidated conclusions instead. See [build execution](execution.md) for checkpoints, authority, and dependency handoff. Finished dependencies supply durable bundles and evidence rather than live half-compiled checkpoints.

## OCREQ v1 framing

| Offset | Encoding |
| --- | --- |
| 0 | Eight identity bytes: `4F 43 52 45 51 01 00 00`. |
| 8 | Little-endian `u32` subject byte length. |
| 12 | Little-endian `u32` invocation byte length. |
| 16 | Exact subject section, then exact invocation section, then exact end. |

OCREQ uses one flat version with no nested section versions. Pre-release format changes update request producers, both compilers, and shared test vectors together; post-release breaking changes bump the outer version atomically. Variable bytes are length-framed, tables carry explicit counts, graph indices are zero-based, variants use assigned numeric tags, and reserved slots (including identity bytes 6–7) are zero. Counts, lengths, indices, and coordinate-producing extents must not exceed `INT32_MAX`. Language names follow their UTF-8 grammar, while snapshot paths, file contents, and link targets are raw bytes. Never derive wire bytes from enum order, serde, pointers, report fingerprints, or private encodings.

## Canonical subject

Named rows are ordered strictly by recomputed `PackageKeyIdentity`, followed by the anonymous root when present. Each named row carries structural name and lineage and separate exact revision/tree/content resolution. All rows carry Build provenance, role and snapshot. Recompute key identities from structural fields—never trust a supplied digest. Graph edges index the validated package table and are ordered by requester index and local alias.

Reject duplicate, dangling, foreign, unreachable, cyclic, role-inconsistent, identity-mismatched, or misordered rows. An alias is local name-resolution syntax, not package identity, so one requester cannot rename another package's alias. [Source acquisition](../packages/sources.md) defines selection and lineage separately from this encoding.

### Shared package identity

The request carries the exact structured source-lineage record used by package acquisition and identity, rather than a request-specific origin string or second package key. Acquisition resolves and canonicalizes the source; the standalone compiler decodes the record and recomputes the same `PackageKeyIdentity` offline. This shares logical fields and identity rules, not an implementation memory layout.

For named packages, only the declared name and canonical lineage determine the key; requester-local aliases live on dependency edges, while revision, tree, and content identify exact resolution. Identical canonical name/lineage inputs must yield identical keys across package management, the bootstrap compiler, and the Omega compiler—defined once and checked by shared vectors.

Each named row's `lineage` field is a length-framed `bytes` payload using the encoding below. Discriminants are one byte, text fields are little-endian `u32` length plus canonical UTF-8 bytes, digests are 32 bytes, and the decoder must consume the payload with no leftover bytes:

| Tag | Family | Payload after the tag, in order |
| --- | --- | --- |
| 0 | GitHub | owner, repository |
| 1 | GitLab | repository path |
| 2 | Git | transport byte (0 HTTPS, 1 SSH URL, 2 SCP-like), optional user, host, optional port, repository path |
| 3 | Workspace | workspace identity digest, relative member path |
| 4 | External local | source-context digest, canonical absolute path |
| 5 | Bundled | library digest, directory |

Optional fields begin with a one-byte tag: 0 means absent; 1 precedes the user string or unsigned little-endian two-byte port. Phase 2 rejects unknown discriminants at that byte, missing bytes at the lineage end, and trailing bytes at the first extra byte. Semantic validation checks canonical spellings. No opaque origin-text form exists.

For a named package, compute BLAKE3 over these fields (each hash field is an eight-byte unsigned big-endian length followed by its value bytes):

1. Hash `omega-package-key-identity-v1` and the declared package name.
2. Hash the family name: `github`, `gitlab`, `git`, `workspace`, `external-local`, or `bundled`.
3. Hash the family's fields in table order—each text or raw digest as one field. For Git, hash transport as `https`, `ssh-url`, or `scp-like`. For each option, append one raw byte (0 or 1), followed when 1 by its hash field, encoding a present port in shortest unsigned decimal ASCII.

Both compilers recompute the digest from canonical acquisition values. For package name `program`, these locators produce:

| Locator | Package key (BLAKE3, hexadecimal) |
| --- | --- |
| `https://github.com/example/pkg` | `42be2ebbc6b873a7a921b50fb98f11e61a1b876cc1e5dad7437dd3b8871da6f2` |
| `ssh://git@git.example:2222/org/pkg` | `f4bbd55786769fc5cd7dc84ccdf017db1e7ee6ce55348837c1d05e94524192fa` |

The invocation's subject commitment separately hashes the exact wire bytes.

### Source snapshots

Each snapshot is a deterministic virtual filesystem whose closed rows are directories, regular files (with executable flag and raw bytes), and symlinks (with exact target bytes), sorted in raw-path order. Validate the root directory, parent closure, unique raw paths, metadata limits, and exact aggregate content. Absence is the complement of the present set; derive child listings, lengths, and canonical metadata from the rows rather than serializing them twice.

An external-local path in lineage is identity data only—the compiler never dereferences it. Ambient environment variables, clocks, randomness, network state, and prior build traces can never replace snapshot facts. Delegated filesystem observations and private writable/CoW backing keep their execution context under [staged Build execution](scoped_execution.md#execution-contexts-and-reuse). Publication captures immutable bytes—mutable overlays and library changesets are not product receipts—and retained schemas must keep these contexts without reinterpreting old snapshot records.

### Subject field/tag table

The subject section is a flat positional sequence with no skipped or self-delimiting fields. Every `u32` is little-endian and at most `INT32_MAX`; every `bytes` field is a `u32` length plus raw bytes; every table is a `u32` count plus rows in canonical order:

| Order | Field | Encoding |
| --- | --- | --- |
| 1 | `packages` | `u32` count, then that many package rows |
| 2 | `edges` | `u32` count, then that many dependency edge rows |
| 3 | `root_package` | `u32` index into the package table |
| 4 | `root_role` | `u32` tag: 1 `package`, 2 `application` |

The root is a package index plus role because Build execution—not the request—selects roots and entries. `root_role` must match the root package row's `role`; a workspace is never a root role.

Each package row encodes:

| Order | Field | Encoding |
| --- | --- | --- |
| 1 | `owner` | `u32` 1 named, 2 anonymous |
| 2 | `build` | `u32` 1 local, 2 default |
| 3 | `core` | 32 bytes identifying the exact applicable core snapshot |
| 4 | `default_revision` | only for default Build, 32 bytes identifying the admitted core default source |
| 5 | `identity` | named only, the six fields below, absent for anonymous |
| 6 | `role` | `u32` 1 package, 2 application |
| 7 | `snapshot` | `u32` count, then that many snapshot rows |

The named identity consists of six consecutive `bytes` fields in order. They carry the declared `name`, [structured lineage](#shared-package-identity), exact `revision`, `tree`, `content` and `member` projection (empty for repository root). Order named rows strictly by recomputed package key. All references to a key share one row and one resolution. Distinct aliases and purposes stay on edges. Only the selected root may be anonymous and it follows the named rows. No edge can target it.

Local Build requires a regular `build.omg` at the snapshot root. Any entry there precludes default selection, even an invalid declaration or a non-file. Default selection carries the exact toolchain revision, never synthetic user source. Reject zero revisions and a default revision equal to the core snapshot identity. Verify these inputs against admitted toolchain content before execution.

For the anonymous row derive the [content owner](declarations.md#default-builds-and-anonymous-owner-identity) using the existing `OMEGA-ANONYMOUS-CONTENT-OWNER-V1` record. Use the captured entries below the root directory, the resolved outgoing edges in purpose then alias order with exact target keys and resolutions, and the sorted set of core, applicable default and other admitted semantic revisions. Graph indices, root role, target and private Build activation never enter this record.

Each snapshot row encodes:

| Order | Field | Encoding |
| --- | --- | --- |
| 1 | `kind` | `u32` tag: 1 `directory`, 2 `regular_file`, 3 `symbolic_link` |
| 2 | `path` | `bytes`, the row's raw path |
| 3 | payload | `directory`: none; `regular_file`: `u32` `executable` tag (0 or 1) then `bytes` content; `symbolic_link`: `bytes` target |

Each edge row encodes (ordered by `requester`, then `alias`, then `scope`):

| Order | Field | Encoding |
| --- | --- | --- |
| 1 | `requester` | `u32` index into the package table |
| 2 | `scope` | `u32` tag: 1 `product`, 2 `build` |
| 3 | `alias` | `bytes`, the requester-local alias spelling |
| 4 | `target` | `u32` index into the package table |

### Invocation field/tag table

The invocation section is also a positional sequence:

| Order | Field | Encoding |
| --- | --- | --- |
| 1 | `product` | `u32` tag: 1 `check`, 2 `terminal_artifact`, 3 `native_artifact`, 4 `alpha_bootstrap_tape` |
| 2 | `target_profile` | `bytes`, the canonical target profile name |
| 3 | `admissions` | `u32` count, then that many admission rows |
| 4 | `subject_commitment` | exactly 32 bytes, the binding below |

Each admission row is a `u32` `kind` tag plus `bytes` `data`. OCREQ v1 assigns no admission kinds, so encode count 0; phase 6 rejects any unassigned kind.

Phases 2 and 6 check field and tag shapes: extents, counts, `u32` limits, valid tags, and exact section end. Content checks—name/alias grammar, package-key recomputation and ordering, graph validation, snapshot rules, admission checks, and subject commitment—run in their assigned phases.

The 32-byte subject commitment is:

```text
BLAKE3("omega.ocreq.subject.blake3.v1\0" || exact subject-section bytes)
```

Validate outer framing and subject canonicality before checking this binding. Recompute the digest over the received subject bytes and reject any mismatch, even inside one frame. This checks only that both sections agree—since a sender constructs both, it proves neither sender identity nor execution permission. Package-key validation still applies.

## Outcomes

Compilation produces one of four distinct outcomes:

| Outcome | Meaning for the requested product |
| --- | --- |
| `Complete` | Every requested artifact was produced and validated. |
| `Reject` | Invalid request/evidence, violated checking/admission rule, or proved violation of a guarantee; names the failing subject. |
| `Incomplete` | A named resource/search limit or unsupported valid case blocked completion, without claiming the unproved goal is false. |
| `InternalFailure` | Compiler/checker bug or broken internal invariant; produces no artifact authority. |

Failing to find a proof, rejecting a submitted proof, or failing to admit assumptions never refutes a theorem. Contradictory branch premises can legitimately discharge dead paths, and inconsistent admitted axioms can derive falsehood—neither is automatically an internal failure. Diagnostics keep source-checking failures, invalid proofs, missing evidence, and receiver-policy refusals distinct.

These semantic outcomes add no wire tags or host exit codes: the halt tags and OCOUT frames below carry them for OCREQ, while other consumers follow their own interfaces.

### Unproved goal form publication

When the prover has no rule for a required proof goal's form, the compiler returns `Incomplete` naming the unproved obligation (its truth stays undecided). A supported goal not derivable from the program's premises returns `Reject`; hitting a search cap returns that provision's `Incomplete` code.

Unsupported goal forms use scalar-resource code 36 (`coverage_proof_goal_forms`), limit 0, requested amount 1, coordinate space 3 (internal row), naming the unproved obligation via the existing `Incomplete` halt tag and OCOUT frame. No checked artifact publishes while any required obligation remains unproved, and this code never weakens the [required automatic-discharge floor](../proofs/contracts.md#required-automatic-discharge).

## Validation and failures

Check identity/reserved bytes, high bits, and exact end before checking any capacity ceiling. Compare lengths against remaining bytes by subtraction—never compute a potentially overflowing `16 + subject_length + invocation_length`. A truncated stream claiming a huge length rejects, whereas a complete huge frame may hit a capacity limit. Validate capacities, fields, package keys/order, graph, snapshots, admissions, and commitment before lexing or running Build.

| Halt tag | Outcome | Publication |
| --- | --- | --- |
| 0 | `Complete` | Unwrapped requested artifact. |
| 1 | `Reject` | Invalid/noncanonical request or ordinary source/build/checking refusal. |
| 2 | `Incomplete` | Named private provision exceeded; no verdict on unexamined source. |
| 3 | `InternalFailure` | Compiler bug or invariant violation after input admission; no artifact authority. |

Failures publish only their closed OCOUT frame, never a partial artifact. Search exhaustion is `Incomplete`, an invalid proof evidence record is `Reject`, and deriving a contradiction from admitted premises is not by itself `InternalFailure`.

The failure frame starts with `FF 4F 43 4F 55 54 01 00`, has a 40-byte common header, and matches the halt tag:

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

Each outcome tag has its own code table: `Reject` codes name request/source refusals, `Incomplete` codes come from the scalar-resource table below, and `InternalFailure` codes name invariant violations. Assigned codes:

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

`Reject` and `InternalFailure` outcomes set limit and requested to zero. For `InternalFailure`, the coordinate names an implementation-owned internal row rather than a source or request offset. The lexical inventory above is complete: every lexical refusal uses codes 2–9 at the first byte of its diagnostic span in canonical source space, and codes 10–12 cover declaration, entry, and literal refusals.

Codes 13–89 form the syntax `Reject` inventory, split by expected grammar terminal—a language-level distinction every conforming parser can emit rather than an internal parse state. Each syntax refusal uses codes 13–89 at the first byte of its diagnostic span (or source extent at EOF). Rows are grouped by grammar area—path; data declaration; type syntax; machine declaration; expression and call; assignment and static call; struct literal; nested machine and transition; clause and binding; termination; indexed expression; local data; cast and membership—not serialized from enum order.

Codes 90–97 cover the remaining checking `Reject` failures:
- `unresolved_call_target` and `call_arity_mismatch`: call target resolution and argument count on statement and terminal calls.
- `unresolved_state_target` and `transition_arity_mismatch`: the same on transition rows.
- `missing_state_terminal`: a body that cannot reach its declared result.
- `uncovered_transition_subject`: a subjectful transition block whose folded subject matches no arm.
- `arithmetic_result_out_of_range`: a folded operator result outside its carrier range.
- `arithmetic_operand_out_of_domain`: an out-of-domain operand (zero divisor or shift count at or above carrier width).

Coordinates follow the selection rule below: declaration start for declaration failures, the refused name, call, transition row, or operator for those failures, and source extent at EOF. Any diagnostic outside this table stays unpublished until the table assigns it.

Coordinate spaces:

| Space | Meaning | `u64` coordinate | Tail |
| --- | --- | --- | --- |
| 0 | none | zero | none |
| 1 | OCREQ request | request byte offset | none |
| 2 | emitted artifact | artifact byte offset | none |
| 3 | internal row | implementation-owned row identity | none |
| 4 | canonical Omega source | source byte offset | eight bytes |

Only space 4 appends an eight-byte tail: little-endian `u32` canonical package and source-unit ordinals, while the header's `u64` coordinate holds the source byte offset. Total frame length is exactly 40 bytes for spaces 0–3 and 48 bytes for space 4; any other length is noncanonical. Space 0 requires a zero coordinate; spaces other than 4 require zero tail ordinals internally and emit no tail bytes. Unknown codes, illegal code/coordinate pairs, nonzero reserved bytes, and noncanonical tails reject.

Diagnostics are chosen in fixed phase order, breaking ties by request byte offset for framing or by canonical package/source-unit order and byte offset for source:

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

Phases define selection order only and are never serialized into the frame. An `Incomplete` or `InternalFailure` outcome belongs to the phase whose check triggered it. Use the first byte of the primary span: declaration start for declarations, token/expression start for expressions, and source extent at EOF. A failure in a generated unit uses a generated-source reason anchored at the request-resolvable authored handoff of the [Product source view](execution.md#generated-source-boundary) (local diagnostics may still show the generated file's logical path and internal offset; only sources present in the incoming request have request ordinals).

Each private capacity has one named scalar resource and one `(limit, requested)` pair. Public limits, requested amounts, and primary coordinates stay in `0..INT32_MAX` (high `u64` words zero), and every selected limit is strictly below `INT32_MAX`. Publish nonnegative values as `min(exact quantity, INT32_MAX)` regardless of the selected limit. Epsilon tracks `Exact(nonnegative i32) | Overflowed` with pre-operation checks, whereas Omega may compute wider exact integers and clamp only at publication.

The scalar-resource table assigns one `Incomplete` code per named private provision (capacity or coverage limit):

| Code | Resource | Limit | Space | Coordinate |
| --- | --- | --- | --- | --- |
| 1 | `request_subject_bytes` | 201,326,592 | 1 request | subject length field, request offset 8 |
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
| 26 | `request_staging_bytes` | 202,375,184 | 1 request | first request byte the entry could not stage |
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
| 38 | `proof_index_expansion_terms` | 64 (policy) | 3 internal row | identity of the obligation left unproved |

Code 36 is a coverage provision, not a search budget, with requested amount 1 for the unsupported obligation at its coordinate. Raising a search limit never supplies a missing rule. Never reuse a source-form or proof-search code here; see [unproved goal form publication](#unproved-goal-form-publication).

Codes 27–35 are optional proof-search provisions in lowering:
- `proof_search_roster_rounds` bounds whole-module discovery and proof rounds in the scalar block-invariant pass.
- `proof_search_candidate_work` bounds the shared candidate-transport pool drawn on by field-bound and join producers.
- `proof_search_cyclic_guarantee_work` bounds the cyclic-guarantee strengthening pass's separate transport pool.
- `proof_search_result_guarantee_work` bounds candidate discovery and equation transport for optional scalar result relations.
- The three `proof_search_divisor_*` codes bound one integer proof evidence search's direct-add conjunction derivation: shared definition visits, nested operand depth, and add-of-adds proof evidence joins (each nesting one bound proof evidence).
- `proof_obligation_identities` bounds fresh obligation IDs minted above the module's registered IDs for proposals' arrivals and guarantees; exhausting nonzero ID space declines the same resource.
- `proof_search_integer_certificate_work` bounds modeled scope-row work across one canonical or relaxed integer proof evidence search, including nested implication and endpoint queries. Each uncached search charges the count of assumptions and axioms in scope (minimum 1). Recursive searches share that allowance, and proof memos partition by invocation so worker history neither grants extra work nor carries over an exhausted refusal.

A refusal sets its coordinate to the internal row identity of the unproved obligation and sets `requested` to the declined draw (one past the limit for a unit draw, or the refused amount for a bulk check). Declining is a search bound, never a disproof: the unproved obligation yields `Incomplete`, and no artifact carrying the request may publish `checked`.

`proof_search_goal_steps` (code 37) bounds proof search for one required goal: one step per goal started and one per known fact prepared again in a case branch. Once a machine spends a full limit on goals that timed out, each remaining goal in that machine gets 8,192 steps, and refusals report that active limit, the unproved obligation as coordinate, and one past the active limit as requested.

`proof_index_expansion_terms` (code 38) reports exhaustion of the Build-configured [`index_expansion_terms`](configuration.md#proof-work-policy) summand allowance during an automatic record-index compatibility proof or a standalone mathematical law proof (default 64, overridden by the root `build.omg`). A refusal yields `Incomplete` (halt tag 2) with the effective granted summand allowance as `limit`, the needed summand count as `requested` (clamped at publication like other scalar resources), and the unproved obligation's internal row identity as coordinate, without publishing a `checked` artifact.

The request-extent provisions cap declared subject and invocation lengths in the fixed header and check at phase 1 after framing, before decoding either section. Parser capacities bound the fixed tables of the Epsilon implementation; source depth and length are bounded only by memory and time, reporting `Incomplete` rather than a host stack overflow. Tape capacities bound payload bytes and relocation records, with payload-relative byte offsets as coordinates.

Codes 15–25 are coverage provisions (limit 0) naming valid Omega constructs unavailable under the compiler's provision. Their requested amount is 1 (one refused construct), or 0 for `coverage_empty_subject` (no compilable root declaration). `coverage_source_forms` covers parser gaps; the rest cover checking gaps: non-machine roots, machine headers, entry and authored-state signatures, non-call statements, call shapes (explicit value and static arguments), expression forms (unsupported operators and literal spellings), and transition forms (subjectless coverage needing proof beyond a wildcard or `true`, guard/subject class mismatches, post-block statements, and mixed subjects in one block). `coverage_request_semantics` covers unavailable request-boundary semantic phases—package-key recomputation, canonical ordering, graph resolution, snapshot materialization, admission checks, and commitment—on a request passing phases 0, 1, 2, and 6 well-formed; it carries zero coordinate and zero requested amount because it applies to the whole request rather than one field.

`request_staging_bytes` is the OCREQ entry's private staging buffer cap (16 header bytes plus both section limits): a longer request yields `Incomplete` anchored in request space at offset 202,375,184 with `requested` equal to the observed length (202,375,185 after the first excess byte). This is an entry implementation provision; `request_subject_bytes` and `request_invocation_bytes` still cap the declared sections.

Both implementations share the resource names, limits, and coordinate rules in this table. Add any new private capacity by extending the table, never by reusing another resource's code.

Both compilers share diagnostic selection under the same profile. A bootstrap compiler may implement only the subset needed to build the Omega compiler sources, preserving the exact semantics of every supported feature and returning the matching `Incomplete` provision for any unsupported valid construct (using limit 0 and the positive count where appropriate). Refusals emit no artifact.

A [completed construction](../../../bootstrap/CONTRACT.md#refinement-and-admission) runs the resulting Omega compiler on its own sources and reproduces the build under the declared profile; matching request outcomes alone does not prove that.

Closed tables are checked projections of constants compiled into the offline compilers, never runtime host sidecars. Completion requires matching exact and adjacent test vectors, unknown-tag rejection, phase order, bounded arithmetic, Complete-only publication, and every assigned table.
