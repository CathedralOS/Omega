# Retained mutable foreign backing

Parents: normalized ABI lowering (completed), Build-owned target selection, and
Build-owned native bindings in [TASKS.md](../../../../TASKS.md).

A mutable foreign registration retains exclusive access to the exact original Buffer backing until completion consumes Pending; completion writes 73 while an earlier copied value remains 37.

The real C provider writes 41 during registration, retains the original pointer,
and writes 73 during completion. Every place checks the observed value, the
original Buffer value and the earlier scalar copy. All entries bind
`ProgramEntry` for Windows x86-64, Linux x86-64, macOS ARM64 and Linux ARM64.

The [local program](local/main.omg) checks one registration. Its [negative twin](invalid_local/main.omg) reads the buffer while the writer still holds it. The [reverse-completion](controls/reverse_completion/main.omg) and [mixed-issuer](controls/mixed_issuers/main.omg) programs check what happens when two registrations are live at once.

## Contracts and requirements

- Establishment: the boundary accepts an exact mutable loan of qualified Buffer
  and returns a linear Pending carrying that loan. Its normal guarantee preserves
  `Buffer::Owned` on the mutable formal. A qualification on entry alone is not a
  preservation promise. The guarantee does not release Pending's exclusive debt.
- Identity and lifetime: C retains the original fixed-record cell, with its exact
  allocation, range, access and lease. Registration's first write and completion's
  later write reach that same cell. A scalar copied before registration stays 37.
- Composition: the registration carries its borrow through a helper and a record field. [Mixed issuers](controls/mixed_issuers/main.omg) give the same
  Pending type shared and mutable suppliers, both through one helper and field;
  their actual access remains distinct. [Reverse completion](controls/reverse_completion/main.omg)
  keeps two disjoint registrations independent.
- Soundness: the checker rejects live reads; [overlapping registration](controls/overlapping_registration/main.omg)
  rejects another mutable registration over live backing; [one remaining registration](controls/other_registration_live/main.omg)
  remains exclusive after the other completes. [Stale completion facts](controls/stale_completion_fact/main.omg)
  cannot reuse registration's value-41 guarantee after completion may write.
  [An uncovered qualification](controls/uncovered_qualification/main.omg) passes a buffer carrying
  both `Buffer::Owned` and `Buffer::Extra` to a parameter declaring only `Buffer::Owned`.
  The checker requires an explicit cast to change that domain set.
- Psi 06–08: checked custody retains the actual supplier access. Normal mutable
  parameter memberships have their own lowered roster, separate from result
  qualifications. Terminal wire format 188 carries that roster. Root and scalar
  leaf restoration check the original formal owner and the same coverage;
  stronger ancestor or projected qualifications cannot inherit it.
- Omega 00–02: selected foreign bindings retain their ordinary C ABI calling
  plans and fixed-record layouts. The existing admitted native provider adapters
  join the complete source contract and original backing; scalar token bits alone
  establish no issuer, pointer, storage or custody authority.
- Omega 03–06: stable original storage survives calls, helper results, field
  moves and joins. Lifetime-only transfers preserve the exact supplier debt;
  they do not expose a reference or attenuate exclusive access to shared access.
- Omega 07–09: matching-host PE, ELF and Mach-O programs and the Terminal engine
  execute the same authored operations against the actual C provider. The gate
  requires both real zero exits, intended rejection diagnostics and C lifecycle
  self-tests, including nine deliberate native traps for each provider.

## Running

Run all nine programs on a host with matching native bindings.

```sh
mbx xtask sample-gate --no-cache --filter samples/spec/build/foreign_retained_mutable_borrow
```

The gate builds the [C writer](fixture/prepare.py) and [C reader](../foreign_retained_shared_borrow/fixture/prepare.py) and exercises each library’s lifecycle checks. Three programs run natively and in Psi. The mixed-issuer program checks that the reader sees 37, the writer and its original buffer both report 73, and the earlier copy still holds 37. The other six programs must fail with their pinned source diagnostics.

## Historical verification and remaining scope

The fixed author base is `29f58e13cc0`. The optimized producer
`f8d4d2c2c65e` and corpus producer at `355494c10ca` establish the macOS ARM64
observations. The three other hosted targets execute candidate `355494c10ca`
in runs [40271548919](https://github.com/CathedralOS/Omega/actions/runs/40271548919)
and [40271551351](https://github.com/CathedralOS/Omega/actions/runs/40271551351).
All four retained cohorts pass: each host has 23 positive native/Terminal
corpus executions, the same 23 public CLI executions, 22 intended source
rejections, two C self-tests and 18 deliberate native traps. The explicit
uncovered-root qualification refusal also passes on every host. The macOS
operator invokes the corpus entry in process so another protected Python
launcher cannot discard its installed `DYLD_LIBRARY_PATH`.

The original Windows job remains failed because the subsequent existing
`opaque_independent_linear_through_match_join_exit` native process timed out
under its unchanged 20-second deadline; Terminal exited 0 and the other 35
native cases succeeded. That is separate from the successful retained cohorts.
The [one bounded Windows followup](https://github.com/CathedralOS/Omega/actions/runs/40271548919/job/121412519336)
passes all 36 native/Terminal cases under the unchanged deadline. Its formerly
timed-out client, two component images, descriptions and Terminal artifact are
byte-identical to the original products. No environmental cause or success for
the original failed observation is inferred. The codec suite
has 40 passing tests and one existing artifact-dependent ignored test after
repairing its specialization fixture's missing retained application. That
fixture also failed on current main `d359fd2ba3a`; its issuer-drift rejection
remains intact. [PR #213](https://github.com/CathedralOS/Omega/pull/213) records
the exact-candidate qualification, independent review and publication admission.

This establishes direct retained mutable loans for the exercised fixed-record
ABI, with explicit normal preservation. Transfer of owned backing into a foreign
protocol, permitted private snapshots, wider resident/view codecs, concurrent
external access and write-only retention retain their separate obligations.
Foreign behavior remains an admitted trusted provider premise. These tests do
not prove arbitrary mathematical postconditions about C implementations.

## Build-owned source migration

The migrated packages record the four existing Writer operations directly in
Build with inferred locator lengths. Mixed-issuer controls retain separate
Reader bindings and their shared provider. Existing entry rows, complete
qualification/preservation contracts, Content projections and issuer lists are
unchanged. There are no per-symbol native forwarders or target-prefixed bodies.

The target-body place selects ordinary PendingTransferCode for the private
PendingTransfer requirement. Its result transfers the consumed input's existing
loan debt; Pending::Retained still names only its original register issuers.
The match join runs both choices and returns the same owned Pending through its
selected arm, recording 17 or 23 in a separate scalar. Both complete the original
37/41/73 protocol and preserve the captured 37 value. No private snapshot or new
issuer is introduced.

The full replay of 25 migrated programs on the actual `2409883f539c` producer
observed 11 native/Terminal agreements, 13 intended Source rejections, and the
existing uncovered-qualification native 0 / Terminal 201 refusal. The final
`65452511bb0e` generation additionally preserves receiving-data lifetime scopes.
Fresh recording on that generation covers all 24 Source pins,
all 11 pinned native/Terminal agreements, public target-body/field/match/mixed
issuer/stale-fact/uncovered cases, and Terminal marker falsifiers (positive 0,
each wrong marker traps). Retained public observations keep their actual producer identity and require
consumer applicability review; fresh final-producer pins cover every positive
program body and every intended Source rejection.

The general owned-carrier repair preserves an already owned Pending and its
complete existing debt; it does not reinterpret the value as a newly created
borrowed pointer. All original lifecycle, issuer and capacity controls remain.
The mutable C provider passes its self-test and all nine deliberate lifecycle
traps. The matching shared provider's existing self-test/nine-trap receipt is
reused for mixed issuers after source/library digest verification.

Fresh migration execution is macOS ARM64 only. Historical four-host observations
and the original Windows timeout above keep their original identities. This
cohort discharges its Source migration under the two Build-owned tasks; their
remaining sources, compiler deletion and broader acceptance stay open.
