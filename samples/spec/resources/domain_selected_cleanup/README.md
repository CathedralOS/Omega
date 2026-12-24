# Domain-selected cleanup

This fact exercises
[domain-selected automatic cleanup](../../../../../wiki/spec/language/domains.md#domain-selected-automatic-cleanup)
and the cleanup obligations in the ownership specification. It does not close
the entire migration item.

The selected cleanup application retains code == 7 and its exclusive output
reference through transport, then writes 7 to the original backing exactly once.
Every standard place copies this sentence. The observer traps unless the original
Counter contains value 7 and invocation count 1 after normal cleanup.

## Linux x86-64 qualification

At `3eb92bb4ef0f72103ae556531f3982052713b09e`, the nine original positives
each exited 0 natively and returned unit in Psi. Both engines produced empty
stdout and stderr. In each program the observer checks that the selected
`release_keeper<'storage>` wrote 7 to the original counter exactly once.
Each of the nine `invalid_*` twins changed the input to 6. Each source check
exited 1 with all the diagnostic fragments pinned in its `sample.json`.

The call-result controls also passed with the result stored before consumption.
In local copies of `call_result` and `invalid_call_result`, split the existing
`consume(deliver(...));` into `let saved: Keeper = deliver(...);` followed by
`consume(saved);`, keeping the original argument and observer. The code-7
control exited 0 natively and returned unit in Psi. The code-6 control was
refused at `deliver` because it could not establish `keeper.code == 7`.

Run the maintained family from the checkout root on a Linux x86-64 host.

```sh
./target/release/xtask sample-gate --filter samples/spec/resources/domain_selected_cleanup --target linux_x86_64 --out build/domain-selected-cleanup.json < /dev/null
```

## macOS ARM64 qualification

On `macos_arm64` (`Darwin arm64`, based on `6422f866eee`),
`./target/release/xtask sample-gate --filter samples/cli/facts/core/domain_selected_cleanup`
completed 18/18 (full gate). All nine positive places (`local`, `field`,
`parameter`, `call_result`, `match_join`, `const_name`, `other_state`,
`other_machine`, and `target_body`) passed with native wait status 0 and Psi
unit return (native/Psi agreement), and all nine `invalid_*` twins rejected
with their pinned diagnostic fragments.

## Historical results

Candidate 33, built from `f2fcf548c9e66e4499ecd5621ede1ad010624262` with
optimization level 1, passes all nine positive places with native exit 0 and
Terminal interpreter exit 0 on Linux x86-64. Each corresponding invalid twin
changes the prerequisite to code 6 and rejects on the missing code-7 obligation.
The focused corpus records twelve positives checked and twenty-nine negatives
rejected with their required diagnostic fragments. All twelve executable pins
agree at exit 0 in both engines: the standard row plus predicate erasure and
literal/computed inherited indices. These rows are registered in the checking
and Linux x86-64 both-engine goldens with the exact candidate applied to recorded
base `290b093a0ecc`. Every positive build binds all four hosted ProgramEntry
targets; execution here qualifies only the actual Linux x86-64 host.

The fixed baseline `453b3c364314c5f3910d2bb0ff4051696f6313e3` runs
`erased_predicates` at exit 0 in both engines on Linux x86-64, so its earlier
main regression is no longer open. The same baseline rejects the new
[`lifetime_application`](lifetime_application/main.omg) at executable cleanup
selection: "cleanup hook has no executable selection" in `consume::entry`.
Removing that refusal exposes package review's separate rejection of
"method-local binders on a nominal cleanup hook". Independent cleanup machines
own their ordinary declaration telescope; lifetime binders carry checked loans
but contribute no runtime generic arity.

Semantic checkpoint `20e8935d3bc7b87ccd414cc362d9bdb64edd8a85` preserves
explicit lifetime binders across all nine places and their corpus pins. The
Linux and Windows x86-64 sample sweeps each observe 27 positives at native and
Terminal exit 0 and 15 discovered intended-invalid controls rejecting for their
authored reasons. Three older lexical probes have no oracle and are unscored.
The lifetime application's [reject twin](lifetime_application/invalid/main.omg)
changes only code 7 to code 6; its cleanup prerequisite still rejects. These
observations qualify these two hosts, not macOS or Linux AArch64.

| Place | Runtime result | Sensitive twin |
| --- | --- | --- |
| local | native 0, interpreter 0 | cleanup requires rejects |
| field | native 0, interpreter 0 | nested code obligation rejects |
| parameter | native 0, interpreter 0 | call prerequisite rejects |
| call_result | native 0, interpreter 0 | returned-value prerequisite rejects |
| match_join | native 0, interpreter 0 | join-producing call prerequisite rejects |
| const_name | native 0, interpreter 0 | named code prerequisite rejects |
| other_state | native 0, interpreter 0 | nested-machine prerequisite rejects |
| other_machine | native 0, interpreter 0 | independent-machine prerequisite rejects |
| target_body | native 0, interpreter 0 | target-body prerequisite rejects |

`const_name` supplies the code prerequisite from `READY_CODE`; it does not
claim compile-time construction of an owner borrowing mutable runtime storage.
`other_state` retains the historical folder name but declares a genuine nested
machine. Its declaration is resolved lexically before flattening; it is not
translated into a source `state`.

The baseline `e06334c63dc4a811b0bcf9f530cbc91b14b23eac`, freshly built in this
session, rejected cleanup-selection syntax at parsing (now expressed via `access |layout|::DroppedBy<...>` / `AccessPolicy`). The repair retains an ordinary static
machine application and its exact owned subject through typing, normalization,
cleanup selection and executable specialization. Whole-subject inherited and
conjoined identical applications coalesce; fields remain separate subjects.
Different applications reject. Borrowing does not grant disposal authority.
Cleanup prerequisites are proved at the actual disposal edge, and explicit
qualification casts cannot erase or replace a retained application.

Additional productions exercise named domains, transparent aliases, repeated and
conjoined selections, generic and const machine applications, generic
containers, and deeper/sibling/terminal nested calls. Controls cover conflicting
applications, direct hook invocation, unauthorized selection, wrong carriers,
crashing, exiting, fallible, blocking and suspending hooks, and cast erasure.

Additional runtime evidence passes direct indexed, indexed predicate and computed
index productions, nested helpers beneath distinct result overloads, and explicit
predicate erasure retaining a default cleanup application. Candidate 33 also
passes inherited literal and computed (`3 + 4`) index productions in both
engines, with their code-6 twins rejecting on `Label` membership. It checks the
original const recipe before substituting a canonical value into the private
applied theory. The overflow control rejects the exact out-of-carrier value
`u64(18446744073709551616)`; normalization does not erase that obligation.
Historical affected-library Clippy passed with warnings. Product-producer parity,
source retirement, and the whole item's required applications/corpus/host results
remain open. The full migration item remains open.

Immutable producers, source manifests, exact commands and raw logs live in this
worktree's ignored `build/slot3-evidence/`. Durable private source checkpoints
preserve their own recorded revisions; historical results are not relabeled as
results from a later producer.

The lifetime repair exercises these requirement layers without closing the
parent migration's broader acceptance:

| Requirement | Evidence and boundary |
| --- | --- |
| Establishment | Construction supplies code 7; code-6 twins fail the cleanup prerequisite. |
| Identity and lifetime | The explicit `'storage` binds the original exclusive Counter backing; cleanup writes that backing once. |
| Composition | The same fact and operation survive all nine linked places and pinned pass/fail fixtures. |
| Soundness boundaries | Exact cleanup owner custody, receiver type/access, prerequisites, and finite normal completion remain checked; conflict, authority and invalid-hook controls remain. |
| Psi 06–08 | Ordinary cleanup actions retain the selected machine and captured receiver through Terminal production and interpretation. |
| Omega 00–02 | Package review retains independent callable binders; ordinary provider, layout and calling-plan production consumes the result. |
| Omega 03–06 | Native execution observes the cleanup store and invocation count through ordinary instruction, register and frame realization; this is not a stack-boundary stress test. |
| Omega 07–09 and emission | Emitted PE and ELF programs execute and agree with Terminal Psi on their matching x86-64 hosts; other hosted execution remains open. |

## Enclosing generic telescopes and erased interfaces

Two productions carry the same sentence through generic code whose closed
carrier no source annotation names.
[`enclosing_generic_telescope`](enclosing_generic_telescope/main.omg) passes an
inferred `Keeper { ..., payload: 9u64 }` to `hold<T>`, whose nested `consume`
names the enclosing `T`. [`erased_interface`](erased_interface/main.omg) passes a
`Keeper in Held` owner, where `Held` selects `release_keeper`, to an empty
`forward<T>(value: T)`. The caller's observer traps unless the original Counter
holds value 7 and invocation count 1.

The fixed baseline `2f167b2a7955de53232307ffef64b6433c79b680` (optimized shared
producer, Linux x86-64) rejected both positives at executable lowering. The
telescope gave "cleanup hook has no executable selection" in
`consume$specialized$…::entry`: specialization closed `Keeper<u64>` without an
authored application, so the data application view kept the declaration's
selection, which was still open over `T`. The erased interface gave "state graph: state
signature: contract shape unadmitted" in `forward$specialized$…::entry`: the
instance parameter carried `Held` by substitution, but no state contract
restated that membership. An authored annotation (`let keeper: Keeper<u64>`)
or an authored constrained formal avoided both failures.

The repair closes the declaration's cleanup selection once per carrier identity
that inference or specialization produces. It then restates each domain that
substitution adds to a specialized formal, as stage 03 does for an authored
constrained formal. With that candidate, both positives run at native exit 0 and
Terminal interpreter exit 0 on Linux x86-64.

| Production | Reject twin | Rejection |
| --- | --- | --- |
| enclosing generic telescope | [nested `consume` drops its code requirement](enclosing_generic_telescope/invalid/main.omg) | cleanup requires at the specialized `consume` edge |
| erased interface | [`Held` drops `requires self.code == 7` and the caller passes code 6](erased_interface/invalid/main.omg) | contextual cleanup prerequisite at the caller's `forward` call |

[`controls/missing_inherited_obligation`](controls/missing_inherited_obligation/main.omg)
lets `Label` inherit `Held`'s cleanup selection while `Held` states no code
requirement. It rejects on the missing `keeper.code == 7` clause at `consume`'s
disposal edge. The baseline already rejects it that way, so this control pins
existing behavior and needed no compiler change. A data default-domain owner passed
through an erased `T` without any carried fact still rejects on the hook's
requirement in a local probe on the candidate; no fixture pins that probe. That
is the rule, not a gap: an erased formal carries no field facts.

## Build-owned target-body migration

The `target_body` place and its twin carry no source target prefix.
Build-owned target selection replaces the prefixed family with ordinary named
implementations (`X86...` and `Arm...`) of a boundary-trait requirement, selected
by explicit target-keyed Build rows. The operation, inputs, contracts and exit
oracle are unchanged. The entry wrapper and each implementation check a tag
(17 for x86-64, 29 for AArch64), so a wrong Build row traps. Observed evidence is
Linux x86-64 native and Terminal Psi agreement for the positive and source
rejection for the twin; the other hosted targets keep their authored rows,
unexecuted here.

[Computed static applications](local/computed_application/README.md) continue the
same cleanup fact through an open `Code + 0` recipe in all nine places, with
caller-visible invocation counts, neighboring canaries and code-6 twins.

## macOS x86_64 qualification

Measured on `macos_x86_64` with the current-source release producer built from
`d9dc29006c78`:
`./target/release/xtask sample-gate --filter samples/cli/facts/core/domain_selected_cleanup`
passed all 18 samples (9/9 positives passed with native wait status 0 and Psi
returned unit, giving native/Psi agreement; 9/9 `invalid_*` twins rejected at
their pinned obligation).

## Windows x86-64 qualification

At `22a642ad41c9a5b1781524a0b2a2fbdb020c45ce` on a Windows x86-64 host, a fresh
release build (`cargo build --release -j 4 -p omega`, `CARGO_INCREMENTAL=0`)
passed both maintained projects under `samples/spec/resources/domain_selected_cleanup`:
- `local` compiled to a native PE executable that exited 0 with empty stdout
  and stderr, and `omega run --target windows_x86_64` returned unit in Psi with
  empty stdout and stderr (native/Psi agreement).
- `invalid_local` exited 1 on both `--check` and full native build, matching
  both diagnostic fragments in its `sample.json`
  (`cannot prove requires contract for call release_keeper` and
  `keeper.code == 7`).

The same release compiler also ran all 18 historical placement projects
recovered from `26430356ee6d0~1` (prior to the nine-place collapse in `#8765`,
with the mechanical `let mutable` to `mutable` update from `#8912` and
unchanged inputs, contracts, Build provider selections, and `sample.json`
oracles):
- All nine positive places (`local`, `field`, `parameter`, `call_result`,
  `match_join`, `const_name`, `other_state`, `other_machine`, and `target_body`
  with Build-owned `X86BodyCheck`/`X86Consume` provider selection) exited 0
  natively and returned unit in Psi with empty stdout and stderr (native/Psi
  agreement).
- All nine `invalid_*` twins exited 1 on `--check --target windows_x86_64` and
  matched every pinned diagnostic fragment in their `sample.json`, including
  `invalid_target_body` (`cannot prove requires clause 1 of the called machine`).

Commands run for each positive and negative project:

```powershell
target\release\omega.exe --target windows_x86_64 --build-dir <out-build> <project>\build.omg
<out-build>\omega-program.exe
target\release\omega.exe run --target windows_x86_64 --outputs <out-psi> <project>\build.omg
target\release\omega.exe --check --target windows_x86_64 --build-dir <out-check> <invalid-project>\build.omg
```
