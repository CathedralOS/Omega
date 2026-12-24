# Generic calling-policy capture

Preserve exact generic named-policy selection, inline member closure and
target-dependent calling geometry while moving helper selection to explicit
Build rows and migrating those choices onto the canonical Terminal catalog.
Earlier conformance-migration evidence below retains its original source and
producer identities.

**Fact: GenericPolicy<Box<u64>, 8> places all eight bytes of boundary result 42 before the same value is observed.**

The selected implementation captures the nested type `Box<u64>` and const
`PolicyWidth = 8` in its inline `plan`. That plan calls the explicit
`ValuePlan::plan` requirement. Build selects `SysVValuePlan`,
`MicrosoftValuePlan` or `AapcsValuePlan` for each hosted target. Each ordinary
implementation supplies its matching convention, result register, initial
regime and shadow space to the unchanged `scalar_plan`. The boundary call
`LocalEntry::value()` returns 42; each place observes that same value and exits
0. The observation checks runtime behavior. It does not establish the static
placement fact: compatible complete byte coverage is checked on the evaluated
plan before realization. Each twin changes only `PolicyWidth` from 8 to 4 and
must refuse because the u64 result's other four bytes have no placement.

## Canonical transport row

Every positive below, including the root, declares `Expected exit: 0` and binds
`ProgramEntry` for all six hosted targets. On Windows ARM64 the scalar result uses register
`x0` through `AapcsValuePlan`.

| Place | Positive | Width-4 reject twin |
| --- | --- | --- |
| Root | [main](main.omg) | [Local width-4 control](invalid_local/main.omg) copies the result through a second local |
| Local | [main](local/main.omg) | [invalid](invalid_local/main.omg) |
| Field | [main](field/main.omg) | [invalid](invalid_field/main.omg) |
| Parameter | [main](parameter/main.omg) | [invalid](invalid_parameter/main.omg) |
| Call result | [main](call_result/main.omg) | [invalid](invalid_call_result/main.omg) |
| Match join | [main](match_join/main.omg) | [invalid](invalid_match_join/main.omg) |
| Const name | [main](const_name/main.omg) | [invalid](invalid_const_name/main.omg) |
| A nested machine | [main](other_state/main.omg) | [invalid](invalid_other_state/main.omg) |
| Another machine | [main](other_machine/main.omg) | [invalid](invalid_other_machine/main.omg) |
| Another target body | [main](target_body/main.omg) | [invalid](invalid_target_body/main.omg) |

Run the maintained family, including the helper controls, with
`./target/release/xtask sample-gate --filter samples/spec/build/generic_calling_policy`.
The gate compares native and Psi observations for positive programs and
checks each negative against its authored diagnostic.
The nine width-4 placement twins must report
`calling policy accepted an invalid plan: value 0 placement does not cover every source byte`.
The six entry bindings select the application entry on each target. Run the
native executable on its matching host to verify its result.

## Linux x86-64 qualification

At `3cfe3bcf26927a65766732b7616ba9edbbd2dd02`, all 16 runnable
programs completed with native wait status 0 and a Psi unit return. The
root and all nine placement cases observed 42 using the Linux
`SysVValuePlan`, which places the eight-byte integer result in RAX at byte
offset zero with no shadow space. The field case also checked its adjacent
fields (17 and 23), and the match case checked the value and tag on both arms.

All 17 intended rejections exited 1 and matched their authored diagnostics.
The nine placement twins and three helper controls failed byte-coverage
validation at width 4. The other five controls rejected an unranked call
cycle, a missing policy provider, a missing nested provider, an explicit
helper rejection and an unselected implementation's stronger precondition.

The Linux run selected all 33 projects with `./target/release/xtask qualify`. The release
compiler's SHA-256 was
`e52a140793c4aafc3f5d8a27c95830e41898501ea4e659c4430580b350ffd7b8`.
Earlier runs covered [local Psi](https://github.com/CathedralOS/Omega/pull/7758),
[selected placement cases](https://github.com/CathedralOS/Omega/pull/7760)
and [all 33 cases on macOS ARM64](https://github.com/CathedralOS/Omega/pull/7997).

A serial sample-gate run at `054cc36ef819` repeated the complete Linux
package review for the two projects that timed out at `0c46704c2d44`.
The root requested review in 15m 24s and resumed in 11m 46s.
The `const_name` project took 9m 04s and 10m 07s respectively.
Both produced native exit 0 and a Psi unit return. Each step had the original
1,800-second limit. Both projects had byte-identical `build.omg` and `main.omg`
files in the two runs. [Earlier full-family run](https://github.com/CathedralOS/Omega/pull/8139) · [Timeout report](https://github.com/CathedralOS/Omega/pull/8234)

## Windows x86-64 qualification

At `78bf871223d605ae635a0ef7a79ad5e7bd99902d` on a Windows x86-64 host, a fresh
release compiler (`cargo build --release -j 4 -p omega`, `CARGO_INCREMENTAL=0`,
binary SHA-256 `c7e3d3183383cd17df9bb122aa6eb3202c92c583af74fe7ca450340eb7781c7c`)
passed all 19 maintained projects under `samples/spec/build/generic_calling_policy`:
- All nine runnable positives (`generic_calling_policy` root, `local`,
  `target_body`, `controls/helper_uses_own_policy`,
  `controls/inherited_helper`, `controls/ordinary_parent_owner`,
  `controls/ranked_helper`, `controls/shared_parent_roots`, and
  `controls/unused_descendant`) selected `MicrosoftValuePlan` (eight-byte
  integer result in RAX at byte offset 0 with 32 bytes of shadow space),
  compiled to a native PE executable that exited 0 with empty stdout and
  stderr, and returned unit in Psi (`omega run --target windows_x86_64`) with
  empty stdout and stderr (native/Psi agreement).
- All ten intended rejections (`invalid_local`, `invalid_target_body`,
  `controls/invalid_inherited_helper`, `controls/invalid_ranked_helper`,
  `controls/invalid_shared_parent_roots`,
  `controls/invalid_unused_descendant`, `controls/missing_nested_provider`,
  `controls/missing_policy_provider`, `controls/selected_rejection`, and
  `controls/unselected_stronger_contract`) exited 1 on both `--check` and full
  native build, matching every pinned diagnostic fragment in their `sample.json`
  or `expected.txt`.

The same release compiler also ran all 14 collapsed placement projects recovered
from `b7f141afa54cb~1` (prior to the nine-place collapse in `#8767`, applying
only the mechanical `let mutable` to `mutable` update from `#8912` and
`requires result < 256` on `accept` from `#9249`, with unchanged inputs, policy
widths, Build provider selections, and `sample.json` oracles), completing all
33 historical cases on Windows x86-64:
- All seven collapsed positives (`call_result`, `const_name`, `field`,
  `match_join`, `other_machine`, `other_state`, and `parameter`) compiled to
  native PE executables that exited 0 with empty stdout and stderr and returned
  unit in Psi with empty stdout and stderr (native/Psi agreement).
- All seven collapsed width-4 twins (`invalid_call_result`,
  `invalid_const_name`, `invalid_field`, `invalid_match_join`,
  `invalid_other_machine`, `invalid_other_state`, and `invalid_parameter`)
  exited 1 on both `--check` and full native build, matching
  `calling policy accepted an invalid plan: value 0 placement does not cover every source byte`.

Commands run for each positive and negative project:

```powershell
target\release\omega.exe --target windows_x86_64 --build-dir <out-build> <project>\build.omg
<out-build>\omega-program.exe
target\release\omega.exe run --target windows_x86_64 --outputs <out-psi> <project>\build.omg
target\release\omega.exe --check --target windows_x86_64 --build-dir <out-check> <invalid-project>\build.omg
target\release\omega.exe --target windows_x86_64 --build-dir <out-full> <invalid-project>\build.omg
```

## Governing contracts

- [Named conformances](../../../../../wiki/spec/language/conformances.md#declaration-and-selection): independent explicit implementation telescopes and inline members, with exact package-scoped identities.
- [Calling-plan authorship](../../../../../wiki/spec/build/calling_plans.md#authorship-and-evaluation): deterministic admitted plan evaluation; an ordinary helper may construct the plan, and each closed policy application has its own contract.
- [Plan validation](../../../../../wiki/spec/build/calling_plans.md#validation): every result byte is placed once and compatibly; registers, regime, shadow space and target applicability remain compiler obligations.
- [Build-owned target selection](../../../../../wiki/spec/build/provider_selection.md#Build-owned target selection): explicit target-keyed Build rows select ordinary named implementations; every implementation remains source checked.
- [Loan resources](../../../../../wiki/spec/terminal-psi/loans.md): shape or logical facts cannot invent reference custody or extend access.

## Requirements and evidence

1. **Establishment.** The checked inline member retains the exact nested type and
   Width-8 application. Evaluation constructs a plan whose result placement
   covers the declared u64 shape; normal plan validation establishes that fact.
   The Width-4 controls break this obligation directly, before the runtime
   oracle. Policy selection supplies no authority for an opaque provider.
2. **Identity and lifetime.** The same selected implementation application owns
   the inline capture and boundary contract. Runtime scalar copies, fields and
   state/parameter transfers retain the returned carrier. The rejection branch
   borrows immutable diagnostic text. Calls and nested-machine returns preserve
   its literal-issued image backing and substitute every invocation-relative
   lifetime debt. Unknown origins and whole moved subtrees still require their
   complete captured source relations.
3. **Composition.** The selected inline plan composes through an explicit
   requirement, its Build-selected ordinary implementation and a scalar-plan helper. Boundary result 42 then crosses each row
   place before the same runtime observation. Twins retain that source shape
   and consuming operation, changing only the policy input width.
4. **Soundness boundaries.** Exact requirement, implementation and checked-body
   identities must agree before consuming a Build-selected body. Admission still checks all reached bodies for
   termination, linear carriers, service reach, suspension/blocking and authored
   declaration authority. Selection does not turn an external or deferred body
   into executable code. Width-4 result placement must fail independently.
5. **Psi 06–08.** Terminal Psi retains the target-neutral boundary demand and
   checked runtime bodies. Evaluated target policy data remains a separate
   realization input. All closed runtime implementation bodies still undergo ordinary
   lowering; build-time use does not hide their carrier/custody gaps. The native/Psi comparison
   is the execution oracle for the resulting Terminal program.
6. **Omega 00–02.** The named application is joined to its exact inline plan;
   Build supplies explicit target-keyed selections; Omega passes exact
   requirement/body handles to shared target-neutral admission and evaluation. System V AMD64, Microsoft x64 and
   AAPCS64 policy data supplies compatible u64 result placements. Build entry
   and provider rows remain independent checked inputs.
7. **Omega 03–06.** Realization must preserve the boundary result through each
   place's ordinary calls, record storage, state transitions and register/frame
   homes. This row exercises that path; it does not independently qualify every
   frame-size, register-pressure or instruction family.
8. **Omega 07–09 and emission.** Native execution must observe 42 and agree with
   Terminal execution at exit 0. The native row tests final emitted behavior;
   it does not claim unmeasured instruction encodings or cross-host execution.

## Canonical invocation admission

Psi retains each declaration's checked compiler-evaluation facts independently
of executable-signature availability: effects, local termination, linear/static
closure, entry premises and normalized package-selection requests. Calling
admits the exact target/provider/static-binder closure over the shared Terminal
artifact before evaluating ABI scalars or the policy. Recurrent edges require
the retained complete-component proof at the same body/call coordinates;
successful execution and work are not termination evidence. Package obligations
are rechecked against live authority, including predicates with no persisted
comparison scope. Decoding alone grants no authority.

The [ranked helper](controls/ranked_helper/main.omg) is a smaller rung inside
this fact, pinned as `generic_calling_policy/ranked_helper_exit`. Its selected
helper computes the same Width-8 placement through mutually recursive ordinary
machines. Both branches have distinct runtime results, checked by `Main`.
The [invalid twin](controls/invalid_ranked_helper/main.omg), pinned as
`generic_calling_policy/ranked_helper_unproved`, removes only their ranking
clauses and must reject for missing ordinary recursive termination. The original
unranked nested helper and entry-premise controls remain independent falsifiers.
The nine placement witnesses and Width-4 twins remain unchanged.

Checked-in corpus rows retain the actual producer identities of the placement
row, recursive proof twin and no-return controls. Source-discard/reload tests
also exercise live custom authority with no exported scope, shared-target
artifact/native-byte equality and target-failure isolation. The retained runtime
assumption witness refuses compiler execution through its assumed link but
admits its independent checked supplier. These matching-host results do not
close the parent Source-free target-planning outcome or qualify foreign-host
execution.

## Historical canonical helper-selection evidence

Exact optimized producer `002791b61f14404bcf6ce65e5376131ca16e1efe` selects
Calling helpers through the same canonical provider fixed point as Product,
using the policy invocation's exact roots. Calling metadata and unrelated
Product choices do not create executable demand. A selected child map can
supply an inherited parent requirement; merely having an unused child map
does not demand it. Selecting competing parent and child maps still rejects.
That producer's Source adapter rejoined the chosen exact checked bodies for
the original Psi build-time admission before execution.

The frozen candidate records 13 native/Terminal exit-0 agreements and 16
intended rejections on macOS arm64, including the complete nine-place row and
its Width-4 twins, own-policy and inherited helpers, unused descendants,
missing selections and explicit helper rejection. Four additional positive
check routes complete. The existing two-target integration test passes in
74.18 seconds: source checking and Terminal publication each occur once, both
targets share the artifact, and each target's bytes equal its single-target
output. This test does not establish target-failure isolation or every stage's
invocation count.

The public [inherited helper](controls/inherited_helper/main.omg) and
[unused descendant](controls/unused_descendant/main.omg) each pass the sample
gate's the native/Psi comparison; their Width-4 twins reject for incomplete byte
coverage. Initial package review costs 171 and 154 seconds respectively,
versus 19 and 18 seconds compiling/running. These are actual public leaf
observations, not qualification of the root's private source-graph encoding.
The corpus runner SHA-256 is
`47916d538d30dd04d63afa04f9531264892993d7788e1298ac8dddd3613ac777`;
the public CLI SHA-256 is
`1ab96d4c182ed1f3c60c5116875df26ce2538b84165b744ab43684c447798542`.
Raw records remain in the active claim's `build/calling-helper-choice-r3-*`
files; checked-in corpus rows retain the actual producer revision.

At that checkpoint, Source invocation admission, request enumeration and checked
target-body correspondence still prevented full Source-free target planning.
Those historical observations do not qualify later admission changes or
foreign-host execution.

## Canonical physical ABI association

Physical ABI row association now uses the canonical declaration census, exact
inherited receiver application and Calling root independently of the member's
declaring application. The [shared-parent control](controls/shared_parent_roots/main.omg)
retains two evaluated policies for the same full member ABI with different
roots and plans; only the selected root may supply its component application.
Its [Width-4 twin](controls/invalid_shared_parent_roots/main.omg) still requires
complete result-byte coverage. The [ordinary-parent control](controls/ordinary_parent_owner/main.omg)
runs its checked implementation fused while a physical component request must
refuse the ordinary declaring owner. Logical contract retention and exact
ancestor correspondence grant neither nominal service reach nor physical ABI
eligibility. The existing Source-discard tests exercise both retained and
normally decoded artifacts with no Source companions for this ABI join.

Source request enumeration, checked target-body correspondence and the other
source-reading provider consumers still prevent
full Source-free target planning. This component does not close that parent
outcome or qualify foreign-host execution. Current scoped producer identities
and observations remain in the implementation commit and active claim records.

## Retained Build-selection evidence

The canonical row and its pins use ordinary implementations and explicit
Build selections. The exact optimized `6416b0fdfbe3cd7db319e5c4803f64d3254160cd`
producer checks all nine positives, rejects every Width-4 twin at byte-coverage
validation, and runs all nine pins at native/Terminal exit 0 on macOS arm64.
The field checks both neighboring values and the match checks both selected
arms. A joint-recursion preservation control also checks and runs 0/0; its
initial stale package-acceptance refusal was refreshed through normal review
and is excluded from compiler-failure evidence.

The selected unranked helper now rejects for the actual recursive call-cycle
obligation. Local state acyclicity no longer stands in for a complete call
ranking. The source checker owns the whole demanded SCC and independently
retains proof-recursion rules. Borrowing its existing immutable query context
reduced the same 52 component queries from 145.45 seconds to 2.96 seconds; the
full normal-preparation refusal fell from 205.31 to 52.08 seconds with identical
Main, Build, expected diagnostic and SDK inputs.

The five exact selection controls retain an explicit helper rejection reason,
refuse missing policy and nested provider choices, accept a helper whose callee
has the same policy as metadata without an executable cycle, and reject an
unselected implementation's stronger precondition. Changing the selected
result from 42 to 43 while retaining the 42 observer produces native SIGTRAP
and Terminal Trap; changing the observer to 43 restores 0/0. Six focused
termination/default-ABI controls pass. The 17 earlier generic-policy controls
retain their outcomes; the negative unsigned Width literal still rejects for
`u64(-1)` not fitting `u64`, with its obsolete diagnostic wrapper removed.

Six public preparations/runs from exact producer `9f23a5b` and four unchanged
public observations from `e67b77c` retain those actual producer identities.
The current selected-helper public preparation also runs 0/0 at `6416b0f`.
All nine positive and nine negative sample/pin Main files match exactly.
Positive Build files also match; negative Build files differ only in the
relative path to the bundled standard library.
These observations establish matching-host behavior, not foreign execution.

The later actual Main reconciliation retains owned source-free calling review,
canonical request/instance identities, Terminal provider-demand settlement,
and the same selected helper plans for ABI completion and policy activation.
The `6416b0f` root completes normal preparation and acceptance for all four
hosted targets, checks each selected target, and runs at native/Terminal 0/0
on macOS arm64. Final source review accepts the actual Main reconciliation.
[Hosted integration run 41364118419](https://github.com/CathedralOS/Omega/actions/runs/41364118419)
uses exact optimized producer `a24f907e6cfeddf177a8d14ed9c8571fc4eed523`
on macOS arm64: all ten positives check, all ten invalid controls reject for
their intended obligations, and all nine pins plus the joint-recursion control
run at native/Terminal 0/0. Raw records retain that source and producer identity;
the later pipeline renumbering and opaque-component loan changes use scoped
consumer applicability, rather than a claim that this run executed the final
publication source. These consumers create no opaque component loans, so the
added guest-write checks observe an empty lender table. Historical observations
retain their actual producer identities.
The parent migration remains open for other facts, library/product sources,
and retirement of target-family parsing and runtime paths.

Package review still cannot retain its private source graph within the 512 MiB
encoding limit. The limit and admission checks remain intact; that independent
workflow limitation is not reported as repaired here.

## Historical target-family evidence

The observations below apply to the earlier target-family sources. They do not
qualify the current Build-selection migration.

Original Linux-only baseline: producer `591336bdc9e0b38268cbfa63b17aabb92a5d2389`,
Linux x86-64, verified opt-level 1. The original root runs with native exit 0
and interpreter exit 0 after its ordinary per-checkout system entry review. The
original Width-4 control rejects at byte-coverage validation. Initial missing
entry acceptance is retained separately as setup evidence.

The new frozen local source initially refused before execution: the generic
inline plan reached `value_plan`, whose family head was treated as a bodyless
build-time requirement. Exact selected-body admission/execution now reaches
normal program-entry preparation without that refusal. Native production next
exposed incomplete captured reference origins while lowering a target helper
returning `BoundaryPlanResult`. Exact literal-issued image backing now survives
ordinary call and nested-machine result substitution without becoming a caller
parameter or manufacturing a loan. The unchanged root then ran with native exit
0 and Terminal interpreter exit 0. Temporary tracing was removed. The root and
all nine canonical positives then passed the native/Psi comparison at exit 0;
the nine Width-4 controls rejected at byte-coverage validation. The mirrored
corpus checked every positive and rejected every twin, and all nine new plus
seven retained policy fixtures executed with native/Terminal agreement.
The unranked selected-helper control still rejected for missing ordinary checked
termination. A retained oracle-corruption probe returned 43 against the 42
observer and trapped in both engines; changing that observer to 43 produced
exit 0 in both, independently checking the numerical oracle.

The implementation producer was `54e5330034903b591c3b6c6085c9c1d935e1e5b3`,
verified opt-level 1, binary SHA-256
`9724da4cf6830aae9511c4c7468227d0efe3d969c485eb5277507764df3db6ad`.
Root compilation additionally emitted matching PE32+ x86-64, Mach-O ARM64 and
ELF AArch64 images. Those are compile/emission observations, not foreign-host
runtime evidence. Structured qualification and the claim record retain the
original and integrated producer/input identities separately. Integration,
exact-candidate independent review and authorized main publication remain
required before calling this row complete.

The earlier Linux-specific probes retain additional evidence for two distinct
closed applications, nested const data arguments, type bounds, literal/named
const identity and private constant projection. Their historical observations
are not new four-host or canonical-row execution evidence.

Remaining parent acceptance includes product-producer parity, open const
expressions and package projection, mixed implementation telescopes, other
policy/member kinds, reference-row source migration and complete named member
contract preservation. This row alone does not close the parent task.

The rename guard kept all 36 rows byte-identical apart from their key text, and
a post-rename diff run reported 0 structural moves with 0 twins rejecting
without their expected fragment.
