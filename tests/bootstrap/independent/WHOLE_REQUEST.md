# Hosted compiler requests and earlier measurements

[Independent tests](README.md) · [Product](../../../source/application/README.md) · [Build replay](#replay-the-selected-hosted-build) · [Compiler cases](#run-the-source-fixture-suites)

The input adapter captures the hosted Omega application. The Epsilon compiler accepts a closed source set through [construct_omega.epsilon](../../../bootstrap/omega/construct_omega.epsilon). The hosted CLI has its own command interface. A captured request or successful Build replay alone does not establish a product rebuild.

The [earlier 368-unit results](https://github.com/CathedralOS/Omega/blob/6d865a5b499c24c066eb523bd908cedf7308b8f6/tests/bootstrap/independent/WHOLE_REQUEST.md#hosted-cli-input-and-construction-fixed-point) used a separate application that rebuilt itself. To reproduce historical measurements, use the recorded revisions and their tools.

## Capture the hosted CLI

The application Build selects `product.omg`. Its Alpha binding requests
`alpha_main.omg::entry_start`. Linux, macOS and Windows request
`main.omg::entry_start`. Construction and Alpha plan or probe packets
select the Alpha file when present in the captured revision. Older revisions
with a single entry file retain `main.omg`. Build replay checks the requested
file and machine name against the executed binding.

Installed core supplies only `defaults/build.omg`.

In the private V2 construction packet, package role 0 means an ordinary
package, 1 the implicit core, 2 the unique system package and 3 an ordinary
bundled dependency such as `hardware`. Build replay checks each bundled
registration against its supplier's name and installed origin. Role 3
becomes role 0 for Product compilation. It grants no system privileges.
V1 Product-only requests use role 0 directly for those dependencies.

To capture this customer from immutable sources, run the following command
from the repository root. Use the [hosted Build replay](#replay-the-selected-hosted-build)
to check all roots from the same commit and prepare the selected constructor.

```sh
revision=$(git rev-parse HEAD)
work=/tmp/omega-hosted-cli
omega build --build-dir "$work/whole-req" tests/bootstrap/independent/whole_request/cli/build.omg
"$work/whole-req/omega-program" "$work" --deployment-revision "$revision"
```

At `0f2caac0356e`, the hosted packet contained 12 packages, 17 direct dependency
edges, 639 Product sources and 13 Build sources. Its 20,248,808-byte arena
produced a 20,262,400-byte packet with SHA-256
`5516f0092fc32a7e2035d3b84be16c5e2b2e1d22b599d789b73819cb19b2e492`.
The independent Omega source-row reader and the Git blob comparison verified
every path and source byte. The explicit package edges describe the selected
deployment. Running the authored Builds and checking their grants remains a
constructor responsibility.

At `a675929dc4bc`, the hosted deployment grew to 642 Product files and 13
Build files across 12 packages (20,519,712 bytes, SHA-256
`fbf5340e1afe1634011231951059b3c6e2a08e6ae218471fa70335f67f4f1159`).
The Omega reader in the same origin check streamed the entire packet. It
checked the supplier and path of every selected Build, including the rule
that only a package lacking a local root Build can use the unique core
default. It published the original source spans after EOF. Git verification
then compared each complete file to its pinned blob.

The ordinary Product bodies alone occupy 16,931,063 bytes. All Build bodies,
names, aliases, paths and the entry name together occupy 162,639 bytes. The
construction compiler's native executable and its stamped second generation
each returned status 252 and no output on the full packet. Build selection
can therefore be checked separately on the complete deployment while the
compiler's 192 KiB retained-source limit still applies to code generation.
Running the Build bodies and checking platform services remain later stages.

### Rebuild the ordinary CLI with its published Linux executable

At `094f0e9697e7de699934b49cb311cca3f14a9f3e`, the Rust compiler built
the ordinary Omega-written Linux CLI from `source/application/build.omg`. All
259 registered tests in eighteen groups passed in Psi and native execution.
The published CLI was 12,147,592 bytes, SHA-256
`d45e300bbaa6f5098615e123f0d946872faa330a7d9d91fb6af103c66617edbb`.

To repeat the recursive build, point `checkout` at that clean revision and
`published_omega` at the absolute path of that Linux executable.

```sh
trial=$(mktemp -d)
ln -s "$checkout/source" "$trial/source"
mkdir "$trial/build"
(cd "$trial" && "$published_omega" build --target linux_x86_64 \
    --build-dir build source/application/build.omg)
```

The published CLI loaded 199 files (13,972,087 bytes, eleven packages) and
indexed 45 files with 6,321 declarations. It exited 1 without an output
executable. Index error 237 pointed to byte 34,360 in the streaming arena,
byte 1,592 of `language/core/cryptography/blake3.omg` (line 54, column 26).
The source selected `|nat|::Nat::IncreasingTo(64u64)` through a core-relative
`use math/nat.omg`.

In a diagnostic copy, qualifying just that import as
`{omega}/language/core/math/nat.omg` let the same binary index 197 files
with 25,013 declarations. It next refused a bounds check in `lexer.omg`.
The reproducible optimized rebuild of the ordinary CLI still requires an
executable that can publish and run the unmodified Product again.

### Replay the selected hosted Build

The production Build opened the complete Git source at `a675929dc4bc`,
evaluated `build.omg`, and selected `product.omg` as its interpreted
successor. Replaying that Build on the 655 verified files alone stopped at
`admit.omg:13`: an explicit import of
`representations/operation-evidence/value_ranges.omg` crosses a nested
standalone Build boundary within the psi-to-code package. The compiler
excludes the nested package from its initial subject inventory and admits
this file on demand. The standalone capture now reads explicit additional
Product imports from [the pinned source list](hosted-imports.sources).

The following comparison runs the ordinary Rust Build planner as an explicit
comparator. Both runs use the same Linux x86-64 target and the same immutable
installed library. One starts with the complete Git `source/` tree and the
other with only the verified deployment files. The runner compares the
interpreted successor, application name, requester-local Product edges,
selected sources and optimization settings before Product code generation.
The `reference.tsv` and `frozen.tsv` outputs retain the two observations.

The hosted graph can include a package inside another package's directory.
Each such root needs its own Build. The Git check rejects any file claimed
by two package inventories. Replay attributes selected imports to their
declared owner and uses one installed library outside both snapshots.
Test files can require an import during loading even when Product selection
later drops it. For each such entry in [the pinned list](hosted-imports.sources),
replay withholds the file from its private tree and requires the planner to
report that missing import. Replay restores every file before comparing the
complete plans.

```sh
mbx build --release -p package-manager --example bootstrap-hosted-build
omega build --build-dir /tmp/replay_hosted_build tests/bootstrap/independent/replay_hosted_build/cli/build.omg
/tmp/replay_hosted_build/omega-program --revision "$(git rev-parse HEAD)" /tmp/omega-hosted-plan \
  --plan-runner "${CARGO_TARGET_DIR:-target}/release/examples/bootstrap-hosted-build" --omega omega
```

At `f1d28572a87d`, the repaired 20,566,032-byte packet contained 643
Product units and 13 Build files (SHA-256
`a2c4cab491b30110e4c269a93b82f49b976d940e0cd9d9ebd774f1277a906c7c`).
Both executions selected Application `omega`, the same 17 Product edges
and ten optimization rules (mask `472877960873902206`). The handoff recorded
457 selected source instances across 436 paths. Each instance's package,
Build or Product scope, origin, and SHA-256 matched. Both TSVs hashed to
`15270d7a7fc5b3aecea37754534b556ecc4c94859d5140686c2020dacb1c9c13`.
Removing the observed `compiler_foundation` → `wire` edge failed the graph
comparison. The runner writes the list derived from the reference's selected
sources to `hosted-imports.sources` before comparing it with the capture's
pinned list.

Removing only the first Build's `dependency::add(builder, system)` call
from a copy of this frozen tree left the application, Product edges and
optimizer mask unchanged. The Build-scope instance of
`installed/system/time/time_host.omg` disappeared. Its Product-scope instance
remained because `product.omg` registered that supplier separately and
used a deferred service designator.

To compare requester-local issuance against the ordinary graph, retain the
ordinary test-group events in the replay above and run the scoped observer:

```sh
/tmp/replay_hosted_build/omega-program --revision "$revision" "$work/ordinary" \
  --plan-runner "$plan_runner" --omega omega --test-group-requests --dependency-reach
omega build --build-dir /tmp/hosted_requests tests/bootstrap/independent/hosted/hosted_requests/cli/build.omg
/tmp/hosted_requests/omega-program "$work/ordinary" "$work/issued" \
  --evaluator "$epsilon_evaluator"
```

The observer keeps every original package, dependency edge and Build file. Its
13 Product files supply the entry, fixture namespace, services, native
provider and POSIX loader declarations used by the requesting Builds.
The loader lives under `source/library/system/` but has its own package
root. Each scoped file must match its Product owner, path and bytes in the
ordinary plan. The observer executes the root's preparing stage through
the ordinary constructor sequence and runs the original successor and the
ordinary package Build bodies. For each issuing package the comparison matches
its reached path or bundled-source registration to the supplier's captured root
and checks the resulting edge against the ordinary handoff. The JSON report
retains the originating Build's group count, optimization tags and the owning
source coordinate for every service in a dependency ceiling. At
`f1d28572a87d` the ten ordinary package Builds executed 90 statements and
issued 17 Product registrations and 43 test-group requests. The root
accounted for 18 groups and ten optimization selections. Fifteen service
occurrences across two registrations matched the ordinary per-edge counts.
For the root, the ordinary compiler recorded twelve checked service
identities. For `compiler_source_to_psi` it recorded two checked identities
and the deferred Product path `|vmem|::OsPageMemory`. The scoped observer
compares the deferred path at the exact Build operand with the ordinary
handoff. The complete Product checks its declaration in the admitted
`system/virtual_memory/virtual_memory.omg`. The ordinary ceiling
reports matched byte for byte (SHA-256
`dda2fd0b282da3bbb9ed4bc2a58dd905158c4594df93ab505f6135a7f42cfbb6`).
The system package's platform provider installation and the final Product declaration join remain
separate checks.

To compile the same observer before an Omega binary exists, prepare its
Epsilon source and support bytes from the verified replay. Use the
[constructor publication steps](#publish-a-constructor-for-the-selected-hosted-product)
with `observer.epsilon` as the source and the prepared directory for
`whole_request --frame-result`. Run the compiled observer against the
same replay from the same checkout.

```sh
/tmp/hosted_requests "$work/ordinary" "$work/prepared" --prepare
# Compile "$work/prepared/observer.epsilon" through Epsilon, Delta and Gamma.
/tmp/hosted_requests "$work/ordinary" "$work/issued-native" \
  --constructor "$observer" --seconds 900
cmp "$work/prepared/observer.epsilon" "$work/issued-native/observer.epsilon"
cmp "$work/prepared/scoped.bin" "$work/issued-native/scoped.bin"
```

The compiled route requires a refusal on a truncated deployment before
checking the complete observation against the ordinary plan. Keep the
compiler inputs and intermediate outputs to establish the executable's origin.

The observer asks the Epsilon compiler for the [boundary service parents](../../../wiki/spec/build/calling_plans.md)
of each checked declaration. For example, the loader's `ForeignCodeExecution`
also contributes `Unsafe`. The report retains the two source coordinates
and counts each distinct declaration once per dependency. The comparison
checks the service count on each edge, exact core identities and deferred
operand paths. It records the planner's package-owned identities separately.

On macOS ARM64 the compiled Epsilon observer at `b89a9058f60` ran twice on
the `cffe9d4be687` deployment. The 259,355-byte scoped packet retained all
35 packages and 36 Build files. The 33 ordinary Builds ran 256 statements
and issued 115 test-group requests. The comparison matched all 72 Product
edges, the root's 18 group requests and ten optimization choices. The 17
authored service references contributed 18 entries with the inherited parent.
Both observations contained the same 5,889 bytes (SHA-256
`8ba316a5158cd4b4131ca0b569984b22506106b133d426bb23b65563e909141b`).
The observer stops before full Product admission and platform execution.

The comparison also emits `selected-product.bin` using captured ordinal order.
For each Product instance it checks the requester, path and source digest,
remaps the entry ordinal, and keeps all 12 packages, 17 edges, 13 Build
sources and requester-local Build selections. The Build observations use the complete
Git checkout and the complete frozen deployment, respectively. The projected
packet describes their **output**. The compiled comparison below uses that
output as the separate approved input to a constructor.

The bundled system Build explains one concrete difference between the two
customers. Its 125,567 bytes are identical at `a675929dc4bc` and
`f1d28572a87d`. The seed-origin Build demand walk on the construction packet
selected 246 source files. All 246 have identical bytes in the 643-unit
hosted capture. The 425-unit projection retains 199 of them. The remaining
47 total 503,035 bytes, and 21 are explicit imports of `system/build.omg`.
Removing just `system/bindings/console_process_posix.omg` from a full sibling
source tree and its selected installation caused the ordinary Linux planner
to return `MissingBuildImport` at `system/build.omg:76:5`. The complete
sibling produced the same 18 root test-group requests. A replay that must
execute supplier Builds therefore needs inputs beyond the root's final
Product source roster.

| Frozen handoff at `f1d28572a87d` | Source instances | Bytes |
| --- | ---: | ---: |
| Selected Product bodies | 425 | 17,087,498 |
| Selected Build bodies, including the nine compiler-supplied modules | 32 | 271,493 |
| Selected Product packet, including Build rows, bodies and metadata | 425 Product + 13 Build rows | 17,253,593 |
| Complete pre-Build deployment | 643 Product + 13 Build rows | 20,566,032 |

The selected packet's SHA-256 is
`4764dce15bec2773ccc86a35388e83a9fa47d5aa0502650717a399db5ba4f04a`.
The largest selected Product package, `compiler_source_to_psi`, contains
6,637,496 bytes in 64 sources. All selected Product bodies together exceed
the 16,777,212-byte Alpha tape payload by 310,286 bytes before any code or
metadata. The Alpha VM has a separate 128 GiB address space. An
independently supplied deployment can therefore serve as sealed input for
an interpreter or native stage without embedding all source in one tape.
The seed-derived Epsilon evaluator can run the first authored hosted Build
on its captured bytes. At `f1d28572a87d` it selected `product.omg` and
registered the bundled `system` supplier. The parser found 25 leading
imports in the selected successor. Its `{system}/time/time_host.omg` import
resolved to the 2,751-byte supplier source with SHA-256
`2cb1ca38809fa707c81e7e667ad6552c0ac35235ef28929256010e8682353d9e`.
The ordinary planner independently selected those bytes in Build scope.
Removing the registration kept the successor path and produced an empty
registration list on Epsilon.

The elected 7,021-byte `product.omg` has 46 Build statements. Executing its
unchanged body in the isolated ground evaluator selected application `omega`.
The first request, at byte 1,424 (line 29), enabled `ControlFlowCleanup`. The
ten executed requests reproduced the ordinary planner's mask
`472877960873902206`. Four subsequent path registrations were issued before
the local named `interpreter` at byte 3,124 required a spelling also present
in the target vocabulary. This body observation supplies the package name
independently. The ordinary planner's 17 registered Product edges and the
complete deployment's custody and dependency checks have separate receipts.
The ordinary Build selects the toolchain module
`compiler/<build-prelude>/Optimizations/mod.omg`, SHA-256
`b6638997fdeac3f1d3512283db153ff956d8d195607a9e78113b6b77672e582b`.

With Build locals and target values resolved at their statement boundaries,
the same 7,021 bytes selected all ten choices and issued eight path
registrations. The standalone body next requested the twelve service
references in `system_reach` (line 64, byte 3,902). Resolving this array
requires the imported service declarations and the preceding Build's supplier
scope.

The scoped Epsilon observation kept all 12 package declarations, the 17
declared edges and 13 authored Build sources from the original capture. It
supplied seven Product files for the main entry, test fixtures and the
service declarations. Its 161,226-byte deployment had SHA-256
`8c7887ae8db1358ebd8b080f642bce9ef9a85c2fdf4fd1305cba16d968143287`.
The initial Build issued the bundled system registration and the successor's
import resolved in that scope. The ground evaluator then completed all 46
statements of the original `product.omg` (SHA-256
`de30e5254a03d47a40e0b5cded1daf7722f84e2a299745071a330e809694fe61`).
It issued nine root dependency registrations, retained twelve service
declarations for the system ceiling and recorded all ten optimization choices.
The full graph also includes dependencies registered by supplier Builds.

The final eighteen statements issued test-group declaration requests under the
successor's `build` machine. The first registered `|app_fix|::AppUnitTests::run`
with no fixture adapter. Each of the other seventeen supplied its own
requirement and adapter. The ground evaluator retained the Build author,
call site and both declaration operand intervals. All source coordinates
agreed with an independent ordinary planner run on the complete checkout
and on the frozen deployment. Pass `--test-group-requests` to
`replay_hosted_build` (`tests/bootstrap/independent/replay_hosted_build/cli`) to write and compare both ordered TSVs. At this
revision both hashed to
`bc3d6605767f0caf8727cf99f229feb8013d332b846531acb2ac4a13ad046b00`.

The ground compiler resolves each concrete test-group formation in its Build
author's Product scope, including calls in inactive helpers. It matches a
requirement to its ordinary trait and an optional adapter to its visible
Product machine body. The active Build records their syntax identities beside
the authored coordinates. A repeated active registration of the same
requirement produces a refusal at the second call. A missing member or wrong
adapter kind produces a refusal at that operand. An unserved application or a
bare lookup with an incomplete package inventory preserves a coverage refusal.
For an ordinary trait with one concrete Unit requirement, Product
typing resolves a direct `satisfies` clause in the machine's source file.
The member must match the requirement's parameter and result types. Its
unguarded Trap and divergence permissions must fit the requirement's
ceilings. The ordinary body checker still enforces the machine's own crash
declarations and checks the types of its statements. Generic requirements,
callbacks, by-value parameters, explicit results and additional contracts retain
a coverage refusal in this profile. A selected dependency trait keeps its
original source coordinate across Build replay, including when the Product
entry has no direct import of that trait.

The frozen ordinary roster contains 42 satisfiers of `AppUnitTests::run` in
nine files. The seed evaluator parsed a 7,810-byte projection containing the
original 42 machine declarations, their explicit file imports and the
requirement. The production conformance checker resolved all 42 edges, each
at the original declaration's location in the projection. The fixed source
arena hashes to `f7a87b58dab092dac62ea269c83207587af147f35afb06e97926266d1f44f5a0`.
The 677-byte observation hashes to
`4e529da94896909cb04e881cc6dd39b4f101bd1ae63cdf83ee4b72cabcf62ec0`.
The full body type and execution verdicts belong to separate Product and
Test runs. The approved `ordinary-test-declared` and `ordinary-test-stronger`
deployments exercise ordinary Product checking on the seed construction
route. The `ordinary-test-` refusal controls cover the file alias, member
identity, argument and return types, crash ceiling, and an ill-typed body.

For a mutable reference parameter, Product checking resolves the referent in
each declaration's authoring file. The arguments must agree in position,
access and checked referent. The `mutable-satisfaction-call` deployment passes
two distinct records through file imports with different aliases. Its
satisfier reads the second and writes the first. The emitted 525-byte Alpha
program returns 42 on both the reference evaluator and stamped Linux
(SHA-256 `91b00823bf097e03419a97bad0ba5729c738b48ce1fcb772347f4745bef0ad96`).
The signature checks and this direct call are ordinary Product operations.
Selected Test execution also requires specializing and calling the registered
fixture adapter.

At `64f2adf2a19b`, seven seed evaluator inputs covered the complete
259-declaration roster across 18 registered requirements. Each input
preserved the original declarations, package ordinals and dependency edges.
The production checker resolved all 42 nullary and 217 mutable-parameter
satisfiers, and the callable signatures of all 17 supplied adapters. Each
observer returned 42. Running the selected Test bodies through their adapters
is a separate qualification.

When replaying a hosted Git revision, the adapter reads its explicit package
and dependency declarations from that same revision. This preserves the
original package ordinals and edges across later graph changes, including
the addition of the `compiler_psi` package. The frozen packet and ordinary
Build reports must still match their original hashes.

The root-group observer uses the same preparing stage and the exact
`app_test_fixtures.omg` selected by the root's file alias. It compares the
Product definition spans retained by the active Build to the ordinary
requests, in order. The entry, fixture and service declarations come from the
scoped Product projection described above. The 425- and 643-source
deployments retain separate custody and execution gates. Discovering
satisfiers and invoking test adapters belong to the test planner and runners.
Applying the ten selected optimization rules remains a separate compiler
operation.

For the original 643-source capture, the 167,174-byte projection reproduced
SHA-256 `ea5b831f4ab2dd44dda134deabd3db14d1a43748591af06f74c2baae1c2825d8`.
Running the seed-built Epsilon evaluator on the approved projection produced
a 1,409-byte observer result with SHA-256
`64791cb1a9fb47cc2334d92ccc0eea5eb4345350777d183c3474bee5030e440f`.
All 18 reached requirements and 17 supplied adapters matched their declaration
sites in `app_test_fixtures.omg`. The first requirement, `AppUnitTests::run`,
selected the trait name at bytes 996–1008 and signature name at 1023–1026 in
that file (half-open offsets). The root formed it without an adapter.

```sh
omega build --build-dir /tmp/test_group_join tests/bootstrap/independent/hosted/test_group_join/cli/build.omg
omega build --build-dir /tmp/hosted_build_stage tests/bootstrap/independent/hosted/hosted_build_stage/cli/build.omg
/tmp/test_group_join/omega-program "$work/ordinary" "$epsilon_evaluator" "$work/joined-groups"
/tmp/hosted_build_stage/omega-program /tmp/omega-hosted-plan \
  "$work/hosted-stage" --evaluator "$epsilon_evaluator"
omega build --build-dir /tmp/process-domain tests/bootstrap/independent/services/process_domain/cli/build.omg
/tmp/process-domain/omega-program "$work/hosted-stage-product" \
  --deployment stage-hosted-registration --evaluator "$epsilon_evaluator"
```

The second command executes the same checked-in preparing Build followed by
a small authored final Build. The resulting Alpha program calls a function
from the registered supplier and exits 42. This construction path supports
default path and bundled registrations with an empty service ceiling for
a supplier independently present in the final dependency graph. Each stage receives a fresh set of Build
registrations. The final Product's edges still require final registrations.
The ordinary hosted `product.omg` uses additional helpers, permissions,
providers and optimization selections.

The planner here came from the Rust compiler. The seed-origin route must
still emit and run the hosted CLI using its platform providers, then use
that executable to reproduce the selected optimized Product.

On Linux x86-64, the offline launcher below rebuilt Beta, Gamma, the Delta
compiler, and the Epsilon compiler from the audited seed and repository inputs:

```sh
tests/bootstrap/linux_x86_64/bootstrap --delta . "$work/compiled" "$work/compiler.dcreq"
"$work/compiled/successor" < "$work/whole.epsilon" > "$work/module.out"
```

The rebuilt Epsilon compiler (SHA-256
`063edab5642db52ceab8f681c12991d9edb776d16591d1d51097d1f97d73553e`)
returned status 253 and wrote zero bytes on the 24,267,073-byte
`whole.epsilon`. Its [construction input adapter](../../../bootstrap/delta/compiler/support/construction.gamma)
admits 8 MiB. Here the constructor's source contains an independently approved
copy of the complete deployment. The compiled route stops at this input bound
before it can check the constructor source.

The Epsilon constructor borrows the source arena from its sealed stdin.
Unapproved inputs and v1 retain an 8 MiB bound. A v2 request byte-matched
against an independent deployment can use the approved extent. The header
must account for every remaining table and arena byte. The seed-built
64 MiB evaluator exercised this payload check on the entire original and
selected packets, including truncated and trailing views, an undersized
approval, and the 8 MiB boundary. These are observations of the payload
check.

The capture adapter and the independent Omega deployment reader accept up to
2,048 packages, 4,096 direct dependencies and 16,384 combined Product and Build
source descriptors. The reader accepts at most 2,048 Build files and checks
every package's selected Build file, including whether a local root prevents
fallback to the core default. It checks these limits before publishing rows.

The v2 constructor admits up to 2,048 packages, 4,096 direct dependencies
and 16,384 combined source descriptors, including at most 2,048 Build files,
only after matching the entire request to its independently embedded deployment.
It checks the counts before loading syntax. Guest requests retain the
64-package, 256-edge and 512-Build-file limits.
The temporary Build scope occupies one source descriptor during its
activation. Original source ordinals, package owners, path spans and byte
coordinates stay available to the resolver. The per-file directory can
retain a parser for every Product ordinal in a sealed deployment. Unused
dependency files have no retained syntax slot. Guest-only requests retain the
previous 512 Product-row header and 511 Product rows plus one active Build.

The `retained-product-files` fixture demands all 604 Product files. Two
files together exceed the pooled expression table. Product checking then
retains each subject file and resolves a call to the last supplier file.
`retained-product-files-invalid` changes that call's result from `42` to
`true` and expects the type error at the last file's original byte offset.

The `wide-capture-import` fixture has 515 Product files and four authored
Build files. It includes two suppliers of `late.omg` with different results.
The application imports the file at ordinal 513 through its dependency.
`wide-capture-invalid-import` makes the ill-typed neighboring file at ordinal
514 reachable. `wide-capture-unregistered-edge` leaves the Product and edge
tables intact but removes the corresponding registration from the Build.

The 35,743-byte positive packet emitted a 91-byte Alpha tape with SHA-256
`89c168d0ccac7abe8134e493a4423c4aff7e86703349f974ee9b7d00b43ef15f`.
The Linux seed and Alpha model both returned 42. Making the ill-typed file
reachable returned a type diagnostic at its original arena byte 17,317.
The predecessor constructor refused the identical positive input at its
header with guest status 3.

A separate stage run checked the full 20,566,032-byte hosted archive against
its Git tree and entered the Epsilon decoder immediately after custody. All
643 Product and 13 Build rows reached the root Build. The pre-transfer
implementation returned guest status 2 at original byte 20,412,716. With
the executed Build transfer enabled, the actual `source/application/build.omg`
issued one registration. The constructor matched the physical `system`
supplier at package ordinal 10 and selected its own 7,021-byte `product.omg`
at Build ordinal 1, original byte 20,413,045. The stage observation stopped
at this successor. The 515-file programs separately exercise the ordinary
constructor's approval comparison through emission and refusal.

With the 2,512,419-byte compiler closure (SHA-256
`797f5ab76774e4bb6f0e55f796fb828d10eb0961bbdd5d72645486ac672b3455`), the
complete independently approved constructor for the original archive was
24,673,233 bytes (SHA-256
`0519b9bc6327282aac86601616482f3b25b550a7bccb1f6e3173ae30e28a2301`).
Its sealed Epsilon evaluator request was 45,239,317 bytes (SHA-256
`4103963d2099f6f7e65bc488a5c06f3dffd94398adb3abd35353faa711452179`).
These identities can be reproduced with the complete v2 [`whole_request`](whole_request/)
command above and `revision=$(git rev-parse f1d28572a87d)`.

```sh
omega build --build-dir /tmp/process-domain tests/bootstrap/independent/services/process_domain/cli/build.omg
for selection in wide-capture-import wide-capture-invalid-import wide-capture-unregistered-edge; do
  /tmp/process-domain/omega-program "$work/$selection" \
    --deployment "$selection" --evaluator "$work/evaluator-profile/deployed-evaluator"
done
```

A longer control, `wide-capture-retained-import`, adds two subject files
with 250 constant initializers each. Their 16,500 expression nodes exhaust
the pooled 16,384-node syntax table. The ordinary compiler then loads the
imported leaf at original ordinal 513 through the per-file directory. The
60,203-byte packet has SHA-256
`3a7df207f1ca9939970c584a9b5d8606b969651b1e3d6af0ba95fb26718baeb9`.
The complete constructor with SHA-256
`4a14132dbc3805778499bde4a067930ca938dbea46e67a5d23008a2a108e49af`
produced the same 91-byte tape as the 515-file control under the seed-native
Epsilon evaluator. The Linux seed and the independent Alpha interpreter each
returned 42 with empty output.

```sh
/tmp/process-domain/omega-program "$work/retained-import" \
  --deployment wide-capture-retained-import --evaluator "$work/evaluator-profile/deployed-evaluator"
```

The Omega construction application streams up to 8 MiB of arena bytes.
It retains up to 320 KiB including names and paths, with at most 64 authored
sources and 192 KiB per authored source. Both its native executable and
stamped second generation returned status 252 with empty
stdout and stderr on the 20,566,032-byte original and 17,253,593-byte
selected packet.
The CLI also binds its entry to hosted targets and uses filesystem,
argument and clock services. Executing a CLI built through the bootstrap chain
requires an appropriate target and providers. The source inventory check alone
establishes neither build admission nor a hosted compiler executable.

### Run a captured same-package Build successor on Epsilon

The Epsilon constructor follows literal `BuildProduct::InterpretedBuild`
entries in a dependency-free application. Each preparing file contains
one checked Build entry that assigns the next package-relative file. The
constructor consumes every supplied Build row and runs the final entry
with a fresh plan. Preparing stages can also register the suppliers described above. Explicit
aliases, distinct Build-only suppliers, generated roots and directory grants
require further evaluator support.

```sh
omega build --build-dir /tmp/process-domain tests/bootstrap/independent/services/process_domain/cli/build.omg
omega build --build-dir /tmp/service-reach tests/bootstrap/independent/services/service_reach/cli/build.omg
/tmp/process-domain/omega-program "$work/staged" \
  --deployment current-package-successor --evaluator "$epsilon_evaluator"
/tmp/service-reach/omega-program "$work/stage-controls" \
  --evaluator "$epsilon_evaluator" --case build-nested-successor-chain \
  --case build-successor-missing --case build-successor-cycle
```

The same 2,785-byte deployment returned guest exit 2 at source-arena byte
1,926 before successor handling. The seed-built Linux Epsilon evaluator
then emitted the same 23-byte tape as the original single-stage Build
(SHA-256 `a67b9f0651b3964be32d422560bea768c40f95b3280feb2d67f91abff3889921`).
The Alpha reference halted at `0xfffffeff` and the stamped Linux process
exited 255, both with empty output. The ordinary Rust Build planner
separately selected the same application and followed an additional
`config/prepare.omg` stage when supplied.

## Linux construction image size

On Linux x86-64, the offline live-pair route rebuilt Beta and Gamma, then
generated three identical native Gamma compiler binaries (SHA-256
`4791e75194d39340b85bb235e97ac2db4e5864241a2522f9ca2df017ebe9a08b`).
Its Delta compiler built the Epsilon compiler from the same immutable request
used below. The next stages consumed the three-package construction deployment
at `a675929dc4bc`, with the independently approved packet embedded in the
Epsilon entry. The Epsilon compiler and Delta compiler were both seed-built.

| Stage | Input bytes | Result | Wall time | Peak RSS |
| --- | ---: | --- | ---: | ---: |
| Epsilon → Delta module | 6,541,393 | 41,393,377 bytes, SHA-256 `c253f73aa399ae4f0dfd818b9df28fd7e35b95723bc48247f150e7d51e72a435` | 316.79 s | 9.65 GiB |
| Framed Delta → Gamma | 41,508,588 | 116,084,761 bytes, SHA-256 `0080ef473590ff87e98383d19d600ee344511cc17da5d03f32f6f39ed3503743` | 368.77 s | 8.51 GiB |
| Gamma → stock Linux ELF | 116,084,761 | Exit 254 at the 128 MiB publication bound, zero stdout/stderr | 514.71 s | 14.04 GiB |

Two earlier attempts to compile the same Gamma stopped at host memory
reserves. The completed stock attempt used 360.01 CPU seconds and reached
the compiler's own refusal. Make the larger image profile explicitly from
the fixed-point Linux compiler and the [two publication provisions](../../../bootstrap/gamma/compiler/linux_x86_64/image-size):

```sh
omega build --build-dir "$work/linux-image-cli" tests/bootstrap/independent/native/linux_image_compiler/build.omg
"$work/linux-image-cli/omega-program" "$work/compiled" "$work/image-profile" --check-output-bounds
"$work/image-profile/gamma-image-compiler" < "$work/omega.gamma" > "$work/omega"
```

The first source selection builds a compiler that gives its generated
publisher a 256 MiB output buffer. The second selection uses this buffer
and permits 256 MiB ELF images, including the 216-byte ELF header and startup.
Its generated applications retain their ordinary 128 MiB output budget.
The buffer ends at the existing pair heap boundary. Both generations compile
ordinary Gamma source. Compiling the second source twice produced the same
55,141-byte image publisher (SHA-256
`c0d6a6b0ba7bc64a126c4306e1b031777a3741debbf4ef336f6d2baa9f7ae1e9`).
The optional controls exercise the output budgets and ELF publication
separately. They append one inert field to the scalar program during final
label layout. At exactly 128 MiB and 256 MiB, respectively, the stock and
wide publishers produced ELF images that ran and wrote byte 42. One extra
byte made each publisher exit 254 with zero output.

### Compile Epsilon on the deployment input profile

The construction profile admits 128 MiB of Epsilon source. A frozen
constructor contains the package's approved input as a quoted literal in that
source. Independently, the resulting application must be able to receive the
complete guest request at invocation. Packing the source literal leaves that
request unchanged. At `c57613b13e6` it occupies 73,526,662 bytes.

The optional deployment compiler below limits the Epsilon source to 64 MiB.
Its default `--application` step keeps the 128 MiB construction input limit.
The constructor compares the complete packet before reading the header.

```sh
omega build --build-dir "$work/deploy-cli" tests/bootstrap/independent/epsilon/deployment_compiler/cli/build.omg
omega build --build-dir "$work/whole-cli" tests/bootstrap/independent/whole_request/cli/build.omg
omega build --build-dir "$work/delta-lit-cli" tests/bootstrap/independent/delta/delta_literal_compiler/cli/build.omg
"$work/deploy-cli/omega-program" \
  "$work/compiled" "$work/deployment-compiler" --source "$work/whole.epsilon"
"$work/whole-cli/omega-program" "$work" \
  --frame-result "$work/deployment-compiler/module.out"
"$work/delta-lit-cli/omega-program" \
  "$work/compiled" "$work/packed" --controls --request "$work/omega.dcreq"
"$work/deploy-cli/omega-program" \
  "$work/compiled" "$work/deployment-program" --application "$work/packed/product.gamma"
"$work/deployment-program/deployed" < "$work/product.bin" > "$work/constructed.out"
```

The seed-derived deployed compiler at `88e4fccf041f` measured 875,898
bytes (SHA-256 `7f5ac833a08ba62349ae3c6f884746faeaed12efdb428845734c4582b0068f28`).
Short source and the valid 8,388,609-byte source produced identical linkable
Delta modules. The stock compiler returned 253 on the latter. The deployed
compiler issued the source diagnostic at exactly 64 MiB and returned 253 on
one further byte. A generated Epsilon application then read the final guest
byte at indices 0, 8,388,607, and 8,388,608, returning 7, 42, and 19. Application publication requires the original complete construction
support member to occur exactly once. Its wider transport leaves the
constructor responsible for comparing the approved deployment against the
separate invocation bytes before reading its Build or Product.

### Compile the packed deployment's Delta source

The approved Alpha input at `8717d8478c4`, captured with the entry selection
from `3315450e49f`, produced a 60,378,226-byte Epsilon constructor with
`--pack-spaces`. Compiling it with compact byte trees produced 100,076,517
bytes of linked Delta code (SHA-256
`4115a93318862ae5d327656b06490e7071eec84209a5bd0fe7ea926c3eb67307`).
That exceeds the ordinary profile 2 source limit of 64 MiB.

Use the seed-built Linux stages from the preceding section. After framing
the Epsilon compiler result, select the larger packed Delta compiler.

```sh
omega build --build-dir "$work/delta-lit-cli" tests/bootstrap/independent/delta/delta_literal_compiler/cli/build.omg
"$work/delta-lit-cli/omega-program" \
  "$work/compiled" "$work/deployment-delta" --full-deployment --compact-ropes \
  --controls --request "$work/omega.dcreq"
```

This variant admits 128 MiB of Delta source and at most 256 MiB of emitted
Gamma. It uses the Linux live-pair backend and the same output buffer as
the large image publisher. The adapter verifies the complete original
support section before substituting the packed implementation. The checks
cover profile 1, both profile 2 source limits, changed support bytes and
literal execution. The deployment compiler records the selected producer
and limits in `result.json`. Publication of a Gamma program and execution
of its application are separate checks.

### Receive a complete application packet on Linux x86-64

The Alpha deployment at `8717d8478c4` occupies 177,996,957 bytes. It exceeds
both the 128 MiB construction adapter and the Linux executable's 131 MiB
stdin buffer. Keep the approved packet from the original capture. A fresh
capture from a later checkout can change the input while the constructor
still expects every byte from the original revision.

Run from the repository root with the [native route prerequisites](README.md#probe-compiler-package-closures).
Use a fresh work directory. The two links give the deployment tools the
same seed-built executables under their offline stage names.

```sh
set -e
tools=tests/bootstrap/independent
revision=$(git rev-parse HEAD)
run=$(mktemp -d)
work="$run/deployment"
omega build --build-dir "$run/bin/route" tests/bootstrap/route/cli/build.omg
omega build --build-dir "$run/bin/whole" "$tools/whole_request/cli/build.omg"
omega build --build-dir "$run/bin/deploy" "$tools/epsilon/deployment_compiler/cli/build.omg"
omega build --build-dir "$run/bin/delta-lit" "$tools/delta/delta_literal_compiler/cli/build.omg"
omega build --build-dir "$run/bin/linux-img" "$tools/native/linux_image_compiler/build.omg"
omega build --build-dir "$run/bin/construct" "$tools/construct/cli/build.omg"
"$run/bin/route/omega-program" "$run/route" --gamma native --delta native --epsilon native \
  --case omega-byte-classes --profile construction --live-pairs --seconds 600
mkdir "$run/compiled"
ln -s "$run/route/cold/gamma-compiler" "$run/compiled/gamma-compiler"
ln -s "$run/route/delta-compiler.elf" "$run/compiled/program"
"$run/bin/whole/omega-program" "$work" --deployment-revision "$revision" --pack-spaces
"$run/bin/deploy/omega-program" "$run/compiled" "$work/epsilon" \
  --compact-ropes --source "$work/whole.epsilon"
"$run/bin/whole/omega-program" "$work" --frame-result "$work/epsilon/module.out"
"$run/bin/delta-lit/omega-program" "$run/compiled" "$work/packed" \
  --full-deployment --compact-ropes --controls --request "$work/omega.dcreq"
"$run/bin/linux-img/omega-program" "$run/route/cold" "$work/image" --check-input-bounds
"$run/bin/deploy/omega-program" "$work/image" "$work/full" \
  --application "$work/packed/product.gamma" --full-input
"$run/bin/construct/omega-program" --prepared-revision "$revision" --input "$work/product.bin" \
  --epsilon-compiler "$work/full/deployed" --output "$work/omega0_compiler_bytecode.tape"
```

The last command reconstructs the Alpha packet and manifest from Git and
checks both files before invoking the constructor. It checks them again
before publishing any tape. Even on a zero guest exit, the publisher
rejects empty output, an OCOUT refusal prefix, or a tape larger than the
16,777,212-byte Alpha payload. A refusal returns a nonzero status. Inspect
`product.result.json` for the guest exit and any reported source locations.
The tape still needs to run on Alpha and rebuild the compiler.

The packed constructor for that packet produced 177,278,106 bytes of Gamma.
The Linux builder gives the deployment compiler 192 MiB to read that source.
The compiler then gives the application the same allowance to read the
packet. The application adapter enforces the same bound. The extra byte
used to detect overflow fits below the output buffer. The ordinary compiler
keeps its original limit. This profile changes neither the size allowed for the Epsilon
source literal nor the approval check on the packet. Reading the complete
input is a transport check. Building the product also requires publishing
its constructor and executing the package Builds.

### Plan a concrete target from the complete deployment

At `cffe9d4be687` the CLI bound six hosted entries and had no Alpha entry.
Give the embedding a concrete target to replay the Builds independently
of Product compilation. Keep the complete inventory. For example, at
`cffe9d4be687` the [backend target Build](../../../source/subsystems/compiler/psi-to-code/targets/target/build.omg)
imports `target_test.omg` for a test registration. The final Product
selection omits that file. The 939-file input includes it and all 36
Build files remain in their separate scope.

```sh
tools=tests/bootstrap/independent
revision=$(git rev-parse cffe9d4be687)
omega build --build-dir "$work/whole-cli" "$tools/whole_request/cli/build.omg"
"$work/whole-cli/omega-program" "$work/plan" \
  --deployment-revision "$revision" --plan-target macos_arm64
```

Follow [the compiled deployment steps](#compile-epsilon-on-the-deployment-input-profile)
with `$work/plan/whole.epsilon` as the source and `$work/plan/product.bin`
as the guest input. Targets that share an entry file use the same packet.
Changing the entry file changes the requested unit ordinal and packet digest.
The source and input travel separately on this route. At the revision above
the combined interpreter request exceeds 64 MiB.

The [plan check](deployment_plan.epsilon) resolves the target through the
Build prelude and verifies the selected entry's file and name after package
replay. Success produces the five bytes `00 2a 00 00 00` (guest exit 42,
empty stdout). A missing binding reports Incomplete. An invalid target,
a profile without an entry slot or a changed invocation refuses with exit 3.
Planning stops before Product admission, provider execution, optimization
or tape publication. Omit `--plan-target` for ordinary Alpha construction.

#### Pack spaces and repeated bytes in an approved deployment

Use `--pack-spaces` with `--deployment-revision` when the embedded source files
leave too little of the 64 MiB Delta source budget for the compiler. It works
for an Alpha constructor, a Build plan or a Product probe.

```sh
"$work/whole-cli/omega-program" "$work/packed-plan" \
  --deployment-revision "$revision" --plan-target linux_x86_64 --pack-spaces
```

The embedding encodes runs of four to 94 ASCII spaces as a tilde followed
by the run length plus 31. It doubles a literal tilde. Longer runs use
multiple codes and up to three trailing literal spaces.

For other repeated bytes, `~!` introduces a backward distance and a length.
Each digit is an ASCII byte from `#` to `}` with 35 subtracted. The first two
digits encode the distance minus one in base 91, most significant first.
The last digit encodes the length minus six. A match can therefore cover
6 to 96 bytes at a distance of 1 to 8,281 bytes. Package roots, `product.bin`
and the invocation format stay unchanged.

The encoder checks up to 32 recent positions with the same six-byte prefix
and chooses the longest match, preferring the closest on ties. It indexes
positions inside copies so later matches can start partway through an earlier
copy and continue into the bytes that follow. Space runs keep their separate
two-byte encoding.

The Epsilon constructor checks the literal against the independent input
before reading the header. It compares each space in place and requires
both streams to end together. For a back-reference it checks the distance
against the verified prefix and the length against the remaining request.
Each byte must match a strictly earlier byte, including when the ranges
overlap. A malformed code, changed byte or length mismatch exits 3 with
no guest output. Only the embedding
selects this encoding. The matched frame bounds the source arena.

### Find the first Product refusal after hosted Build replay

Use the same deployment with `--probe-target` to continue through service
admission and compile the entry resolved by Build. The embedding chooses
the target and compares the entire guest packet before reading its header.
The probe uses the ordinary construction compiler and never publishes a tape.

```sh
tools=tests/bootstrap/independent
revision=$(git rev-parse f4b4eede2a25)
omega build --build-dir "$work/whole-cli" "$tools/whole_request/cli/build.omg"
"$work/whole-cli/omega-program" "$work/probe" \
  --deployment-revision "$revision" --probe-target macos_arm64
```

Follow [the deployment compilation steps](#compile-epsilon-on-the-deployment-input-profile)
with `$work/probe/whole.epsilon` and feed the compiled constructor
`$work/probe/product.bin`. Keep the constructor's output in `probe.out`.
Use [construct](construct/) with the packet and its
`product.json` manifest to map a refusal coordinate to the owning Product
or Build source, line and byte column. The guest reports 1 for invalid
source, 2 for unsupported features and 3 for resource limits. A framing
failure reports 3 without a coordinate.

Success (`00 2a 00 00 00`) means the subset reached the publication step.
An unsupported optimization selection still reports Incomplete after
Product checking. A probe does not execute hosted providers, emit a native
image or establish an optimized self-rebuild.

### Publish a constructor for the selected hosted Product

The ordinary planner first runs on both source trees. After their source and
Build handoffs agree, `--prepare-selected-constructor` embeds the selected
packet and the verified package roots in the Epsilon constructor from the
specified compiler commit. It writes the source digest to `result.json`
and packs the canonical Delta support for the next stage. Keep the independently
supplied `selected-product.bin` for invocation.

```sh
tools=tests/bootstrap/independent
compiler_revision=$(git rev-parse 2e8eef12c1b1)
omega build --build-dir "$work/bin/deploy" "$tools/epsilon/deployment_compiler/cli/build.omg"
omega build --build-dir "$work/bin/whole" "$tools/whole_request/cli/build.omg"
omega build --build-dir "$work/bin/delta-lit" "$tools/delta/delta_literal_compiler/cli/build.omg"
omega build --build-dir "$work/bin/linux-img" "$tools/native/linux_image_compiler/build.omg"
/tmp/replay_hosted_build --revision "$revision" "$work/selected" \
  --plan-runner "$plan_runner" --omega omega --prepare-selected-constructor "$compiler_revision"
"$work/bin/deploy/omega-program" "$work/compiled" "$work/source-compiler" \
  --source "$work/selected/selected-constructor.epsilon"
"$work/bin/whole/omega-program" "$work/selected" --frame-result "$work/source-compiler/module.out"
"$work/bin/delta-lit/omega-program" "$work/compiled" "$work/packed-selection" \
  --request "$work/selected/omega.dcreq"
"$work/bin/linux-img/omega-program" "$work/compiled" "$work/image"
ln -s gamma-image-compiler "$work/image/gamma-compiler"
"$work/bin/deploy/omega-program" "$work/image" "$work/selected-native" \
  --application "$work/packed-selection/product.gamma"
"$work/selected-native/deployed" < "$work/selected/selected-product.bin" > "$work/selected.out"
```

For the 425 Product files selected at `f1d28572a87d`, the constructor at
`2e8eef12c1b1` occupied 21,203,904 source bytes. The seed-derived Epsilon
compiler published a 57,990,575-byte module. The aligned literal lowerer
published 116,538,774 bytes of Gamma against its 128 MiB limit. Selecting
the 64 MiB invocation budget added one byte of Gamma source. The Linux image
publisher emitted a 174,269,288-byte x86-64 constructor with SHA-256
`2bf51ada007d9684c8467d840e5fa61d974ac82575fa8d0e24f35e968137078d`.
This measures publication of the constructor. Its execution supplies the
separate guest observation in `selected.out`. Replaying all supplier Builds
requires the complete pre-Build deployment described above.

## Build from the seed

Start at the [Linux seed launcher](../linux_x86_64/README.md). [whole_request](whole_request/) prepares both the Epsilon interpreter and compiler requests for the hosted application. The active packet selects `source/application/main.omg` and the package graph from the specified checkout. The [bootstrap board](../../../TASKS_BOOTSTRAP.md#interpreted-variant-and-omega-self-hosting) tracks the remaining Product work.

The [previous build procedure](https://github.com/CathedralOS/Omega/blob/6d865a5b499c24c066eb523bd908cedf7308b8f6/tests/bootstrap/independent/WHOLE_REQUEST.md#build-from-the-seed) applies only to its recorded source revisions.

## Run the source fixture suites

Each [constructor fixture suite](../../fixtures/bootstrap/compiler_cases/) checks a
language feature against the independent constructor. Each row of
`cases.tsv` names an Omega file by its stem, then gives either `exit` and the
expected program status on Alpha, or `refuse` and the expected compiler status.
A refusal can also name its diagnostic location with two more tab-separated
fields. The first gives the zero-based unit index. The second gives the literal
text at the error. The runner checks that the constructor reports the first byte
of that text in the selected unit. The [static machine parameter cases](../../fixtures/bootstrap/compiler_cases/static_machine_parameters/)
check diagnostics in both the entry and an imported file.
For a single file the runner uses its exact bytes as `main.omg`. A case spanning
several files uses a directory with the case name. The runner packages its
`main.omg` first, then its sibling Omega files in filename order.

For cases that exercise package boundaries, `packages.json` records the ordered
packages, their source files, dependencies (`uses`), and optional numeric package
roles. A string in `uses` imports a package under its own name. An entry such
as `{"package": "provider_free_library", "as": "dep"}` lets the source import
that package with `use {dep}/read.omg;`, as in the [service identity cases](../../fixtures/bootstrap/compiler_cases/service_identity/).
The first file in the first package supplies the entry. Each package reads
files from its own directory under the case, or from an explicit repository
`root` when the test compiles maintained source. A local driver can join a
maintained package to exercise its package-private machines. Each listed file
must exist in exactly one of those directories. A suite can share its package
list across cases. For example, the [math-kernel tests](../../fixtures/bootstrap/compiler_cases/math_kernel/)
read the current kernel modules on every run. Pass `--case kernel-typing` to run
just the typechecker test.

Some suites also test declarations taken from the current compiler or system library. For example, the [typed slice runner](cases/typed_slices/main.omg) runs the [authored slice cases](../../fixtures/bootstrap/compiler_cases/typed_slices/) and checks that changing the index in the kernel’s own lookup produces a refusal. Run the suite-specific command (`omega run cases/typed_slices/build.omg -- <constructor> <out>`) to exercise both.

For example, run the floating-literal controls with the native constructor
at `$work/omega` and a new output directory.

```sh
omega build --build-dir "$work/compiler-cases" tests/bootstrap/independent/cases/compiler_cases/cli/build.omg
"$work/compiler-cases/omega-program" \
  tests/fixtures/bootstrap/compiler_cases/floating_literals "$work/omega" "$work/floating"
```

The [fixed-array result tests](cases/fixed_array_results/main.omg) compile the production BLAKE3
block-word loader and check all 16 little-endian words. They also carry array
results between files large enough to require separate parser tables. Run them
with the same constructor and output-directory arguments.

The [BLAKE3 compression tests](cases/blake3_compression/main.omg) run the unchanged IV,
block loader, and all seven rounds of the production compression function.
The two single-block cases compare all eight output words against the published
digests for empty input and `abc`. Each produced a 22,268-byte tape that
returned 42 on both the Linux seed and the independent Alpha interpreter.

## Construction progress

The seed-built Epsilon constructor has replayed this same 256-file v1
construction application at successive revisions. The 2,106,243-byte request
has SHA-256 `66964065c58c771db3046c807f4fe509ccb796ba30b223ecae84536fdd5f2f06`.
Each row gives the first source refusal on the complete request.

| Constructor revision | Packed source byte | Source location |
| --- | ---: | --- |
| `789a7dab71c` | 1,387,704 | `core/CompactBinary/compact_binary.omg:666`, the length separator in a fixed-array type operand |
| `2c6ea4bf4bd` | 1,395,607 | `core/CompactBinary/compact_binary.omg:813`, an applied static operand |
| `e4cee53018c` | 1,403,044 | `core/CompactBinary/compact_binary.omg:963`, a type equality |
| `b03651b9e14` | 1,411,421 | `core/access/access.omg:201`, the binder list on `view` |
| `b59a9441fde` | 1,411,861 | `core/access/access.omg:209`, the intersection in `Granted & Resident<P, Source>` |
| Epsilon source closure `a8e289da6ebe` | 1,412,570 | `core/access/access.omg:222`, the member selection after `ResourceProfileSupply::<Role>` |
| `2339828e952` | 1,417,459 | `core/activation.omg:18`, the `suspends?` clause on the bodyless boundary machine |
| Epsilon source closure `f425e307f7f1` | 1,432,796 | `core/allocator.omg:48`, the linear structural property on a record |
| `ab4ba62f41b` | 1,434,144 | `core/allocator.omg:81`, the opening brace of an irrefutable record binding (reported Invalid) |
| `3dfbf8a6332` | 1,436,381 | `core/allocator.omg:127`, the generic parameters of the Allocator boundary trait |
| Epsilon source closure `e0f056d1efc8` | 1,438,424 | `core/array.omg:27`, the semicolon after a bodyless requirement ending in a projected field |
| Epsilon source closure `74cdcef99c11` | 1,439,755 | `core/assembly_model.omg:5`, the opaque instruction-event declaration |

At product revision `0b019b134e1`, the complete construction application
contained 257 source units. The 2,087,381-byte v1 request had SHA-256
`95344183531bc8d5dd131aa550f55ddd3e7e4006c3fe546d7905281f8a0d9c0e`.
The Epsilon constructor from `eab706ce666` returned Incomplete at byte
1,430,054, the `proposition` in `core/assembly_model.omg:4` declaring
`port_written`. The run took 361 CPU seconds on Linux. The spec designates
these instruction effects as compiler-known core declarations. Authored
packages cannot introduce them. [Mathematical bindings](../../../wiki/spec/proofs/mathematical_bindings.md#scope)

After the parser retained all three signatures as instruction effects, the same
257-unit request reached byte 1,448,629 in `core/blake3/blake3.omg:153`.
The parser stopped at the comma in `clear_loop(block, 0u64)` because it read
the parameter name `block` as a call acknowledgement. The run took 373 CPU
seconds and produced no tape. With the current call acknowledgements, the
same request reached byte 1,448,788, the opening parenthesis of
`Nat::IncreasingTo(64u64)` on BLAKE3 line 157. That run took 364 CPU
seconds and returned Incomplete. With ordered ranking-view arguments retained,
the complete BLAKE3 unit parsed. The same request returned Incomplete at
byte 1,461,299, on the generic conformance declaration in `core/c_layout.omg:10`,
after 412 CPU seconds. No Alpha tape was emitted. The bootstrap parser subsequently
consumed all 6,456 bytes of the production C layout file, including both the
generic conformance and its public inline member. Appending a malformed
declaration reported the syntax error in the appended source. The service
controls also rejected selecting an unapplied generic provider. Replaying the
same v1 frame stopped at byte 1,468,134 in `core/cauchy.omg:24`, where the
sampler calls the function stored in `input.at`.

A separate diagnostic followed the file imports from the same construction
entry. Its 22 source units produced a 324,332-byte request with SHA-256
`99039e53fce110db7a595b48993967d0f4247c919e691e57261b41f00542b5e9`.
The first refusal there was byte 241,151 in `system/console/console.omg:83`, where
`LinuxX86ConsoleIo` inherits the applied calling-policy trait.
Both runs produced zero tape bytes. The complete package remains the
input for the self-rebuild gate below.

The same bootstrap chain already builds the production kernel typechecker,
normalizer, substitution, term and universe-level modules together. Their
test entry exits 42 on the Linux seed and independent Alpha.
[Kernel replay](../../fixtures/bootstrap/compiler_cases/math_kernel/kernel-typing) · [Typechecker build](https://github.com/CathedralOS/Omega/pull/8298)

The seven-file [inductive checker replay](../../fixtures/bootstrap/compiler_cases/math_kernel/kernel-inductive) adds the production
inductive checker to those five modules. Its 471,222-byte construction request
produced 1,315,059 bytes of Alpha tape with SHA-256
`ea00736748a8091d65cb352fc34f62e78932dc024dc80f08cac6f63e54bbb93c`.
The entry checks a two-constructor Nat family and requires an empty inductive
block to fail. That tape exited 42 on both Linux and the independent Alpha
interpreter. The preceding constructor exhausted its allocation budget on the
identical request before producing a tape.

The eight-file [signature checker replay](../../fixtures/bootstrap/compiler_cases/math_kernel/kernel-signature) adds the production
signature module. It checks two declarations, verifies the second depends on both
assumptions, then checks the second declaration in isolation and requires the
unknown-declaration error. The 489,027-byte request (SHA-256
`d8ec0cdff39bf9cd0e1aaa75bc699246f7b87f2bccdef9aae934cb81dbf4c09f`) produced
1,359,187 tape bytes (SHA-256
`b76c203e8de452bd48fa9e043534c41a6e1e069650d720962859468e3fa49dcf`) in
844 CPU seconds. Linux and the independent Alpha interpreter both exited 42
with empty output.

The nine-file [quotient signature replay](../../fixtures/bootstrap/compiler_cases/math_kernel/kernel-quotient-signature) uses the
production quotient declarations and signature checker in the same program.
It checks all twenty declarations, verifies that transitivity has no assumptions,
checks the lift computation law's assumption mask, and rejects an ill-typed
extension. Its 557,748-byte request (SHA-256
`07c7de99e144ea9b541a7137ee4f7cb501998adf878d6141b7cfcf7fbf3e1146`)
produced a 1,638,004-byte Alpha tape (SHA-256
`f30b1198fdf6153097e4a2c871ddfc43091a2df8dabf92bc5a18976bf92a5dce`).
The Linux seed and independent Alpha interpreter both exited 42 with empty output.
Under the same standard Gamma allocation limit, the earlier constructor exited
252 before producing a tape.

### Complete math kernel

With the Epsilon constructor and production kernel from `eab706ce666`, each
input includes one ordinary Omega entry. The first two entries check both
acceptance and rejection. The last calls `math_kernel_test::run_all()`, which
covers thirteen groups including inductives, quotients, declaration checking
and proof verification. Every entry returns 42 only when its checks succeed.

| Case | Input bytes | Alpha tape bytes | Tape SHA-256 | Compiler CPU seconds |
| --- | ---: | ---: | --- | ---: |
| `kernel-certificate` | 637,972 | 1,685,133 | `95a57a848f5ce31010b769dc76791b55e0aaf73ec5ec63432953735bf2b67d6e` | 1,092 |
| `kernel-source-proof` | 637,653 | 1,685,488 | `bc2916e0458e5b3b306c87756900e1c10947b6b0e4b5f8275cbc42dcfba9c4f6` | 975 |
| `kernel-self-test` | 678,258 | 1,804,411 | `4ae74af77b8fab6718984a3252efb1c52cc074b01bba5a5430c78037a74137db` | 1,030 |

The Linux seed and independent Alpha interpreter each ran all three tapes to exit 42 with empty output.

The Linux constructor used the bounded live-pair Gamma backend. Its peak RSS
ranged from 1.12 to 1.28 GiB across the three builds. To replay one with that
constructor and run the emitted tape on the Alpha seed, use this command.

```sh
omega build --build-dir "$work/compiler-cases" tests/bootstrap/independent/cases/compiler_cases/cli/build.omg
"$work/compiler-cases/omega-program" \
  tests/fixtures/bootstrap/compiler_cases/math_kernel "$work/omega" "$work/kernel-self-test" \
  --case kernel-self-test
```

## Earlier application runs

On Linux x86-64 at `f1a146b07b5`, the seed-built Epsilon compiler produced
Alpha tapes that exited 42 and 43 for two small programs. A wrong return type
returned Invalid and an extra byte after a valid packet returned a framing error.

| Complete v1 input | Source units | First compiler result |
| --- | ---: | --- |
| Construction application | 256 | Incomplete at buffer byte 5,345, the opening brace of the statement arm in `alpha_compiler.omg:188` |
| Hosted compiler CLI | 325 | Invalid at buffer byte 20,121, the semicolon after nested match expressions in `cli.omg:491` |

Both runs produced a refusal coordinate and zero tape bytes.

## Earlier self-rebuild

The [archived self-rebuild procedure](https://github.com/CathedralOS/Omega/blob/6d865a5b499c24c066eb523bd908cedf7308b8f6/tests/bootstrap/independent/WHOLE_REQUEST.md#verify-the-omega-self-rebuild) describes the retired program and its generation checks. It used a private stdin protocol. Current acceptance requires [the actual hosted compiler](../../../bootstrap/omega/README.md).

## Parser storage for the 305-unit compiler

The complete compiler needs more rows than the public OCREQ V1 profile has
room for in several independent tables. On the 3,994,901-byte product at
`e8ef069cde7` (SHA-256 `4dd77c669bdd7efdc3834ffb37e2072e2ccae832c040f5bdd65c56b4dd570db5`),
the syntax of the compiler sources gives the following lower bounds for the
Epsilon parser's representation at `7baa8d6a64c`.

| Table | Minimum rows in the product | Available rows |
| --- | ---: | ---: |
| Roots | 5,612 | 4,096 |
| Explicit machine states | 5,807 | 4,096 |
| Path members | 17,145 | 16,384 |
| Machine parameters | 25,642 | 16,384 |
| Type nodes in parameter declarations alone | 44,059 | 16,384 |
| Statements | 17,479 | 16,384 |
| Expressions | 20,715 | 16,384 |

The [counter](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/independent/parser-capacity.rs)
reads the exact unit bytes from `product.bin` and uses the lexer and parser of
the archived V2 compiler, so it lives in the archive beside them. It counted 181
whole-unit syntax trees. For the other 124 units it retried fragments ending
at a top-level semicolon or closing brace. It omitted 568 refused fragments.
Each counted root is a top-level use, data or machine declaration. Each
counted state is a nested machine with a body. Path slots include ordinary
import components, one name per top-level machine, and simple path operands.
Each typed parameter needs a base type row. Reference, array, slice and
qualification wrappers in parameter types need further rows.

The statement count includes local declarations, assignments and transition
arms. The expression count includes binary, unary, index and cast nodes,
plus literal or path operands directly beneath binary, unary and index nodes.
Other forms can increase the storage needed. To reproduce the counts on a
checkout with the same product sources, run these commands from its root.

```sh
# In a worktree with construct/cli:
omega build --build-dir /tmp/construct tests/bootstrap/independent/construct/cli/build.omg
/tmp/construct/omega-program --input /tmp/omega-product.bin
# In a worktree at 86090d7aadaf:
cargo -Zscript _recycling/tests/bootstrap/independent/parser-capacity.rs /tmp/omega-product.bin
```

Doubling the type-node arena still leaves it short. The checker also stores
one checked parameter type per syntax parameter. It distinguishes locals
from parameters using the slot number 16,384, and data, references and arrays
using fixed numeric ranges. A construction profile with wider tables needs
disjoint identities and matching checked storage through emission. The public
entry must still report its specified limits and refusal coordinates.
[Parser and checker storage](../../../bootstrap/omega/compiler/scalar_compilation.epsilon) ·
[OCREQ provisions](../../../wiki/spec/build/compiler_request.md)

### Full construction and single-unit controls

With type domains stored directly in their syntax nodes at `7baa8d6a64c`,
the independent Epsilon source model processed the complete request above
and returned `000300000084130700`. Exit 3 identifies a resource refusal at
packed source byte 463,748. The parser requested path member 16,385 of
16,384 while reading `syntax` in the `ShiftRight` call in unit 17, line
1340, column 54. It had retained 14,667 expressions and 9,722 type nodes.
The run used 469.38 CPU seconds and 995,392 KiB peak RSS.
[Frozen source line](https://github.com/CathedralOS/Omega/blob/e8ef069cde7/source/subsystems/compiler/source_to_psi/pipeline/symbol_resolved_trees_to_typed_trees/expressions.omg#L1340)

The same parser also read two original units separately with empty tables.
Both reached `Complete`, including the rest of the 101,821-byte unit that
stopped the whole construction. These controls exercise syntax. Resolving
the imports and compiling the bodies require the larger program.

| Unit | Bytes | Roots | States | Path members | Params | Type nodes | Statements | Expressions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 17, `expressions.omg` | 101,821 | 104 | 246 | 3,847 | 936 | 2,053 | 722 | 3,055 |
| 19, `generics.omg` | 24,839 | 29 | 71 | 905 | 277 | 632 | 183 | 875 |

To replay the full result, pack the library at `7baa8d6a64c` as above and
append its construction entry. The resulting 897,403 bytes have SHA-256
`26a25402b0806db438d059f8736f219aca83c9ea54435fb9a9ed0c87b5dddd65`.
Pass these bytes and the product input to the source model's `observation`
function. The model used here has SHA-256
`758286e8bfea3395414a673a0ba5228c761e94f06e88df7e0f5a889fc4a538c9`.
For either single-unit replay, append the test console and parser control
to the same packed library, then pass the named unit bytes from the product
as stdin. After the five-byte successful exit header, read seven unsigned
little-endian words in table order.
[Model preparation](https://github.com/CathedralOS/Omega/blob/3cd9e720719/wiki/development/bootstrap/README.md#L398-L410) ·
[Test console](epsilon/console.epsilon) · [Single-unit parser control](epsilon/programs/omega_parse_unit.epsilon)

The compiler at `47b757867bb` indexes free scalar machines by file, resolves
all imports, then checks and emits one file at a time against stable labels.
The caller can release its syntax before processing a later dependency. A
three-file forward call produces the same 43-byte Alpha tape as the pooled
compiler and exits 42 on the seed. Removing the dependency edge, making the
callee private or borrowing another file's import yields the original exact
refusal. The actual wire codec and its caller use four scalar parameter homes
across files and produce the same 1,607-byte tape, also exiting 42.
[Directory controls](cases/directory_names/main.omg) · [Product wire control](product/product_wire/)

On the 3,994,887-byte construction packet
`a0e745fd4cc419d7bdee25e8590d3898ef3285549efab14b76c62c19c68f26f6`,
the per-unit parser passed the pooled unit-17 capacity limit and reached
`ValueBinding::Unresolved` in unit 31, at absolute byte 700523. The result-arm
change at `980fa9c6a6c` parses the complete original unit 31 and the
payload-bearing result in unit 37.

The source model replayed this same full packet with the typed literal change
at `9ab43b811962`. It stopped in unit 59, at byte 1,366,357, on the period in
`machine_item(...).source_span`. The nine-byte refusal was
`000200000055d91400`. The model used lazily initialized arrays, 1,580.94 CPU
seconds and 63,072 KiB of peak resident memory. Commit `20c71aef41c1` parses
that complete source file in isolation. The later isolated parser also reads
all 494 expressions of unit 66, which contains `$table = saved`. The whole
package still needs type checking and executable construction.

## Compare the complete Omega compiler across routes

The named `omega-constructor` case packs the complete Epsilon-written Omega
compiler with its construction entry. Its 111-byte input contains `main.omg`
in an `app` package. The source is `machine main() -> u8 { 42 }`. The route
requires the compiler to exit successfully, stamps the emitted tape on the
Alpha seed and executes it. A match requires exit 42 and empty stdout and
stderr. The row records the tape's size and SHA-256 in `result.json`.

```sh
omega build --build-dir build/route-cli tests/bootstrap/route/cli/build.omg
./build/route-cli/omega-program /tmp/whole-compiler \
  --gamma native --delta native --epsilon native --case omega-constructor
```

Select another host on any rung, or use `all` on an axis for a matrix. This
case selects the construction profile by default so the Delta source of the
compiled constructor fits. Pass `--profile conformance` to measure that
profile's byte limits.

To run the very same compiler and package on another checkout, supply the
saved Epsilon source and raw package. `--expect-omega-exit` requires the
constructor to return a tape, then runs it on the Alpha seed and checks its
host process status (0–255) and empty stdout and stderr. Adding the saved
observation also checks every emitted byte. The output directory records
both executions.

```sh
./build/route-cli/omega-program /tmp/frozen-compiler \
  --gamma native --delta native --epsilon interpret \
  --source /tmp/whole-compiler/subject.epsilon --stdin /tmp/whole-compiler/stdin.bin \
  --expect-observation /tmp/whole-compiler/guest.eeout --expect-omega-exit 42
```

The following selection uses a Linux Epsilon compiler
to produce the module and a direct Delta interpreter on Linux to run the
compiled constructor. [Route runner](../route/)

```sh
omega build --build-dir build/route-cli tests/bootstrap/route/cli/build.omg
./build/route-cli/omega-program /tmp/whole-compiler-direct-delta \
  --gamma native --delta native --epsilon interpret \
  --epsilon-interpreter delta --case omega-constructor
```

At `c6d64f0f3c4`, both named routes below built the complete 899,962-byte
Epsilon-written Omega compiler and ran it on the same 111-byte package.
Both produced the same 22-byte Alpha program, which exited 42 with empty
stdout and stderr. Only the host running the Epsilon-to-Delta compiler changed.

| Gamma / Delta / Epsilon | Epsilon-to-Delta compiler | CPU seconds for the 899,962-byte source | Peak KiB |
| --- | --- | ---: | ---: |
| native / native / native | 3,021,878-byte Linux executable | 85.23 | 3,690,508 |
| native / alpha / native | 2,782,676-byte Alpha tape | 624.53 | 3,690,044 |

The Linux-hosted Gamma compiler built its Alpha-targeting backend and used
it to emit the Epsilon compiler tape, SHA-256
`07da9f5c0049797971e256760b9251f9336f393ccd00940830106f9555041dab`.
Stamping that tape reproduced the exact Alpha executable that compiled the
whole source. Its 18,259,583-byte Delta response matched the Linux compiler’s
output byte for byte. Both rows reused the matching translation and final
56,583,468-byte Linux constructor by complete executable, input and output
digests. Each row ran that constructor and the program it emitted. This
comparison checks the Epsilon compiler across hosts. Both routes still
require the Linux backend to build the final constructor.

To repeat the hybrid route, run

```sh
./build/route-cli/omega-program /tmp/whole-compiler-alpha-host \
  --gamma native --delta alpha --epsilon native --case omega-constructor
```

The `native / native / interpret` row also passed at `c6d64f0f3c4`. The
Linux Epsilon evaluator read the exact same 899,962 bytes of constructor
source and the 111-byte package in a 900,125-byte EEREQ, SHA-256
`ca73c3ba79fe0a3bbaacb3492fb1dbdd5c26fa6493b102c97b255ddc1260fd7f`.
The route checked the producer, input and output digests before reusing the
1,959,969-byte evaluator. It then ran the evaluator on the full request.
In 216.92 elapsed seconds it returned the same 27 bytes as the compiled
constructors. The generated 22-byte tape ran on the seed and exited 42 with
empty stdout and stderr. To reproduce, run the first command in this section
with `--epsilon interpret`.

### The same Omega compiler and package entirely on Alpha

The `alpha / alpha / alpha` row compiled the same 899,962-byte Epsilon source
and ran the same 111-byte Omega package. Delta, Epsilon and Omega remained
at `c6d64f0f3c4`. The Gamma compiler at `770c184573c` can pack large tapes.
Its seed-built executable (`96698f7fd2c4bf85f5cd92e095776f7fc1cbdaf381b5fb6fbc7d4e9fa56926f1`)
reproduced the earlier 490,236-byte Delta compiler and 2,782,676-byte Epsilon
compiler tapes byte for byte. Their recorded Alpha executions produced the
same Delta module and 26,354,274-byte Gamma constructor as before.

The same Gamma compiler emitted a 12,074,120-byte Alpha constructor,
SHA-256 `c5d2041b9e8ecc5bb39fd008f5a13d1973c9dd46ae39c24370ec92229bd6d694`,
in 1,412.64 CPU seconds. The named row checked the executable, input and output
hashes for each shared stage, then ran that constructor and its output afresh
on the seed. The constructor returned exit 0 with the same 22-byte Alpha tape
as the other three configurations. The tape exited 42 with empty streams.

To reproduce the inputs from a repository with xtask built, unpack the
language sources and test runner into a fresh directory. The final archive
supplies the block-copy tape stamper used for this run.

```sh
export OMEGA_XTASK_BIN="$PWD/target/debug/xtask"
work=$(mktemp -d)
git archive c6d64f0f3c4 bootstrap tools/bootstrap source/application/construction TASKS_BOOTSTRAP.md | tar -x -C "$work"
git archive 770c184573c bootstrap/gamma/compiler | tar -x -C "$work"
git archive 0c7e82e0a5b tests/bootstrap | tar -x -C "$work"
git archive 9d5a5434c8a tools/bootstrap/alpha/seed_env.sh | tar -x -C "$work"
python3 "$work/tests/bootstrap/route.py" "$work/all-alpha" \
  --gamma alpha --delta alpha --epsilon alpha --case omega-constructor
```

## Running the compiled Omega constructor as Gamma on the seed

The Alpha VM built the complete Epsilon-written bootstrap compiler and ran
it on a 111-byte Omega package. It emitted a 22-byte tape that ran on the
same seed and exited 42. This package contains one Omega machine. Building
the 305-unit Omega-written compiler is a separate, open check on this route.

At `c6d64f0f3c4`, the Epsilon compiler running as Alpha tape compiled the
899,962-byte Epsilon-written Omega constructor. Its 18,259,583-byte output,
including the `compiled-storage` line, matched the Linux Epsilon compiler's
output byte for byte (SHA-256
`465430c3d84dea4b9373469e040e9a3bb43c88b46d0c0c36138563aa70a780f3`).
The Alpha run took 624.53 CPU seconds and peaked at 3,690,044 KiB. The
storage runtime and entry yielded 18,358,296 bytes of Delta. The
Alpha-hosted Delta compiler translated them in 1,213.36 CPU seconds and
peaked at 2,067,836 KiB. Its 26,354,274 bytes of Gamma matched the native
Delta compiler's output byte for byte, SHA-256
`215cd20cbc51fcdff281fb1075c474fc0afe3f4d1b89d141c18a974da6cd19cd`.

From the pinned Linux x86-64 checkout, start in a fresh directory with
`OMEGA_XTASK_BIN` pointing to a built `xtask`. The cold launcher runs the
Alpha seed, reconstructs Beta and Gamma, builds the Delta compiler on Alpha,
and uses it to construct the Epsilon compiler on Alpha.

```sh
set -e
work=$(mktemp -d)
omega build --build-dir "$work/whole-req" tests/bootstrap/independent/whole_request/cli/build.omg
"$work/whole-req/omega-program" "$work/inputs"
tests/bootstrap/linux_x86_64/bootstrap --alpha --delta . "$work/alpha" "$work/inputs/compiler.dcreq"
"$work/alpha/successor" < "$work/inputs/whole.epsilon" > "$work/module.out"
"$work/whole-req/omega-program" "$work/inputs" --frame-result "$work/module.out"
"$work/alpha/program" < "$work/inputs/omega.dcreq" > "$work/omega.gamma"
```

Give the generated Gamma to the original interpreter that the launcher built
from Beta. The ordinary encoding at this revision exceeds the seed’s tape
capacity. A later Gamma compiler running on Alpha packed these same
26,354,274 bytes of Gamma into a 12,074,120-byte constructor tape.
[Packed constructor and hashes](../../../wiki/development/bootstrap/compiled-alpha.md#building-the-packed-constructor-entirely-on-alpha)

For the interpreter replay below, the host's `xtask` packs the declared
source members. The shell and Omega bootstrap helpers frame inputs, check the results and
insert tapes into the seed. The seed runs every
language implementation. [Source audit and tape-size bound](../../../wiki/development/bootstrap/source-audit.md#why-the-full-constructor-changes-the-host-choice)

```sh
omega build --build-dir "$work/construct-cli" tests/bootstrap/independent/construct/cli/build.omg
mkdir -p "$work/small-pkg"
printf 'machine main() -> u8 { 42 }\n' > "$work/small-pkg/main.omg"
"$work/construct-cli/omega-program" --repo-root "$work/small-pkg" --entry-path main.omg --entry-symbol main --output "$work/small.product"
omega_len=$(wc -c < "$work/omega.gamma")
printf '\\%03o\\%03o\\%03o\\%03o' \
  $((omega_len & 255)) $(((omega_len >> 8) & 255)) $(((omega_len >> 16) & 255)) $(((omega_len >> 24) & 255)) |
  xargs printf > "$work/small.req"
cat "$work/omega.gamma" "$work/small.product" >> "$work/small.req"
"$work/alpha/gamma-evaluator" < "$work/small.req" > "$work/small.observation"
tail -c +6 "$work/small.observation" > "$work/small.tape"
. tools/bootstrap/alpha/seed_env.sh
stamp_seed "$work/small.tape" "bootstrap/alpha/seeds/$ALPHA_SEED" "$work/small.vm"
"$work/small.vm" < /dev/null
```

The original interpreter consumed the freshly emitted Gamma and the Omega
package together as a 26,354,389-byte request (SHA-256
`d41fb115e93b27e6eb9bc72ba577367bb3c4a381beeffb73d0b8e4f955f4f044`).
It took 413.87 CPU seconds, returned host status zero and wrote five zero
bytes followed by the tape. That tape had SHA-256
`25c789ed6ce473847a1dc82854aad7b59d3ff336d4ed73a64a56c540b5d78384`.
The full 27-byte response also matched the Linux constructor's response.
Neither the interpreter nor the final seed execution wrote to stderr.

## Whole compiler result

These measurements use the Omega source and construction entry at `035eddf0c5a`.
The indexed Epsilon compiler compiled all 852,096 bytes of the bootstrap
compiler and its construction entry. With Delta's construction profile, the
Linux executable and the Alpha seed running the 4,324,897-byte compiler tape
each returned status 0, the `compiled-storage` marker and the same
18,269,324-byte Delta module. Adding the declared storage runtime and entry
gave Delta an 18,365,364-byte program. Delta checked that complete source and
published 26,398,215 bytes of Gamma with process status 0 and empty stderr.
The preceding Epsilon compiler, rebuilt with the same construction adapter,
also produced the identical 18,269,341-byte output. The conformance profile
reached its 4 MiB output guard with status 254 on the same whole source.
[Indexed lowering](../../../wiki/development/bootstrap/native.md)

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Epsilon source with construction entry | 852,096 | `01565beaf9f51478a156fa9b9ca997f5808b06ef39db66a41e4baf644ff59225` |
| Epsilon compiler Alpha tape | 4,324,897 | `7154f042d57d71bdc293bac57871d4c3bebbac7825abdea8d43e42d7a04aded1` |
| Epsilon compiler output, including marker | 18,269,341 | `60d0fce9fa52af3464e95c5d691882369e6d7417cb386258f41cde55b207a0f5` |
| Delta source with runtime and entry | 18,365,364 | `f662e1a8007b819bd02fc1571d6314e49c1fac9785247ed58e278a16ca46dcab` |
| Gamma emitted by Delta | 26,398,215 | `2c9641632eb613696428a96903e02d126a6d7fc5fdbd78c9f08f3d3469f29329` |
| Linux construction executable | 56,933,914 | `47c1b9cddde2190a5d2e600640d07c1a86597123077dc9a6a86abd7834b14c3b` |

The compact native Gamma compiler first reproduced a 226,610-byte executable.
After adding an exact-name index for calls, the Linux launcher regenerated
the 226,861-byte compiler byte for byte. It compiled the complete Gamma source
to a 56,933,914-byte Linux executable. The source-built program returned guest
exit 3 for an empty construction request and for an invalid package count.
[Native backend](../../../wiki/development/bootstrap/native.md)

Reconstructing Delta and the Epsilon compiler with the compact backend reproduced the two whole-program
outputs in the table. The Beta-built Gamma interpreter received the complete
Gamma source plus the valid 829-byte wire-package input. Its 480-second
wall limit expired with empty output.

The Linux executable compiled the portable Omega fixture into a 50-byte Alpha
tape and the two-package wire decoder into a 1,607-byte tape. Each matched the
Epsilon evaluator and exited 42 on the seed. On the full 3,955,617-byte
product, a 10 GiB resident-memory guard stopped the native executable after
194.5 seconds with empty output. This run produced neither a product tape nor
a compiler diagnostic. [Wire program and refusal controls](#product-wire-package-through-the-construction-entry)

Two truncated copies of the same product isolate input staging. Each keeps
the original header and all package and unit rows, so the constructor must
consume the declared byte buffer before it can start the Omega parser.
With the first 512 KiB of `product.bin`, the executable returned guest exit
3 at EOF and peaked at 10,400,176 KiB RSS. With the first 576 KiB, it reached
the same 10 GiB guard as the complete product with empty output. These runs
use the whole native executable identified above. To replay the shorter
input, pipe `head -c 524288 "$work/product.bin"` to `"$work/omega"`.
The 14,914-byte entry-only product separately reached its 5 GiB guard.

The construction-profile evaluator also accepted the 4,807,765-byte packet
with the package count changed to 65. The guest returned exit 3 for malformed
framing (`00 03 00 00 00`) with outer process status 0.

## Reading the source arena

After reading the package and unit rows, the [Epsilon constructor](../../../bootstrap/omega/construct_omega.epsilon)
borrows the unread console bytes. Comparing the view length with the declared
arena size detects both truncation and trailing input. Namespace checking and
compilation read directly from that immutable view. The seal on the original
input supplies the backing for its lifetime.

A compiled Linux framing control read a four-byte length, checked the unread
view length and reported the first, middle and last bytes. Using all 3,994,901
bytes of the `c6d64f0f3c4` product packet as its arena, it returned
`00 2a 00 00 00 00 20 67` with peak RSS of 29,408 KiB. Removing or appending
one byte gave `00 03 00 00 00` in both cases. With a 65,536-byte arena cut
seven bytes short, the former eight-byte copy loop used 732,544 KiB and the
view used 13,528 KiB. These controls measure framing through a seed-built
native program. The whole compiler also allocates while parsing and checking.
[Cursor and bounds controls](../conformance/README.md)

## Staging the 304-unit construction input

The earlier constructor copied eight bytes from the console in one machine
state. Its predecessor visited three states for every source byte.
The declared four-mebibyte array bounds every write. Console EOF is stable,
so a missing byte anywhere in a group makes its last read return `-1`.
The constructor discards that group and exits 3 with no payload. It checks
the remaining zero to seven bytes individually and still requires EOF
after the declared arena. [Epsilon Console](../../../bootstrap/epsilon/LANGUAGE.md)

For a matched comparison, freeze `product.bin` from `36cb9c98760` before
rebuilding the constructor. It contains 3,950,880 bytes for seven packages,
seven dependencies and 304 units. Its SHA-256 is
`c570004e5315aa9a838b9d3070fff5cd32ddd513391a3d7cf11481e6dcec1ec0`.
Taking its first 589,824 bytes keeps all 3,872 bytes of header and rows.
The next 585,952 bytes end inside the declared 3,947,008-byte arena, so
guest exit 3 on this input measures staging without invoking the Omega parser.

The grouped constructor finished staging the 576 KiB prefix inside the
10 GiB RSS guard. It returned `0003000000` and process status 0 at EOF.
The original constructor reached the guard on the same bytes with empty
stdout and stderr. The table uses CPU seconds and Linux peak resident
memory. Both executables use the same seed-built Linux Epsilon, Delta and
Gamma compilers. Only the construction entry source differs.

| Frozen input | Original | Eight-byte groups |
| --- | --- | --- |
| Header and rows only (3,872 bytes) | Exit 3, 72,976 KiB, 1.20 s | Exit 3, 72,988 KiB, 1.09 s |
| First 16,384 bytes | Exit 3, 320,912 KiB, 9.13 s | Exit 3, 231,324 KiB, 4.39 s |
| First 589,824 bytes | Guard, 10,485,904 KiB, 259.44 s | Exit 3, 7,487,004 KiB, 211.56 s |

After subtracting the header-only measurement, the grouped constructor
used 12.65 KiB of additional peak RSS per staged arena byte on both
completed prefixes. On the complete frozen 3,950,880-byte product, the
10 GiB guard stopped it after 369.47 CPU seconds with empty stdout and
stderr. The complete run produced no tape or compiler diagnostic.

Both constructors gave the same five-byte refusal on 16 truncations of
the 828-byte wire-package input. Source bytes `0x00`, `0x80` and `0xff`
each produced the same compiler refusal at byte 30. The grouped constructor compiled the complete
input to the existing 1,607-byte Alpha tape, which exited 42.
A source merge with the directory-aware constructor from `60ddbd9c9af`
also passed the directory-import and malformed-directory cases in the published
Epsilon evaluator. Alpha ran the 43-byte directory-import tape to exit 42,
and the malformed directory returned guest exit 1 at byte 37.

| Linux constructor | Bytes | SHA-256 |
| --- | ---: | --- |
| Original | 58,603,133 | `ccc6eb867203f3250e9025e8f616d07e8b2253582b34499201ffe9e4ce4cb21b` |
| Eight-byte groups | 58,746,073 | `13dcd00473a0e54aefdaeb0bce4c1fb40d97090cd3393e7c5ce3c7a1e51d45a1` |

## Named payload bindings

The source-built Linux Epsilon compiler compiled the updated Omega compiler
and construction entry. Delta checked the resulting program and emitted Gamma.
The 226,861-byte Gamma compiler from the seed build produced the executable below.

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Epsilon source with construction entry | 871,346 | `6ff7efc90597dc4bdda9eb9f7022f7927a4ddaa85ee3eb049eb278fa368fba88` |
| Epsilon compiler output, including marker | 18,787,693 | `a01cece0a189fbd0b5614db571935987ad0ce586d2b85a7361101f4344142e82` |
| Delta source with runtime and entry | 18,883,716 | `2f015c02827dd72ec1b5a701a512afc35620d3028e9a9b9d1403b03993dded33` |
| Gamma emitted by Delta | 27,145,761 | `6301a32ee1641d4167655f81f87ba825b4a80e3ddd3653270e98ffa2bf9204a6` |
| Linux construction executable | 58,490,251 | `bd83105fa731fbde75b3bd1e788ea3b25bdefd159d8eeed48f91dabf7f2d426b` |

The native constructor matched the source model byte for byte on 24 inputs.
Nine produced tapes that ran on Alpha. The other 15 returned the same refusal
coordinates. The renamed-binding, zero-omission and initializer-order fixtures
produced 1,205, 1,469 and 1,794 bytes respectively and each exited 42.
Each fixture is the only unit in package `app`, with entry `main`. The
published Epsilon interpreter, native constructor and source model also agreed
on the 1,271-byte tape for the nested record/case omission control (SHA-256
`294b4d9893a70a5f9f55fcebcc714cf07808b25a67e08b9e78ecefeaf8b8a0c3`).
The portable program and wire decoder reproduced their previous tapes.
[Fixtures](../conformance/omega) · [Wire decoder](#product-wire-package-through-the-construction-entry)

The same native executable ran on the complete product for 243.9 seconds
before the 10 GiB RSS guard stopped it. Its output was empty.

The independent Epsilon model ran the updated guest on the original
3,955,617-byte product. It passed the renamed binding at byte 87,497 and
returned `00020000000fc60100` at byte 116,239, on `in` in
`[u64 in Trapping; 131072]`. This is line 48 of `scalar.omg`.
[Source location and request identity](../../../bootstrap/omega/compiler/REFERENCE.md#renamed-payload-bindings-on-the-complete-compiler-product)

## Earlier conformance and private-adapter measurements

At `9d6b86e82d0` the packet contained 852,096 bytes of Epsilon source and
3,955,617 bytes of product input covering seven packages and 304 source units.
The 52-byte EEREQ header brought the total to 4,807,765 bytes, SHA-256
`dbcf638d9ec5e1b6a968129b031aead6aad3cfc9a08291cfb48aaa3c43d48b59`.

The published native evaluator exited 253 with empty stdout and stderr in
5.611 seconds. The Alpha-hosted evaluator returned the same status and empty
output in 10.27 seconds. The generated Gamma entry returns that status before invoking the Epsilon evaluator when
stdin exceeds 4,194,304 bytes. The private input check allows 8,388,608 bytes.
The 4 MiB output check and the enclosing Gamma runtime’s 131 MiB sealed-input
limit both retain their original values.
[Generated entry](../../../bootstrap/delta/compiler/support/adapter.gamma)
and [Gamma runtime](../../../bootstrap/gamma/compiler/compiler.gamma)

To reproduce the private adapter used for these measurements, add
`--receipt /path/to/profile-1/evaluator.gamma` when preparing a new directory.
The script verifies that receipt and writes `epsilon-8m.gamma`.

The measured private build also regenerated the receipt through Delta. It used
the widened adapter and replaced its rolling checksum in the Delta producer's
support-member table. The resulting receipt matched the script's
`epsilon-8m.gamma` byte for byte. The 25,223,480-byte native executable differs from the published evaluator at just offset 25,214,183
(zero-based), where the bound immediate changes from `40` to `80` in hex.
Each boundary test padded a zero-length guest and stdin with trailing bytes. Once the adapter admits
that input, the evaluator reports the trailing data in a 40-byte diagnostic.

| Input provision | Input at the limit | Input one byte above the limit |
| --- | --- | --- |
| Published 4 MiB | 40-byte diagnostic, process 0 | Process 253, empty stdout |
| Private 8 MiB | 40-byte diagnostic, process 0 | Process 253, empty stdout |

The private evaluator also returned the 40-byte diagnostic at 4 MiB + 1 byte.

On the exact full request the 8 MiB evaluator was still running after 480
seconds. The wall-clock watchdog terminated it at 480.739 seconds, with
2,656,232 KiB peak RSS and empty stdout and stderr. The 12 GiB resident
limit and 4 GiB cgroup reserve did not trigger. The run produced no compiler
outcome or Alpha tape.

The entry-unit control retained all seven packages and seven edges, with the
one unchanged 14,509-byte `source/application/construction/main.omg` unit.
The 867,062-byte EEREQ had SHA-256
`b75989e139d6a7cd6b4f43b30a9ef2f0b67c4622fc2a33cca8941ca48f0424e0`.
The same wall-clock watchdog stopped it at 480.299 seconds, with 3,141,308 KiB
peak RSS, empty stdout and empty stderr. A source coordinate remains unknown
for both the full request and this reduced control.

Changing only the package count from seven to 65 preserves the full input
length. The private evaluator ran that control in 59.278 seconds, returning
process status zero and `0003000000`. The guest constructor had read its
header and returned exit 3 for malformed framing.

| Artifact | SHA-256 |
| --- | --- |
| Canonical evaluator Gamma receipt | `1d3a700d970acda04ee4699c19bf03a3654eb481a46755399d0daf759fe030af` |
| Private evaluator Gamma receipt | `e3854c5f93a5368980f5cfdc86aa64516c5de12a7355247a0fa72acf11f0bcc7` |
| Native Gamma compiler | `32c681f83f4ceafb775de7ce5e24a4fa00df8417daaf0f50ca5905ae9f760394` |
| Published native Epsilon evaluator | `80226b25de03c6608638a1c6a35f4d0fcbc23a3dd1445aa474fb9a34194907f8` |
| Private native Epsilon evaluator | `36c91efef706b00107a5f2127d5c6a698ffd850f9826f0b0dd18e7d11e0ed7b8` |

## Product wire package through the construction entry

The ordinary constructor compiled the 323-byte product wire decoder as a separate
package. Its caller imports `wire::u32_from_le_bytes` and checks zero, mixed
bytes and all bits set. The two source units and the dependency edge go through
the same row encoder as the full compiler product.
[Wire decoder](../../../source/foundation/wire/codec.omg) and [caller checks](../conformance/omega/wire_word.omg)

```sh
omega build --build-dir /tmp/wire-cli tests/bootstrap/independent/product/product_wire/cli/build.omg
/tmp/wire-cli/omega-program /tmp/omega-product-wire --evaluator "$work/evaluator"
```

Pass the compiled construction executable to replay the same three raw packets.
Both routes save the framed results and the linked application's Alpha tape.

```sh
/tmp/wire-cli/omega-program /tmp/omega-native-wire --constructor "$work/omega"
cmp /tmp/omega-product-wire/wire.tape /tmp/omega-native-wire/wire.tape
```

Omitting both executable options writes `linked.stdin`, `missing-edge.stdin`
and `trailing-byte.stdin`.

The 56,933,914-byte native bootstrap compiler produced the same 1,607-byte
tape and both exact refusal records as the interpreted route. The linked
tape exited 42 on the audited Alpha seed. The native executable's SHA-256 is
`47c1b9cddde2190a5d2e600640d07c1a86597123077dc9a6a86abd7834b14c3b`.

At `e45acdff0a9` the stock Linux-native Epsilon evaluator produced 1,607 bytes
of Alpha tape. The Alpha seed ran it to exit 42 with empty output. The tape's
SHA-256 was `f5ac1bf6ddc9158a4164a644c9342f73cc6c6698c93773e32dfe035176e3a371`.
Removing the dependency from the same two source units returned Exit 1 and
coordinate 11, the start of the caller's import. An extra byte after the
linked input returned Exit 3 with empty guest output.

## Source staging for the entry-unit control

Delete the final byte of `entry-unit.eereq` and subtract one from the
four-byte little-endian stdin length at packet offset 16. This preserves
all seven packages, seven dependencies, the unit row and the declared
14,678-byte arena. The stock evaluator reached the missing byte after
staging 14,677 bytes and returned the constructor's framing failure
(`0003000000`) in 95.4 seconds, with 552,376 KiB peak RSS. The exact packet
SHA-256 was `581349db3ec656406f4e85fab26a2fc21e38091aa0a36c9df5ea33e6c7b70436`.

The independent Epsilon model from `8092cfd9c0a5` ran the complete, unchanged
entry-unit packet and returned `0001000000a9000000`. This is Exit 1 at packed
byte 169, the first `use` in the unit. Only the construction package supplies
a source unit in this control. The earlier 8 MiB evaluator run on that packet
stopped at its 480-second deadline.

Two further controls preserved every package, source range and packet length.
They changed a single byte of the entry source in guest stdin and ran the
stock Linux-native Epsilon evaluator with the same compiler and constructor.

| Entry-source change | Stock evaluator observation |
| --- | --- |
| First byte replaced with `0xff` | Exit 1 at packed byte 169 in 121.7 s wall, 63.9 s CPU, 565,244 KiB peak RSS. |
| Final newline replaced with NUL | Empty output after 257.3 s wall and 190.6 s CPU. The supervisor stopped the process at 2,081,020 KiB peak RSS to retain 2 GiB of shared memory headroom. |

The parser validates UTF-8 and tokenizes the entire unit before parsing its
first declaration. The last-byte NUL therefore measures work before syntax
parsing. Its complete runtime and refusal coordinate remain unmeasured.
[Parser entry](../../../bootstrap/omega/compiler/parser/parser.epsilon)

## First unsupported construct in the full product under the source model

The independent Epsilon model from `8092cfd9c0a5` ran the unchanged guest
and stdin extracted from `whole.eereq` (SHA-256 `dbcf638d9ec5e1b6a968129b031aead6aad3cfc9a08291cfb48aaa3c43d48b59`).
The model receives the guest and stdin separately. The original conformance
adapter limited its combined packet to 4 MiB. The 304-unit product returned `0002000000c9550100`, Exit 2 at packed
byte 87,497. This is byte 45,324 of unit 4, line 673 column 37 of
`expressions.omg`, at the `as` in `Selection::Machine { handle as callee }`.
Omega permits this spelling to rename a payload binding. The comparison took
164.7 seconds wall and 146.9 seconds CPU with 1,004,548 KiB peak RSS.
[Product expression](https://github.com/CathedralOS/Omega/blob/e4cee53018c/_recycling/source-alpha-prototype/subsystems/compiler/source_to_psi/pipeline/checked_trees_to_scalar_operations/expressions.omg)
and [payload bindings](../../../wiki/spec/language/patterns.md)
