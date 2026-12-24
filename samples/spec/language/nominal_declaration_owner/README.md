# Exact nominal declaration owner

A library Token retains its declaring owner when it reaches library::read.

Owning requirement: generics, default builds and anonymous
owners under [build declarations](../../../../wiki/spec/build/declarations.md#default-builds-and-anonymous-owner-identity)
and [module selection](../../../../wiki/spec/language/modules.md).

The operation consumes `library::Token` through `library::read`, which forwards
it through generic `identity<Token>` before reading its byte. The authored oracle
is native exit 0 and normal return in Psi after observing byte 7.
Each reject twin changes only the Token import to the equal-shaped declaration
in `copied`; `read` stays selected from `library`.

The local pair is maintained here. The other eight rows link to archived sources.
For a replay with current language syntax, change `let mutable shared_dependency:`
to `mutable shared_dependency:` in the archived project's `build.omg`. All nine
pairs use the old declaration on line 6. Their `main.omg` files exercise the
nominal type check.

| Place | Positive | Reject twin |
| --- | --- | --- |
| local | [local/main.omg](local/main.omg) | [invalid](invalid_local/main.omg) |
| field | [field/main.omg](https://github.com/CathedralOS/Omega/blob/172886096d0380a68dd1d7d5d1419194c326a559/samples/cli/facts/extended/nominal_declaration_owner/field/main.omg) | [invalid](https://github.com/CathedralOS/Omega/blob/172886096d0380a68dd1d7d5d1419194c326a559/samples/cli/facts/extended/nominal_declaration_owner/invalid_field/main.omg) |
| parameter | [parameter/main.omg](https://github.com/CathedralOS/Omega/blob/172886096d0380a68dd1d7d5d1419194c326a559/samples/cli/facts/extended/nominal_declaration_owner/parameter/main.omg) | [invalid](https://github.com/CathedralOS/Omega/blob/172886096d0380a68dd1d7d5d1419194c326a559/samples/cli/facts/extended/nominal_declaration_owner/invalid_parameter/main.omg) |
| call_result | [call_result/main.omg](https://github.com/CathedralOS/Omega/blob/172886096d0380a68dd1d7d5d1419194c326a559/samples/cli/facts/extended/nominal_declaration_owner/call_result/main.omg) | [invalid](https://github.com/CathedralOS/Omega/blob/172886096d0380a68dd1d7d5d1419194c326a559/samples/cli/facts/extended/nominal_declaration_owner/invalid_call_result/main.omg) |
| match_join | [match_join/main.omg](https://github.com/CathedralOS/Omega/blob/172886096d0380a68dd1d7d5d1419194c326a559/samples/cli/facts/extended/nominal_declaration_owner/match_join/main.omg) | [invalid](https://github.com/CathedralOS/Omega/blob/172886096d0380a68dd1d7d5d1419194c326a559/samples/cli/facts/extended/nominal_declaration_owner/invalid_match_join/main.omg) |
| const_name | [const_name/main.omg](https://github.com/CathedralOS/Omega/blob/172886096d0380a68dd1d7d5d1419194c326a559/samples/cli/facts/extended/nominal_declaration_owner/const_name/main.omg) | [invalid](https://github.com/CathedralOS/Omega/blob/172886096d0380a68dd1d7d5d1419194c326a559/samples/cli/facts/extended/nominal_declaration_owner/invalid_const_name/main.omg) |
| other_state | [other_state/main.omg](https://github.com/CathedralOS/Omega/blob/172886096d0380a68dd1d7d5d1419194c326a559/samples/cli/facts/extended/nominal_declaration_owner/other_state/main.omg) | [invalid](https://github.com/CathedralOS/Omega/blob/172886096d0380a68dd1d7d5d1419194c326a559/samples/cli/facts/extended/nominal_declaration_owner/invalid_other_state/main.omg) |
| other_machine | [other_machine/main.omg](https://github.com/CathedralOS/Omega/blob/172886096d0380a68dd1d7d5d1419194c326a559/samples/cli/facts/extended/nominal_declaration_owner/other_machine/main.omg) | [invalid](https://github.com/CathedralOS/Omega/blob/172886096d0380a68dd1d7d5d1419194c326a559/samples/cli/facts/extended/nominal_declaration_owner/invalid_other_machine/main.omg) |
| target_body | [target_body/main.omg](https://github.com/CathedralOS/Omega/blob/172886096d0380a68dd1d7d5d1419194c326a559/samples/cli/facts/extended/nominal_declaration_owner/target_body/main.omg) | [invalid](https://github.com/CathedralOS/Omega/blob/172886096d0380a68dd1d7d5d1419194c326a559/samples/cli/facts/extended/nominal_declaration_owner/invalid_target_body/main.omg) |

Both maintained Builds declare the same `../library` dependency under the alias
`shared`. The positive constructs the token declared by `library` and passes it
to `library::read`. The negative constructs the token declared by `copied` and
passes it to the same reader. Run both projects from the repository root.

```sh
./target/release/xtask sample-gate --exact --filter samples/spec/language/nominal_declaration_owner/local,samples/spec/language/nominal_declaration_owner/invalid_local
```

The historical [anonymous-owner integration test](https://github.com/CathedralOS/Omega/blob/5f88b0f9be36fd4c32fef6674269c613469b435e/source-rust/subsystems/compiler/tests/anonymous_module_owner.rs)
copied the library declarations into a root with no Build file and derived an
owner from the captured source. It supplied that owner to all nine consumers
through explicit graph edges, executed each consumer natively and from its
reloaded Psi artifact, and checked that relocation preserved identity. A changed
snapshot with equal-shaped declarations was refused at the consuming call.

The historical test covered the following stages.

* Establishment: the captured source and completed empty default-build dependency
  join establish the anonymous owner before Product resolution interns keys.
* Identity and lifetime: exact snapshot bytes and canonical relative paths commit
  the source; supplied owners and core custody remain separate. The source view
  stays immutable throughout loading. Relocation does not change the owner.
* Composition: exact nominal Token identity survives all nine transport places,
  generic specialization and supplied dependency edges. Namespace and distinct
  anonymous-owner substitutions reject at the consuming call.
* Soundness: neither source ownership nor artifact identity grants dependency,
  visibility, package acceptance or execution authority. The consumer supplies
  explicit edges and independently checked ProgramEntry acceptance.
* Psi 06–08: the standalone artifact and consumer artifacts retain owner-qualified
  declarations and carriers; canonical reload preserves their checked identities.
* Omega 00–02: the host consumer uses normal provider/entry settlement and layouts.
* Omega 03–06: ordinary aggregate value transport, calls and return slots carry
  the byte; no witness-specific lowering is introduced.
* Omega 07–09: the native consumer executes the emitted host image and agrees
  with the reloaded Psi artifact. The maintained Builds bind all six hosted targets.
  The historical execution evidence covers Linux x86-64.

Compiler-internal source binding, canonical record ordering, full-capture changes
and preservation of supplied/core owners have focused tests in
the [anonymous-owner unit tests](../../../../source-rust/subsystems/compiler/build/inputs/source/anonymous_owner.rs).

This row covers genuinely missing/default Builds, the only anonymous roots.
An authored `build.omg` must declare a package, application or workspace role
with its name, so its key is that name plus canonical source lineage, and two
named lineages stay distinct even with equal content
([declarations](../../../../wiki/spec/build/declarations.md#default-builds-and-anonymous-owner-identity)).
Additional constant forms and the other remaining generics
requirements are not closed by this row.

## Build-owned target-body migration

The archived `target_body` place and its twin carry no source target prefix.
Build-owned target selection replaces the prefixed family with ordinary named
implementations (`X86...` and `Arm...`) of a boundary-trait requirement, selected
by explicit target-keyed Build rows. The operation, inputs, contracts and exit
oracle are unchanged. The entry wrapper and each implementation check a tag
(17 for x86-64, 29 for AArch64), so a wrong Build row traps. Observed evidence is
Linux x86-64 native/Psi agreement for the positive and source
rejection for the twin; the other hosted targets keep their authored rows,
unexecuted here.
