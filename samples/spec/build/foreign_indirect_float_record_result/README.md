# Indirect C floating record result

Parents: normalized ABI lowering (completed), Build-owned target selection, and
Build-owned native bindings in [TASKS.md](../../../../../TASKS.md).

A copyable indirect C affine record preserves all six floating fields and
independent earlier-call contents through transport and copying into the
consuming operation.

The macOS ARM64 provider is the actual CoreGraphics `CGAffineTransformMake`
export. Its C result contains six ordered `double` fields, 48 bytes with
8-byte alignment. This exceeds the homogeneous floating aggregate register
return limit and exercises the evaluated indirect-result calling plan.
`consume` makes a second call, then checks every field of the first result,
its copy, and the second result against their distinct constructor inputs.

Fresh baseline `c1fcc42fe4f1` executed the root natively with exit 0; Terminal
admission declined because no trusted adapter matched the exact foreign
binding. The copy-invalid root rejected for reuse after consumption. The new
adapter calls the real C export and publishes the complete typed fields through
the existing fresh-owned scalar-record result materializer. Its shared admission
retains ordered formals, exact field codecs, native geometry, and the complete
admitted calling application. Pending target layouts refuse rather than being
treated as default C storage.

The same consumer is reached through [a local](local/main.omg),
[a field](field/main.omg), [a parameter](parameter/main.omg),
[a call result](call_result/main.omg), [a match join](match_join/main.omg),
[constant names](const_name/main.omg), [a nested machine](other_state/main.omg),
[another machine](other_machine/main.omg), and
[another target body](target_body/main.omg). The constant names are the six
immutable constructor arguments; this does not claim compile-time foreign
execution or a constant C record. Each place has an `../../invalid_foreign_indirect_float_record_result/main.omg` twin
that removes only `[copy]` from the result type and must reject whole-value
reuse. The root has the same control.

The row establishes the following requirements on the measured Mac host:

- **Establishment:** the real C constructor supplies all six typed coefficients;
  the consumer checks all 18 first/copy/second fields.
- **Identity and lifetime:** a later call cannot overwrite the first result's
  owned storage, and an allowed copy preserves all six fields.
- **Composition:** all nine transports feed the same consumer and operation.
- **Soundness boundaries:** removing copy permission rejects; exact normalized
  library/symbol/target, signature, field storage and application admission
  govern the host adapter, without inventing grants or reference authority.
- **Psi 06–08:** checked multiplicity and calls lower to an unchanged typed
  Terminal artifact whose aggregate publication owns ordinary fresh storage.
- **Omega 00–02:** Build selects the actual CoreGraphics binding, exact f64
  layout and evaluated native indirect-return application.
- **Omega 03–06:** floating argument registers, caller result memory, copies,
  and live first-result homes survive the second call.
- **Omega 07–09 and emission:** the emitted Mach-O resolves the external C
  symbol and must agree with actual Terminal execution at exit 0.

Sample Builds bind only `macos_arm64::ProgramEntry`, the one target whose Build
supplies `AffineTransforms::make`. A Build row that binds an entry reaching a
boundary requirement with no provider is refused
([provider selection](../../../../../wiki/spec/build/provider_selection.md)), so
the Linux and Windows rows these Builds used to declare made every positive
fail to check. On other hosts the sample gate reports the positives as not
host-runnable; their copy-only twins still reject on every target. CoreGraphics availability and execution
on another host are not claimed. No substitute operation supplies portability.
The parent's Linux ARM64, other-host indirect result, borrowed-descriptor and
retained-backing requirements remain open.

The root and all nine places execute with native/Terminal agreement at exit 0
on macOS ARM64. Their ten copy-only controls reject after consumption. The
matching corpus pins enforce the same authored outcomes; other-host integer
record regressions exercise the shared admission without claiming CoreGraphics
execution there.

The migrated Build binds `AffineTransforms::make` directly to the exact
CoreGraphics locator, with inferred byte lengths. The selected-body place uses
the private `AffineObservation` requirement and ordinary `NativeAffineObservation`
implementation selected by an explicit `macos_arm64` row. The CoreGraphics
native supply is macOS ARM64 only; selection does not invent that library or
its behavioral admission on another host. Source contains no
target-prefixed body, native forwarding declaration or `via` clause.

The match join retains its original six coefficients and both constructor calls,
and now carries a separate branch marker into the consumer. Both inputs execute;
returning the opposite marker must trap even though the transform values match.
The copy-only twin still removes only `Transform`'s `[copy]` permission.

Migration observations use the retained optimized producer `fbf567b724db` with
its matching SDK, with consumer applicability reviewed against the authored
`0f75ac521524` base. Fresh native/Terminal agreement is macOS ARM64 only. The
remaining parent-task platform, Source migration and legacy deletion obligations
stay open; this row supplies no foreign execution on other hosts.
