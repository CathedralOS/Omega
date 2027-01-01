# Chi Wire Codec (`CHI\0` Version 1)

Optional deterministic binary wire format for exchanging public Chi modules
between independent producers, tools, and standalone reproducers.

- [`encoding.md`](encoding.md): exact byte-level schema and tag tables
- [`limits.omg`](limits.omg): `ChiDecodeLimits` budgets and strict RFC 3629 UTF-8 validation
- [`encoder.omg`](encoder.omg): deterministic `encode_chi_module`
- [`decoder.omg`](decoder.omg): fail-closed budgeted `decode_chi_module` and `decode_and_admit_chi`
- [`wire.omg`](wire.omg): package entry facade

No process pointers, live compiler handles, admission seals, trusted witnesses,
or deployment grants cross the wire. Decoded modules always pass through
[`admission::admit_external_chi`](../admission/admission.omg).

[Chi](../README.md) · [Spec](../../../../../wiki/spec/chi/chi.md#storage-and-interchange)
