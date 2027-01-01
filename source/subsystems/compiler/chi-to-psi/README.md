# Chi to Psi (`compiler_chi_to_psi`)

Frontend-free lowering, proof checking, and canonical Psi publication pipeline
for Omega's self-hosted compiler. Consumes only `LoweredProgram` /
`ExtractedChiHandoff` and portable compiler foundation packages — zero syntax,
token, symbol-table, typed-tree, or prepared-source imports.

## Pipeline stages
- `pipeline/00_lower/00_chi-to-lowered-program/`: post-extraction service parent closure, service ceiling propagation, private progress settlement, and single-pass wave checking-table construction.
- `pipeline/01_check/01_lowered-program-to-checked-program/`: the compiler's only verdict (proof discharge, borrow/loan tracking, termination, and effect verification).
- `pipeline/02_publish/02_checked-program-to-psi/`: canonical `PSIART\0\0` publication and Mode A proof-ledger emission.

## Representations
- `representations/lowered-program/` (`lowered_program_names`)
- `representations/checked-program/` (`checked_program`)
- `representations/provider-choice-inputs/` (`provider_choice_inputs`)

## Driver
- `driver/extracted_handoff.omg`: frontend-free `ExtractedChiHandoff` and `load_wave_for_checking`
- `driver/wave_publication.omg`: wave checking and canonical Psi append
- `driver/program_waves.omg`: frontend-free wave publication loop
- `driver/handoff_publication.omg`: `publish_extracted_handoff` and Mode A proof-reuse publication
- `driver/complexity.omg`: symbolic complexity extraction over `LoweredProgram`
