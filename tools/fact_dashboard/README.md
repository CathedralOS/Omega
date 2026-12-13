# Live Semantic Fact Transport Evidence Dashboard (`tools/fact_dashboard/`)

An Omega-written CLI tool that validates `# omega-fact-accounting/1` stage-boundary fact-accounting TSV records, enforces disposition conservation and strict evidence gates, and renders a deterministic Markdown dashboard (`<= 300` lines).

## Usage

Run via the Psi interpreter on `tools/fact_dashboard/build.omg` (recommended for quick checks) or build a native executable with `omega build tools/fact_dashboard/build.omg`.

```bash
# Render the reconciled origin/main baseline dashboard into wiki/drafts/measurements/
target/release/omega run \
  --run-directories-readonly tools/fact_dashboard::/in \
  --run-directories-readwrite wiki/drafts/measurements::/out \
  tools/fact_dashboard/build.omg -- \
  /in/baseline_origin_main.tsv --output /out/fact_transport_dashboard.md < /dev/null

# Run strict evidence gate check (exits 1 when any boundary has unexplained loss,
# invalidated-fact reuse, silent substitution, undetected mutation, or accounting error)
target/release/omega run \
  --run-directories-readonly tools/fact_dashboard::/in \
  tools/fact_dashboard/build.omg -- \
  /in/baseline_origin_main.tsv --strict --check-only < /dev/null

# Verify registered positive and negative TestGroup cases on both Psi and native
target/release/omega build --compare-tests tools/fact_dashboard/build.omg < /dev/null
```

### CLI Arguments & Exit Codes

```text
fact_dashboard <input.tsv> [--output <report.md>] [--strict] [--check-only]
fact_dashboard --help
```

- `0`: Valid input; report rendered (unless `--check-only`); strict gate clean (if `--strict`).
- `1`: Parse/schema error, disposition conservation imbalance, family/parity bound violation, overflow, or `--strict` gate violation.
- `2`: Invalid or missing CLI arguments.
- `3`: Filesystem I/O error (cannot open/read input, input exceeds buffer capacity, or cannot write `--output`).

## Canonical Input Schema (`# omega-fact-accounting/1`)

- Line 1 must be `# omega-fact-accounting/1`.
- Optional metadata comments: `# baseline_revision=<sha>`, `# generated_date=<YYYY-MM-DD>`, `# notes=<text>`.
- Required 28-column tab-separated header before the first data row:
  `compiler_impl`, `stage_boundary`, `machine_id`, `coverage_scope`, `inventoried_families_total`, `inventoried_families_accounted`, `facts_in`, `preserved`, `translated`, `legitimately_invalidated`, `discharged`, `retained_as_provenance`, `unexplained_loss`, `avoidable_rediscovery_count`, `invalidated_reused_count`, `silent_substitution_count`, `undetected_mutations_count`, `rust_omega_qualified_total`, `rust_omega_qualified_agreed`, `supported_cases`, `unsupported_cases`, `unresolved_cases`, `inapplicable_cases`, `wall_ms`, `peak_rss_kib`, `artifact_bytes`, `proof_searches`, `proof_verifications`.

### Enforced Invariants

1. **Disposition conservation (overflow-free sequential subtraction):** `facts_in == preserved + translated + legitimately_invalidated + discharged + retained_as_provenance + unexplained_loss`.
2. **Bound checks:** `inventoried_families_accounted <= inventoried_families_total` and `rust_omega_qualified_agreed <= rust_omega_qualified_total`.
3. **Rendered boundary gate badges:**
   - `FAIL`: `unexplained_loss > 0 || invalidated_reused_count > 0 || silent_substitution_count > 0 || undetected_mutations_count > 0`.
   - `OPEN`: not `FAIL`, and any of `unresolved_cases > 0`, `unsupported_cases > 0`, `avoidable_rediscovery_count > 0`, `inventoried_families_accounted < inventoried_families_total`, `rust_omega_qualified_agreed < rust_omega_qualified_total`, or `(facts_in == 0 && inapplicable_cases == 0)`.
   - `PASS`: only when all four strict counters are zero, all unresolved/unsupported/rediscovery counters are zero, family and parity coverage are 100%, and `(facts_in > 0 || inapplicable_cases > 0)`.
4. **Scope separation:** Every row declares `corpus` (demonstrated corpus coverage) or `architectural` (universal architectural guarantee), and rollups report both scopes separately.
