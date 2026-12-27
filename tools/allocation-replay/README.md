# Check scalar allocation against captured minima

The Linux x86-64 executable reads one assignment per line. It starts from
the captured homes and calls the same placement pass as Stage 03. It never
receives the reference costs. This measures refinement of legal assignments.
The selected-instruction tests exercise placement from scratch.

Run from the repository root with Bash and an installed Omega compiler.

```bash
timeout 130 omega build --target linux_x86_64 tools/allocation-replay/build.omg </dev/null
gaps=source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/tests/fixtures/allocation_research/positive/structure/gaps.csv
tail -n +2 "$gaps" | cut -d, -f5-10 | timeout 45 tools/allocation-replay/build/allocation_replay > /tmp/placements.csv
diff -u <(tail -n +2 "$gaps" | cut -d, -f11,12) <(cut -d, -f1,2 /tmp/placements.csv)
```

For a Rust allocation-research capture, select attempt zero and compare
with the corresponding optimal rows in homes.csv in the same order.

```bash
awk -F, 'FNR>1 && $2==0 {print $3 "," $4 "," $5 "," $6 "," $7 "," $8}' problems.csv | timeout 45 tools/allocation-replay/build/allocation_replay > /tmp/placements.csv
diff -u <(awk -F, 'FNR>1 && $2==0 && $17=="optimal" {print $18 "," $19}' homes.csv) <(cut -d, -f1,2 /tmp/placements.csv)
```

Input is six unquoted fields per LF-terminated row in capture order
(views, candidate lists, interference, early clobbers, copies, homes).
Output is the saved-unit count, broken-copy count and dot-separated
physical view IDs. The placement workspace accommodates 1,024 domains,
4,096 combined conflicts, 1,024 copies, 64 views and 64 unit bits.
The reader has a 131,072-byte line buffer. A nonzero exit invalidates
the run. An optimal score on a corpus gives no guarantee on unseen inputs.
