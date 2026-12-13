# Learn Omega

The public, single-page introduction to Omega. The 12 chapters explain how
to read a machine, reason about its contracts and test its behavior.
The [language guide](../language_guide/language_guide.md) and
[specification](../spec/) are separate references.

## Build and verify

Run these commands in `wiki/learn` with Bun and a Rust-hosted Omega compiler.

```bash
bun run verify
bun build.ts
bun serve.ts
# http://localhost:3020
```

- `src/chapters.ts` contains the lessons, code and numbered notes. The
  greeting in Chapter I and the build in Chapter VII form one application.
  The digit counter in Chapter XII uses the same build with a different
  `main.omg`. It declares entry bindings for six hosted targets.
- `tools/verify.ts` checks each code figure with `omega --check` and validates
  note and highlight positions. Chapter V includes a deliberate rejection.
  Both unexpected success and the wrong diagnostic fail verification.
  Application fixtures use `build.omg` as their root. The verifier checks
  source and contracts only. Run the programs separately to test behavior.
- Set `OMEGA_EXE` to an absolute compiler path to override this checkout’s
  `target/debug/omega`. Set `OMEGA_LIBRARY_ROOT` for a different bundled
  library tree. Use `ONLY=ch-2 bun run verify` to check a single chapter.
  Fixture directories live under `scratch/verify/`. The verifier can accept
  pending package review rows for these generated fixtures.
- `build.ts` renders the introduction, chapters and glossary into the
  checked-in `index.html`. Commit that file alongside source changes.
  It also stages a standalone copy with the required assets in `dist/`.
- `assets/counter-lesson.js` supplies the interactive Counter in Chapter II
  at `#counter-demo`. Its embedded source is separate from the code figures.
- `book.js` aligns the numbered notes, connects them to their source lines
  and highlights the current chapter in the navigation. The numbers also
  work as references with JavaScript disabled.
- `styles.css` sets the layout, typography and colors.
- `assets/characters/om/` — canonical Om turnaround + cast lineup (Codex
  image_gen). `assets/plates/` — watercolor vignettes + paper ground.
  Provenance in `assets/plates/PROVENANCE.md`.
- `fonts/` — self-hosted Source Serif 4 + Hanken Grotesk woff2.

## Design lineage

Comp C ("annotated spread") from `work/omega-learn/` in cinematic-director —
dealt by `impeccable concept-seed`, approved by operator delegation, comp and
prompts recorded under `.impeccable/mocks/` + `.impeccable/build/`.
