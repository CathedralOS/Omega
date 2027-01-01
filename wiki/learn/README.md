# Learn Omega

The public, single-page introduction to Omega. The 21 chapters explain how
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
  greeting in Chapter I and the build in Chapter XVII form one application.
  The digit counter in Chapter XX uses the same build with a different
  `main.omg`. Chapter XXI pairs the line reader with its own build that
  also allows standard input. Both builds bind six hosted targets.
  The Save file links contain the same source as the named code figures.
- `tools/verify.ts` checks each code figure with `omega --check` and validates
  note and highlight positions. Chapters VII and VIII include deliberate
  rejections. Both unexpected success and the wrong diagnostic fail
  verification.
  Application fixtures use `build.omg` as their root. The verifier checks
  source and contracts only. Run the programs separately to test behavior.
- Set `OMEGA_EXE` to an absolute compiler path to override this checkout’s
  `target/debug/omega`. Set `OMEGA_LIBRARY_ROOT` for a different bundled
  library tree. Use `ONLY=ch-reader bun run verify` to check a single chapter.
  Fixture directories live under `scratch/verify/`. The verifier can accept
  pending package review rows for these generated fixtures.
- `build.ts` renders the introduction, chapters and glossary into the
  checked-in `index.html`. Commit that file alongside source changes.
  It also stages a standalone copy with the required assets in `dist/`.
- `assets/counter-lesson.js` supplies the interactive Counter in Chapter II
  at `#counter-demo`. Its embedded source is separate from the code figures.
- `src/walkthroughs.ts` defines worked examples for the other 20 chapters.
  Each step names a line in a code figure, a diagram node, the field values
  and a caption. Chapter XIX follows the embedded Counter, so keep its
  excerpt in sync with Chapter II. The build checks source line references
  and field counts. Review the illustrated values against the examples
  separately. The browser plays scripted steps and does not run Omega.
- `assets/walkthroughs.js` and `assets/walkthroughs.css` animate visible
  examples. Use the arrows to pause and step through both sides of a
  decision. Reduced motion starts paused. On narrow screens only the lines
  used in the steps appear in the animation. Full figures stay below.
- `book.js` aligns the numbered notes, connects them to their source lines
  and highlights the current chapter in the navigation. The numbers also
  work as references with JavaScript disabled. The withdrawal example
  keeps a worked example visible when its sliders are unavailable.
- `styles.css` sets the layout, typography and colors.
- `assets/characters/om/` — canonical Om turnaround + cast lineup (Codex
  image_gen). `assets/plates/` — watercolor vignettes + paper ground.
  Provenance in `assets/plates/PROVENANCE.md`.
- `fonts/` — self-hosted Source Serif 4 + Hanken Grotesk woff2.

## Checking the line reader

After `ONLY=ch-reader bun run verify`, run the first fixture with Omega.
On a Unix shell these inputs exercise a full buffer followed by a line feed
and an invalid second chunk.

```bash
cd scratch/verify/ch-reader-s1
printf '2026\n' | omega run build.omg
echo $?  # digits, status 0
printf '2026x\n' | omega run build.omg
echo $?  # invalid, status 2
```

See [bounded input](../spec/resources/bounded_input.md) for the exact
line-feed and end-of-input rules.

## Design lineage

Comp C ("annotated spread") from `work/omega-learn/` in cinematic-director —
dealt by `impeccable concept-seed`, approved by operator delegation, comp and
prompts recorded under `.impeccable/mocks/` + `.impeccable/build/`.
