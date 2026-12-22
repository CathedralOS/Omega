# Benchmarks

**Live dashboard:** <https://cathedralos.github.io/Omega/benchmarks/>

Per-host benchmark data lives in `wiki/benchmarks/data/` and is rendered by the
GitHub Pages dashboard above.

## Profiles

1. `Omega in Rust` — reference baseline (compiler build wall, compile pipeline phases, runtime payoff)
2. `Omega in [Omega in Rust]` — compile pipeline cost
3. `Omega in [Omega in Epsilon]` — compile pipeline cost
4. `Omega in [Omega in [Omega in Rust]]` — compile pipeline cost + runtime payoff (secondary)
5. `Omega in [Omega in [Omega in Epsilon]]` — compile pipeline cost + runtime payoff (target)

## Scorecards by host

| Host target | Hardware profile | Data | Markdown scorecard | Latest revision |
| --- | --- | --- | --- | --- |
| `macos_arm64` | Apple M4 Pro (14c · 48 GiB) | [data/macos_arm64--apple-m4-pro-14c-48g.json](data/macos_arm64--apple-m4-pro-14c-48g.json) | [macos_arm64.md](macos_arm64.md) | `8dd26bd49cb` |
| `linux_x86_64` | Intel Xeon @ 2.30GHz (2c · 8 GiB) | [data/linux_x86_64--intel-xeon-2c-8g.json](data/linux_x86_64--intel-xeon-2c-8g.json) | [linux_x86_64.md](linux_x86_64.md) | `04292d99ee9` |
| `linux_x86_64` | Intel Core i7-11800H (8c/16t · 32 GiB) | [data/linux_x86_64--intel-i7-11800h-8c-32g.json](data/linux_x86_64--intel-i7-11800h-8c-32g.json) | [linux_x86_64--intel-i7-11800h-8c-32g.md](linux_x86_64--intel-i7-11800h-8c-32g.md) | `eb46ad17eeb` |
| `linux_arm64` | — | pending | — | — |
| `macos_x86_64` | Intel Core i9-9880H (8c/16t · 16 GiB) | [data/macos_x86_64--intel-i9-9880h-8c-16g.json](data/macos_x86_64--intel-i9-9880h-8c-16g.json) | [macos_x86_64.md](macos_x86_64.md) | `df00142a253` |
| `macos_x86_64` | Intel Core i9-8950HK (6c/12t · 16 GiB) | [data/macos_x86_64--intel-i9-8950hk-6c-16g.json](data/macos_x86_64--intel-i9-8950hk-6c-16g.json) | [macos_x86_64--intel-i9-8950hk-6c-16g.md](macos_x86_64--intel-i9-8950hk-6c-16g.md) | `ec1079dae3b` |
| `windows_x86_64` | Intel Core i9-12900K (16c/24t · 128 GiB) | [data/windows_x86_64--intel-i9-12900k-16c-128g.json](data/windows_x86_64--intel-i9-12900k-16c-128g.json) | [windows_x86_64.md](windows_x86_64.md) | `09ef8f7d331` |
| `windows_arm64` | — | pending | — | — |

## Updating a hardware profile

Each hardware profile keeps its own JSON file and isolated `history[]` array (`wiki/benchmarks/data/<target>--<hardware-id>.json`) so runs from different machines never mix in one trendline.

1. Run `suite/v1` (`--mode build --runs 3`) and `runtime/v1` (`--runs 3`) via [tools/bench/README.md](../../tools/bench/README.md), or drive a dedicated LAN target VM end to end with `./target/release/xtask vm bench-refresh --host <host> --data-file wiki/benchmarks/data/<target>--<hardware-id>.json`.
2. Update `wiki/benchmarks/data/<target>--<hardware-id>.json` (appending a point to its `history`) and register new hardware profiles under that target in `wiki/benchmarks/data/index.json`. Pushing the updated JSON to `main` publishes automatically via `.github/workflows/pages.yml`.
