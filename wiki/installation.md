# Install and upgrade Omega

Omega is under active `0.x` development. **`main` is the daily development
branch** — use the **`release`** branch (for source builds) or a tagged bundle
from the [GitHub releases page](https://github.com/CathedralOS/Omega/releases)
for a verified build. Prebuilt archives are unsigned.

## Build the latest release from source (recommended)

Requires Git and Rust (`rustup` selects the pinned toolchain in
`rust-toolchain.toml` automatically).

```sh
git clone --branch release --depth 1 https://github.com/CathedralOS/Omega.git
cd Omega
cargo build --release -p omega
./target/release/omega --version
```

To pin a specific release instead of tracking the latest `release` branch, pass
its tag (for example `--branch v0.1.0`). When running `target/release/omega`
from outside the repository root, export `OMEGA_LIBRARY_ROOT="$PWD/source/library"`
pointing at the matching checkout's `source/library` directory so the compiler
finds the bundled standard library.

To upgrade a source checkout to the next release:

```sh
git fetch origin release --depth 1
git checkout --detach FETCH_HEAD
cargo build --release -p omega
```

## Homebrew

With Homebrew installed, on Apple Silicon macOS 14+ or Linux:

```sh
brew install cathedralos/omega/omega
omega --version
```

This installs the complete prebuilt compiler/library bundle and Git. It does not
build Rust. The [Cathedral-owned tap](https://github.com/CathedralOS/homebrew-omega)
is the experimental release channel. Public installation and native compilation
are tested on macOS ARM64 and Linux x64; Linux ARM64 has bundle-level validation.

Upgrade or uninstall through Homebrew:

```sh
brew update
brew upgrade cathedralos/omega/omega
# To remove it:
brew uninstall cathedralos/omega/omega
```

## WinGet (Windows x64)

On Windows x64 with WinGet installed:

```powershell
winget install CathedralOS.Omega
omega --version
```

This installs the portable Windows x64 archive (keeping `bin/omega.exe` and `lib/omega/library` together), adds `omega` to PATH, and ensures Git is available for projects that use Git dependencies.

Upgrade or uninstall through WinGet:

```powershell
winget upgrade CathedralOS.Omega
# To remove it:
winget uninstall CathedralOS.Omega
```

WinGet catalog updates follow each GitHub Release once its `microsoft/winget-pkgs` submission merges. If you want a new release immediately before WinGet indexes it, build from the `release` branch or download the `.zip` archive directly from the [GitHub releases page](https://github.com/CathedralOS/Omega/releases) using the steps below. Do not mix WinGet and manually extracted copies on PATH. Prebuilt Windows archives are unsigned and may produce Windows publisher warnings.

## Install an archive

Download the archive and its matching `.sha256` file from the same release.
Choose your host, not the target you eventually want to compile for:

| Host | Archive suffix | Native build target |
| --- | --- | --- |
| Windows x64 | `x86_64-pc-windows-msvc.zip` | `windows_x86_64` |
| Windows ARM64 | `aarch64-pc-windows-msvc.zip` | `windows_arm64` |
| Apple Silicon macOS | `aarch64-apple-darwin.tar.gz` | `macos_arm64` |
| Intel macOS | `x86_64-apple-darwin.tar.gz` | `macos_x86_64` |
| Linux x64 | `x86_64-unknown-linux-gnu.tar.gz` | `linux_x86_64` |
| Linux ARM64 | `aarch64-unknown-linux-gnu.tar.gz` | `linux_arm64` |

The release notes name the tested operating systems. Do not assume an unlisted
older OS or architecture is supported. Initial bundles are unsigned: checksums
detect changed bytes, but are not an independent publisher signature. Obtain both
files from the official release, not an unrelated mirror.

On macOS, replace `VERSION` with the downloaded version:

```sh
shasum -a 256 -c omega-VERSION-aarch64-apple-darwin.tar.gz.sha256
tar -xzf omega-VERSION-aarch64-apple-darwin.tar.gz
export PATH="$PWD/omega-VERSION-aarch64-apple-darwin/bin:$PATH"
omega --version
```

On Linux, use `sha256sum -c` and the Linux archive name; extraction and PATH
setup are otherwise the same. Stop if checksum verification fails.

In Windows PowerShell, replace `x86_64` with `aarch64` in both paths for an ARM64
bundle. Check that the release includes the ARM64 archive before downloading.

```powershell
$archive = 'omega-VERSION-x86_64-pc-windows-msvc.zip'
$expected = ((Get-Content "$archive.sha256").Trim() -split '\s+')[0]
if ((Get-FileHash $archive -Algorithm SHA256).Hash -ne $expected) {
    throw 'Omega archive checksum mismatch'
}
Expand-Archive -LiteralPath $archive -DestinationPath .
$env:PATH = "$PWD\omega-VERSION-x86_64-pc-windows-msvc\bin;$env:PATH"
omega --version
```

Keep the **whole extracted directory**. The executable locates its matching
library relative to `bin`; copying just `omega` or `omega.exe` is not an
installation. The commands above change PATH for that shell only. Place the
directory somewhere permanent and add its `bin` to your usual PATH configuration
if you want it available in new shells. Rust and a native linker are not required
to use the bundle. Install Git if your projects acquire Git dependencies.

## Check source

Save this as `main.omg` in an empty directory:

```omega
public machine identity(value: u32) -> u32 { value }
```

```sh
omega --check main.omg
```

Success means source checking completed; it does not create an executable.

## Build and run your first native program

Create a new directory with two files, `build.omg` and `main.omg`. This program uses the bundled `system` library shipped inside your Omega installation — no network access, Rust toolchain, or external C linker required.

`build.omg`

```omega
use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "hello" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|process_authority|::StandardOutput>(plan)
    ];
    _ = |dependency|::add(plan, system, @allowed[..]);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::start);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::start);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::start);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::start);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::start);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::start);
}
```

`main.omg`

```omega
use {omega}/language/core/authority/process_authority.omg;
use {system}/console/console.omg;

public machine start()
terminates?
reaches |process_authority|::StandardOutput
{
    |console|::Console::write_line("Hello, Omega!");
}
```

1. **Review and lock dependencies once.** Omega requires explicit capability approval before a project can use a package (here, granting `system` access to `StandardOutput`):

   ```sh
   omega packages update --offline
   ```

   This writes `build/package-manager/review-<your-target>.txt` and exits with status **3** (review pending). Open that file, change each `pending` decision line to `accept`, and resume:

   ```sh
   omega packages update --resume --offline
   ```

2. **Run with the Psi interpreter:**

   ```sh
   omega run build.omg
   ```

   Prints `Hello, Omega!`.

3. **Compile and run a standalone native executable:**

   ```sh
   omega build --offline build.omg
   ```

   Run `./build/omega-program` on macOS/Linux or `.\build\omega-program.exe` on Windows — it prints `Hello, Omega!`. Pass `--target <name>` (from the host table above) and `--build-dir <dir>` to override the default host target or output directory.

### Using a Git dependency

To pull a package from Git instead of `Source::Bundled`, replace the source in `build.omg` with `Source::Git`:

```omega
let system: DependencyDescription = |dependency|::from_source(Source::Git {
    repository: "https://github.com/CathedralOS/Omega.git",
    revision: "RELEASE_COMMIT",
    selection: PackageSelection::Named { package: "system" }
});
```

Replace `RELEASE_COMMIT` with the 40-character commit printed by `omega --version`, then run `omega packages update` (without `--offline`), approve the review file, run `omega packages update --resume --offline`, and build with `omega build --offline build.omg`.

## Upgrade the compiler, not the project's dependencies

For an archive installation, download and verify the new **whole bundle** into
a new directory. Point PATH at its `bin`, verify `omega --version`, and rebuild
your project. Keep the old directory until you have verified the new one; rolling
back is selecting the old installation again. Do not overwrite only the executable
or mix library sources from different compiler versions.

To update a source dependency, edit its revision in the consuming Build.
`omega packages help update` describes how to check the candidate and review
the edit. [Package guidance](language_guide/packages.md)

For problems, include `omega --version`, host OS/architecture, the exact command,
and its diagnostic. The [CLI reference](../source-rust/application/README.md#command-surface)
documents the implemented command surface; the [language guide](language_guide/language_guide.md)
describes the language, including features still ahead of the compiler.

## Cut a release and build archives (maintainers)

Releases use plain semantic versions (`0.1.0`, `0.1.1`, `0.2.0`, …) with
matching `vX.Y.Z` tags and a single moving **`release`** branch that always
points to the latest verified release.

1. Pick a verified green commit on `main` (passing `./target/release/xtask sample-gate --canary` and targeted host checks).
2. Advance the `release` branch and create the matching tag:

   ```sh
   git fetch origin main
   git push origin <commit-sha>:refs/heads/release
   git tag -a v0.1.0 <commit-sha> -m "Omega v0.1.0"
   git push origin v0.1.0
   ```

   For a hotfix without pulling in newer `main` commits, cherry-pick onto
   `release`, verify, and tag the next patch version (`v0.1.1`).

3. Trigger the manual cross-platform [Release bundles](../.github/workflows/release.yml) workflow to build, verify, and upload archives for all six hosts:

   ```sh
   gh workflow run release.yml -f tag=v0.1.0
   ```

   Or build an archive locally on a clean checkout at that exact commit with Git, tar (Windows ships bsdtar with ZIP support), and the native Rust toolchain (`cargo`):

   ```sh
   omega build --build-dir target/release/omega-xtask-build tools/xtask/build.omg
   ./target/release/xtask release-bundle 0.1.0
   ```

Use `./target/release/xtask.exe` on Windows. The second command builds a
stripped release compiler with `cargo build --locked --release -p omega` and
embeds the version, commit, and bundled library identity. It replaces the
checkout's ordinary release binary. Use the extracted compiler for local checks,
since the release binary requires its matching library.

The command prints its working directory under `target/`. It checks the
extracted files against the manifest, checks the compiler identity and
package guidance, and runs bubble sort through Psi and as a native executable.
Both must print the expected transcript and exit with code 10. It also
checks all four registered slice-window tests for native/Psi agreement
and verifies that changing the installed package catalog causes refusal.

Collect only the archive and matching `.sha256` from each successful run.
A failed run leaves diagnostic logs and may leave an unverified archive.
Require one pair per host and confirm that all manifests name the same commit
and version before publishing. The command does not create a tag or upload
assets. GitHub admission does not run these native checks.
