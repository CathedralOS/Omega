# Building Omega

The Epsilon bootstrap compiler emits Alpha tape for a checked Omega subset. Its construction entry receives frozen source bytes, Build entries and requester-local package edges. [Compiler](compiler/README.md) · [Subset](SUBSET.md) · [Construction application](../../source/application/construction/README.md)

On macOS ARM64 the compiled Epsilon bootstrap compiler built the 368-unit Omega construction application from its frozen sources and three authored Build files. The first Omega generation rebuilt the application on Alpha. The next generation reproduced the 319,074-byte tape byte for byte. Both generations passed the authored Build and provider tests. [Run and hashes](../../wiki/development/bootstrap/macos-arm64.md#368-unit-construction-fixed-point)

The Alpha- and Linux-hosted Epsilon evaluators compiled the production wire decoder and `Request.clear` into identical runnable tapes. On Linux, a Rust-built construction compiler started three reproducible 373,975-byte generations from a 357-unit deployment. The seed-origin Linux constructor reached source checking on that same deployment. [Shared product checks](../../wiki/development/bootstrap/gamma-hosts.md) · [Inputs, hashes and cold runs](../../tests/bootstrap/independent/WHOLE_REQUEST.md)

The ordinary hosted CLI starts at `source/application/build.omg`, which selects `product.omg`. At revision `094f0e9697e7`, the Rust compiler built the Linux CLI and all 259 registered tests passed. The resulting CLI reached a core-relative termination measure while indexing its own source. [Ordinary CLI self-build](../../tests/bootstrap/independent/WHOLE_REQUEST.md#rebuild-the-ordinary-cli-with-its-published-linux-executable)

The compiled Epsilon route also replayed the full hosted CLI Build graph on macOS ARM64. It resolved the entry and preserved the root optimization profile across 35 packages. [This run](../../wiki/development/bootstrap/macos-arm64.md#hosted-cli-build-planning) stops before Product compilation.

The final optimized rebuild requires the seed-origin CLI to execute with its platform providers, rebuild the same Product using a pinned optimization profile, and reproduce its output and behavior. [Hosted Build replay](../../tests/bootstrap/independent/WHOLE_REQUEST.md#replay-the-selected-hosted-build)
