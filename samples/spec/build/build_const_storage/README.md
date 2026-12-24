# Constant storage in a Build

The Build evaluates `leaf()` to 4 and uses it to size an array. A second machine reads the array length and supplies the size of the product's storage. The Build binds the Linux entry only when that length is 4. The resulting program exits 0.

```sh
./target/release/xtask sample-gate --filter samples/cli/probes/build_const_storage
```
