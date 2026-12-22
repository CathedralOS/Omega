# Native Gamma function map

A native Linux x86-64 bootstrap executable has no ELF symbol table. To look up an instruction address from a debugger or sampling profiler, pass the two artifacts from the same native route to `linux_symbols`.

```sh
omega build --build-dir /tmp/symbols tests/bootstrap/independent/native/linux_symbols/build.omg
/tmp/symbols/omega-program "$route/deployment.gamma" "$route/subject.elf" > "$route/functions.map"
```

Each line gives the function's start address, size in bytes and Gamma name in perf map format. Both numbers are hexadecimal. Look for the range containing the sampled address, excluding its upper bound. The shared runtime helpers before the first function have no corresponding source definition.

The tool reads the generated files offline. It pairs top-level definitions from the Delta compiler with frame entries from the [Linux backend](../../../../../bootstrap/gamma/compiler/linux_x86_64/native.gamma). It checks the image header, frame loads, calls to the frame helper and definition count before publishing any rows. A different build with the same number of definitions could still produce plausible names. Keep the two files together. This map is for diagnosis only and provides no evidence of artifact identity.
