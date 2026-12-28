# Native Gamma function map

A native Linux x86-64 bootstrap executable has no ELF symbol table. To look up an instruction address from a debugger or sampling profiler, pass the two artifacts from the same native route to `linux_symbols`.

```sh
omega build --build-dir /tmp/symbols tests/bootstrap/independent/native/linux_symbols/build.omg
/tmp/symbols/omega-program "$route/deployment.gamma" "$route/subject.elf" > "$route/functions.map"
```

Each line gives the function's start address, size in bytes and Gamma name in perf map format. Both numbers are hexadecimal. Look for the range containing the sampled address, excluding its upper bound. The shared runtime helpers before the first function have no corresponding source definition.

The tool reads the generated files offline. It pairs top-level definitions from the Delta compiler with frame entries from the [Linux backend](../../../../../bootstrap/gamma/compiler/linux_x86_64/native.gamma). It checks the image header, frame loads, calls to the frame helper and definition count before publishing any rows. A different build with the same number of definitions could still produce plausible names. Keep the two files together. This map is for diagnosis only and provides no evidence of artifact identity.

## Find a lifted Epsilon state

Pass the exact Epsilon input as the third file to replace lifted state symbols
with their original names and byte offsets.

```sh
/tmp/symbols/omega-program "$route/deployment.gamma" "$route/subject.elf" "$route/subject.epsilon" > "$route/states.map"
```

For example, `step@0x0000003e` identifies the state whose `machine` keyword
starts at byte 62. Count from zero in the complete input including any driver.
The [Epsilon compiler](../../../../../bootstrap/epsilon/compiler/README.md)
encodes that offset in base 62. The map keeps all other Gamma names and the
same address ranges. A missing file, empty file or lifted coordinate that
does not point to a named machine stops the tool before it prints any rows.
A matching name and offset alone cannot verify the source revision.

## Locate an compiler request source refusal

A deployed compiler can return code 25 without a public source location when
the failing declaration belongs to the private toolchain. Break at
`publish_source_outcome` in the [request driver](../../../conformance/omega/main_compiler_request.epsilon)
to see the input offset before the driver translates it. Earlier calls to
`record_incomplete` can be provisional. This breakpoint only covers outcomes
that reach source publication.

Find `publish_source_outcome@` in `states.map` and use the **first column**
as the function address. In GDB on Linux x86-64, disassemble the entry and
break immediately after the frame setup call. For example, an entry at
`0x0996b28f` with two five-byte loads and a five-byte call gives these
commands. Substitute the addresses from your image and use the original input
and a new output file for the replay.

```gdb
x/4i 0x0996b28f
break *0x0996b29e
run < stdin.bin > replay.out
set $box = *(unsigned long *)($r13 + 16 * 6)
p/d *(int *)($r15 + $box + 16)
continue
```

The printed value is a zero-based byte offset in the complete `stdin.bin`,
including any private suffix. In this lowering, frame slots 0 through 4
hold the receiver, frame and three captured arguments. Slots 5 and 6 hold
`tag` and `coord`. The [native backend](../../../../../bootstrap/gamma/compiler/linux_x86_64/native.gamma)
keeps the frame base in `r13` and the arena base in `r15`. Each slot occupies
16 bytes and the integer payload follows the box header. Check the argument
order in `subject.delta` and the frame layout if the compiler changes.
