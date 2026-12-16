# Psi to Alpha

The [hosted compiler](../../../application/README.md) selects this backend for
`--target alpha_bootstrap`. The input is a checked Psi artifact. Source parsing,
type checking, entry selection and publication happen upstream.

| Start here | Follow |
| --- | --- |
| [Application dispatch](../../../application/project_build/source_to_native/application_image.omg) | Bind the target, entry and program fingerprint. Saved Psi must pass manifest and entry verification first. |
| [Driver](driver.omg) | Read the [scalar graph](../psi/artifact/codec/inspection/scalar_inspection.omg), lay out blocks, then emit calls and branches. |
| [Register assignment](registers.omg) | Map Psi value IDs, preserve caller values and stage simultaneous argument transfers. |
| [Operations](operations.omg) | Lower constants, integer widening, wrapping arithmetic, Boolean operations and comparisons. |
| [Tape encoding](tape.omg) | Encode little-endian operands and absolute offsets for the [Alpha VM](../../../../bootstrap/alpha/SEMANTICS.md). |

## Try it

From the repository root, use the Rust host to build the Omega-written CLI.
Then ask that CLI to build a small program for Alpha.

```sh
omega build --build-dir /tmp/omega-host source/application/build.omg
cat > /tmp/example.omg <<'EOF'
machine below(value: i8, limit: i16) -> bool {
    value < limit
}

machine main() crashes? Trap {
    mutable value: i8 = 127i8;
    value = value +% 1i8;
    transition below(value, 0i16) {
        true -> {},
        false -> { crash Trap; }
    }
}
EOF
/tmp/omega-host/omega-program build --target alpha_bootstrap --build-dir /tmp/alpha-out /tmp/example.omg
python3 tests/bootstrap/interpreted/alpha/reference/alpha_ref.py /tmp/alpha-out/omega-program.tape
```

The addition wraps to `-128`, so the program exits with status 0. Swap the
two branch bodies, rebuild and run again to observe Trap (status 132).
A build that requests both `--target linux_x86_64` and `--target alpha_bootstrap`
writes the products into separate target directories.

The VM starts at byte zero. The tape calls the selected unit entry, halts with
status zero on return and traps on an explicit Trap exit. The output contains
only instruction bytes. The [seed tooling](../../../../tools/bootstrap/alpha/seed_env.sh)
adds the length when stamping a seed.

## Current limits

The hosted source path handles standalone files with a zero-argument unit
`main`. This backend accepts verified scalar blocks and direct calls. It
supports same-signedness comparisons and wrapping add, subtract and multiply
on standard integer widths up to 64 bits. Unsupported operations such as
saturating arithmetic, records, service calls and Abort exits fail emission.

The reader has space for 128 parameters, 512 operations and 1,024 argument
references across the program. Each machine has 112 value registers. A
sizing pass checks the program and output budget before writing any bytes.
The [bootstrap roadmap](../../../../TASKS_BOOTSTRAP.md) tracks the wider
package and runtime support needed to build the compiler itself.
