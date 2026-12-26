// We verify that indexing and mutating an element-view subslice with a non-zero
// runtime start offset applies `start * element_stride` once in both Psi and
// native code.
use super::Program;

#[test]
fn non_zero_offset_element_view_subslice_reads_and_writes_agree_between_psi_and_native() {
    let program = Program::new(
        r#"
use {omega}/language/core/numeric/numeric_policy.omg;

machine read_direct(arr: @[u32], base: u64) -> u32 in |numeric_policy|::Wrapping
requires arr.length >= 4 && base <= arr.length - 4
{
    let s: @[u32] = @arr[base..(base + 4)];
    let a: u32 in |numeric_policy|::Wrapping = s[0] as + |numeric_policy|::Wrapping;
    let b: u32 in |numeric_policy|::Wrapping = s[1] as + |numeric_policy|::Wrapping;
    let c: u32 in |numeric_policy|::Wrapping = s[2] as + |numeric_policy|::Wrapping;
    let d: u32 in |numeric_policy|::Wrapping = s[3] as + |numeric_policy|::Wrapping;
    let inner: @[u32] = @s[1..3];
    let e: u32 in |numeric_policy|::Wrapping = inner[0] as + |numeric_policy|::Wrapping;
    let f: u32 in |numeric_policy|::Wrapping = inner[1] as + |numeric_policy|::Wrapping;
    a + b + c + d + e + f
}

machine read_loop(arr: @[u32], base: u64, n: u64) -> u32 in |numeric_policy|::Wrapping
requires n <= arr.length && base <= arr.length - n
terminates?
{
    let s: @[u32] = @arr[base..(base + n)];
    let acc: u32 in |numeric_policy|::Wrapping = 0u32 as + |numeric_policy|::Wrapping;
    let i: u64 = 0;
    transition {
        _ -> step(s, i, n, acc)
    }

    machine step(
        s: @[u32],
        i: u64,
        n: u64,
        acc: u32 in |numeric_policy|::Wrapping
    ) -> u32 in |numeric_policy|::Wrapping
    requires n == s.length && i <= n
    terminates?
    {
        transition i < n {
            true -> body(s, i, n, acc),
            _ -> done(acc)
        }
    }

    machine body(
        s: @[u32],
        i: u64,
        n: u64,
        acc: u32 in |numeric_policy|::Wrapping
    ) -> u32 in |numeric_policy|::Wrapping
    requires n == s.length && i < n
    terminates?
    {
        let v: u32 in |numeric_policy|::Wrapping = s[i] as + |numeric_policy|::Wrapping;
        transition {
            _ -> step(s, i + 1, n, acc + v)
        }
    }

    machine done(acc: u32 in |numeric_policy|::Wrapping) -> u32 in |numeric_policy|::Wrapping {
        acc
    }
}

machine write_subslice(arr: @mutable [u32], base: u64)
requires arr.length >= 4 && base <= arr.length - 4
{
    let s: @mutable [u32] = @mutable arr[base..(base + 4)];
    s[0] = 100u32;
    s[1] = 200u32;
    s[2] = 300u32;
    s[3] = 400u32;
}

data State {
    arr: [u32; 32];
}

machine main() terminates? crashes? Trap {
    mutable st: State = State {
        arr: [
            0, 0, 0, 0, 0, 0, 0, 0,
            10, 20, 30, 40, 50, 60, 70, 80,
            0, 0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0, 0, 0
        ]
    };

    let base: u64 = 8;
    // Direct + nested subslice: (10+20+30+40) + (20+30) = 150
    let r1: u32 = read_direct(@st.arr[..], base) as - |numeric_policy|::Wrapping;
    // Loop over subslice: 10+20+30+40+50+60+70+80 = 360
    let r2: u32 = read_loop(@st.arr[..], base, 8) as - |numeric_policy|::Wrapping;
    // Mutable subslice write at base=12 must touch [12..16], never [24..28].
    write_subslice(@mutable st.arr[..], 12);
    let r3: u32 = st.arr[12];
    let r4: u32 = st.arr[15];
    let r5: u32 = st.arr[24];

    transition r1 == 150u32 && r2 == 360u32 && r3 == 100u32 && r4 == 400u32 && r5 == 0u32 {
        true -> {},
        _ -> wrong()
    }

    machine wrong() crashes? Trap {
        crash Trap;
    }
}
"#,
        &[],
    );
    program.assert_psi_returns();
    program.assert_native_returns();
}

#[test]
fn owned_record_lends_indexed_elements_from_its_view_field() {
    // Keep bind out of line so pages arrives as an owned record parameter.
    let program = Program(super::project::stage(
        "element-view-field",
        &[
            (
                "build.omg",
                include_str!("../../fixtures/native_borrows/positive/element_view_field/build.omg"),
            ),
            (
                "main.omg",
                include_str!("../../fixtures/native_borrows/positive/element_view_field/main.omg"),
            ),
        ],
    ));
    program.assert_psi_returns();
    program.assert_native_returns();
}
