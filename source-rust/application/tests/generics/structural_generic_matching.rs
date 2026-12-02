//! Structural generic matching: domain-application data equations,
//! const-index inference from domain-qualified parameters, and operand-type
//! inference from generic call results, with positive/negative twins verified
//! in both Psi and native execution.

use super::program;

#[test]
fn domain_application_data_equation_recovers_capacity_and_rejects_unqualified() {
    let positive = r#"
domain<const Capacity: u64> u64::AtMost<Capacity> requires self <= Capacity;
data TinyBytes<Length, const Capacity: u64>
requires
    Length == u64 in u64::AtMost<Capacity>
{
    storage: [u8; Capacity];
    length: Length;
}
machine main() crashes? Trap {
    let len: u64 in u64::AtMost<4> = 3u64 as u64 +AtMost<4>;
    let buf: TinyBytes<u64 in u64::AtMost<4>> = TinyBytes {
        storage: [10u8, 20u8, 30u8, 0u8],
        length: len,
    };
    let n: u64 = buf.length as -AtMost<4>;
    transition n == 3u64 && buf.storage[2] == 30u8 {
        true -> ok(),
        false -> fail(),
    }
    machine ok() {}
    machine fail() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive);

    let negative = r#"
domain<const Capacity: u64> u64::AtMost<Capacity> requires self <= Capacity;
data TinyBytes<Length, const Capacity: u64>
requires
    Length == u64 in u64::AtMost<Capacity>
{
    storage: [u8; Capacity];
    length: Length;
}
machine main() {
    let buf: TinyBytes<u64> = TinyBytes {
        storage: [10u8, 20u8, 30u8, 0u8],
        length: 3u64,
    };
    _ = buf.length;
}
"#;
    let (output, report) = program::invoke(negative, &["--check"]);
    assert!(
        !output.status.success(),
        "TinyBytes<u64> without domain structure must reject:\n{report}"
    );
}

#[test]
fn domain_qualified_parameter_infers_const_index_and_rejects_plain_carrier() {
    let positive = r#"
domain<const Capacity: u64> u64::AtMost<Capacity> requires self <= Capacity;
machine upper_bound<const N: u64>(value: u64 in u64::AtMost<N>) -> u64 {
    N
}
machine main() crashes? Trap {
    let v: u64 in u64::AtMost<256> = 12u64 as u64 +AtMost<256>;
    let limit: u64 = upper_bound(v);
    transition limit == 256u64 {
        true -> ok(),
        false -> fail(),
    }
    machine ok() {}
    machine fail() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive);

    let negative = r#"
domain<const Capacity: u64> u64::AtMost<Capacity> requires self <= Capacity;
machine upper_bound<const N: u64>(value: u64 in u64::AtMost<N>) -> u64 {
    N
}
machine main() {
    let v: u64 = 12u64;
    _ = upper_bound(v);
}
"#;
    let (output, report) = program::invoke(negative, &["--check"]);
    assert!(
        !output.status.success(),
        "upper_bound(plain_u64) without AtMost<N> must reject:\n{report}"
    );
}

#[test]
fn generic_result_infers_operand_overload_and_leaves_open_binders_ambiguous() {
    let positive = r#"
domain u8::WireByte;
domain u8::OtherByte;
machine encode(value: u8) -> u8 in WireByte {
    value as u8 +WireByte
}
machine encode(value: u8) -> u8 in OtherByte {
    value as u8 +OtherByte
}
machine identity<T>(value: T) -> T {
    value
}
machine main() crashes? Trap {
    let x: u8 in WireByte = identity(encode(10u8));
    let raw: u8 = x as -WireByte;
    transition raw == 10u8 {
        true -> ok(),
        false -> fail(),
    }
    machine ok() {}
    machine fail() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive);

    let negative = r#"
domain u8::WireByte;
domain u8::OtherByte;
machine encode(value: u8) -> u8 in WireByte {
    value as u8 +WireByte
}
machine encode(value: u8) -> u8 in OtherByte {
    value as u8 +OtherByte
}
machine is_valid<T>(value: T) -> bool {
    true
}
machine main() {
    let ok: bool = is_valid(encode(10u8));
    _ = ok;
}
"#;
    let (output, report) = program::invoke(negative, &["--check"]);
    assert!(
        !output.status.success(),
        "is_valid(encode(10u8)) must reject because T is open:\n{report}"
    );
}
