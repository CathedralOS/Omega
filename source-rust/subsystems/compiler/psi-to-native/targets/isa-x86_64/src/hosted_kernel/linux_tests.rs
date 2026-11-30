use super::{encode_linux_read_byte_to_stack, encode_linux_write_line_literal};

#[test]
fn linux_write_literal_and_read_byte_keep_exact_bytes() {
    let (bytes, data) = encode_linux_write_line_literal(&[0, 0x80, 0xff]).unwrap();
    assert_eq!(&bytes[data.clone()], &[0, 0x80, 0xff, b'\n']);
    assert_eq!(&bytes[data.start - 2..data.start], &[0x0f, 0x0b]);
    let retry = bytes
        .windows(2)
        .position(|window| window == [0x0f, 0x85])
        .expect("retry branch");
    let displacement = i32::from_le_bytes(bytes[retry + 2..retry + 6].try_into().unwrap());
    let retry_target = i64::try_from(retry + 6).unwrap() + i64::from(displacement);
    let loop_start = bytes
        .windows(7)
        .position(|window| window == [0xb8, 1, 0, 0, 0, 0x0f, 0x05])
        .unwrap();
    assert_eq!(retry_target, i64::try_from(loop_start).unwrap());

    let byte_read = encode_linux_read_byte_to_stack(16, 20).unwrap();
    assert_eq!(&byte_read[..2], &[0x31, 0xc0]);
    assert_eq!(&byte_read[5..9], &16_u32.to_le_bytes());
    assert!(byte_read.windows(2).any(|window| window == [0x0f, 0x05]));
    assert_eq!(&byte_read[byte_read.len() - 2..], &[0x0f, 0x0b]);
}
