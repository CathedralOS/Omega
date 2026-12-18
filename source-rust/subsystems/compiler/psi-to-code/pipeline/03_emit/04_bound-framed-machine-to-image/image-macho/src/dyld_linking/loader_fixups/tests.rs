// Unit tests for canonical ULEB128 decoding in the Mach-O loader-fixup verifier.

use super::Stream;

#[test]
fn fixup_offsets_are_bounded_and_canonical() {
    for (encoded, expected) in [(&[0][..], 0), (&[0x7f][..], 127), (&[0x80, 1][..], 128)] {
        let mut stream = Stream { remaining: encoded };
        assert_eq!(stream.unsigned().unwrap(), expected);
        assert!(stream.remaining.is_empty());
    }
    for encoded in [
        &[0x80][..],
        &[0x80, 0][..],
        &[0xff, 0][..],
        &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 2][..],
        &[0x80; 11][..],
    ] {
        assert!(Stream { remaining: encoded }.unsigned().is_err());
    }
}
