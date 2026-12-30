// Tests that predecessor vocabulary markers and retired `PSITERM\0` format markers are refused before payload decoding.

use super::*;

#[test]
fn predecessor_vocabularies_are_refused_before_payload_interpretation() {
    for vocabulary in [136u16, 137, 138, 139, 140, 141] {
        for payload in [&[][..], &[0xff, 0xff, 0xff][..]] {
            let mut bytes = MAGIC.to_vec();
            bytes.extend_from_slice(&WIRE_FORMAT_MARKER.to_le_bytes());
            bytes.extend_from_slice(&vocabulary.to_le_bytes());
            bytes.extend_from_slice(payload);
            assert!(matches!(
                decode_module(&bytes),
                Err(CodecError::UnsupportedVocabularyMarker(marker)) if marker == vocabulary
            ));
        }
    }
}

#[test]
fn unsupported_semantic_markers_are_refused_before_payload_interpretation() {
    for unsupported in (0..WIRE_FORMAT_MARKER).chain([WIRE_FORMAT_MARKER + 1, u16::MAX]) {
        for payload in [&[][..], &[0xff, 0xff, 0xff][..]] {
            let mut bytes = MAGIC.to_vec();
            bytes.extend_from_slice(&unsupported.to_le_bytes());
            bytes.extend_from_slice(payload);
            assert!(matches!(
                decode_module(&bytes),
                Err(CodecError::UnsupportedFormatMarker(marker)) if marker == unsupported
            ));
        }
    }
}
