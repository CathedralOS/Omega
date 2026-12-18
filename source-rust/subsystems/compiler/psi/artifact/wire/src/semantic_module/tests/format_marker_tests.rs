// Tests that predecessor vocabulary markers and retired `PSITERM\0` format markers are refused before payload decoding.

use super::*;

#[test]
fn predecessor_vocabularies_are_refused_before_payload_interpretation() {
    for vocabulary in [136u16, 137, 138, 139, 140, 141] {
        for payload in [&[][..], &[0xff, 0xff, 0xff][..]] {
            let mut bytes = MAGIC.to_vec();
            bytes.extend_from_slice(&FORMAT_MARKER.to_le_bytes());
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
fn legacy_semantic_markers_are_refused_before_payload_interpretation() {
    // The independent predecessors both used 284 for different grammars.
    // None may enter the combined grammar, regardless of payload.
    for legacy in [
        250u16, 251, 252, 256, 260, 261, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274,
        275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 323, 324,
    ] {
        for payload in [&[][..], &[0xff, 0xff, 0xff][..]] {
            let mut bytes = MAGIC.to_vec();
            bytes.extend_from_slice(&legacy.to_le_bytes());
            bytes.extend_from_slice(payload);
            assert!(matches!(
                decode_module(&bytes),
                Err(CodecError::UnsupportedFormatMarker(marker)) if marker == legacy
            ));
        }
    }
}
