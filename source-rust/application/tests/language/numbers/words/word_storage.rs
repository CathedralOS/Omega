// Tests that partial fixed-width integer array elements and record fields use their
// declared byte extent and aligned stride without clobbering adjacent values.

#[test]
fn indexed_words_and_record_fields_preserve_adjacent_values() {
    super::program::assert_silent_return(include_str!(
        "../../../fixtures/numbers/run/word_storage/main.omg"
    ));
}
