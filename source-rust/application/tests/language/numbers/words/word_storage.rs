//! Fixed-width integer storage uses the declared byte extent and aligned array stride.

#[test]
fn indexed_words_and_record_fields_preserve_adjacent_values() {
    super::program::assert_silent_return(include_str!(
        "../../../fixtures/numbers/run/word_storage/main.omg"
    ));
}
