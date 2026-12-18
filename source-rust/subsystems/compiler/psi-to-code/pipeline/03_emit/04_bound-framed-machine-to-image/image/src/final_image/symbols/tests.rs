// Unit tests verifying that `final_image_symbol_digest` catches symbol mutations at unchanged handles.

use crate::final_image::{
    FinalImage, FinalImageMemory, FinalImageSymbol, final_image_symbol_digest,
};
use arena::Handle;
use native_object::SymbolKind;
use target::NativeTarget;

#[test]
fn strong_symbol_digest_rejects_same_handle_entry_and_data_substitution() {
    let mut image = FinalImage::with_capacity(
        NativeTarget::linux_x64(),
        FinalImageMemory::default(),
        Handle::invalid(),
        2,
        0,
        0,
    );
    let entry = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "main".into(),
        section: super::FinalImageSection::Text,
        offset: 0,
        size: 8,
        kind: SymbolKind::Function,
    });
    let data = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "state".into(),
        section: super::FinalImageSection::Data,
        offset: 0,
        size: 8,
        kind: SymbolKind::Object,
    });
    image.symbol_table.entry_symbol = entry;
    let expected = final_image_symbol_digest(&image);

    let mut entry_substitution = image.clone();
    entry_substitution.symbol_table.symbols.get_mut(entry).name = "other_entry".into();
    assert_eq!(entry_substitution.symbol_table.entry_symbol, entry);
    assert_ne!(final_image_symbol_digest(&entry_substitution), expected);

    let mut data_substitution = image;
    data_substitution.symbol_table.symbols.get_mut(data).offset = 8;
    assert_eq!(
        data_substitution.symbol_table.symbols.get(data).kind,
        SymbolKind::Object
    );
    assert_ne!(final_image_symbol_digest(&data_substitution), expected);
}
