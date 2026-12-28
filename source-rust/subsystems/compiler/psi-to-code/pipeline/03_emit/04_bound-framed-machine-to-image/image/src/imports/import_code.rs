//! Join an image's exact import rows to the bodies already carried by encoding.

use crate::{FinalImage, FinalImageImportPlan, FinalImageSymbolHandle};
use diagnostics::Diagnostic;
use machine_code::import_code::EncodedImportBody;
use target::NormalizedImportLocator;

fn mark_bitset_slot(
    inline_words: &mut [u64; 4],
    overflow_words: &mut Vec<u64>,
    slot: usize,
) -> bool {
    let word_index = slot >> 6;
    let bit_mask = 1u64 << (slot & 63);
    let word = if word_index < inline_words.len() {
        &mut inline_words[word_index]
    } else {
        let overflow_index = word_index - inline_words.len();
        if overflow_index >= overflow_words.len() {
            overflow_words.resize(overflow_index + 1, 0);
        }
        &mut overflow_words[overflow_index]
    };
    if *word & bit_mask != 0 {
        return false;
    }
    *word |= bit_mask;
    true
}

impl FinalImage {
    pub fn import_locator(
        &self,
        symbol: FinalImageSymbolHandle,
    ) -> Result<&NormalizedImportLocator, Diagnostic> {
        if !self.symbol_table.symbols.is_valid(symbol) {
            return Err(crate::layout_error(
                "encoded import references an invalid image symbol",
            ));
        }
        let mut rows = self
            .symbol_table
            .imports
            .iter()
            .filter(|(_, row)| row.symbol_handle == symbol);
        let (_, row) = rows
            .next()
            .ok_or_else(|| crate::layout_error("encoded import has no exact image import row"))?;
        if rows.next().is_some() {
            return Err(crate::layout_error(
                "encoded import has duplicate image import rows",
            ));
        }
        match &row.import {
            FinalImageImportPlan::None => Err(crate::layout_error(
                "image import has no retained physical import plan",
            )),
            FinalImageImportPlan::Normalized(locator) => Ok(locator),
        }
    }

    pub fn encoded_import_body(
        &self,
        symbol: FinalImageSymbolHandle,
    ) -> Result<&EncodedImportBody, Diagnostic> {
        if self.import_program.target != self.target {
            return Err(crate::layout_error(
                "encoded import program belongs to another image target",
            ));
        }
        self.import_program
            .body(self.import_locator(symbol)?)
            .ok_or_else(|| {
                crate::layout_error("image import lacks one exact previously encoded body")
            })
    }

    pub fn validate_import_program(&self) -> Result<(), Diagnostic> {
        if self.import_program.target != self.target
            || self.import_program.imports.len() != self.symbol_table.imports.len()
        {
            return Err(crate::layout_error(
                "image import rows differ from the closed encoded program",
            ));
        }
        if !self.symbol_table.imports.is_empty() {
            let symbols = &self.symbol_table.symbols;
            // Track seen symbol slots and matched import bodies in a 256-bit
            // inline bitset (spilling to heap only above 256 entries) so we can
            // enforce a strict 1:1 bijection without hashing or allocating in
            // the common case.
            let mut seen_inline = [0u64; 4];
            let mut seen_overflow = Vec::new();
            let mut matched_body_inline = [0u64; 4];
            let mut matched_body_overflow = Vec::new();
            for (_, row) in self.symbol_table.imports.iter() {
                if !symbols.is_valid(row.symbol_handle) {
                    return Err(crate::layout_error(
                        "encoded import references an invalid image symbol",
                    ));
                }
                if !mark_bitset_slot(
                    &mut seen_inline,
                    &mut seen_overflow,
                    row.symbol_handle.arena_index() as usize,
                ) {
                    return Err(crate::layout_error(
                        "encoded import has duplicate image import rows",
                    ));
                }
                let locator = match &row.import {
                    FinalImageImportPlan::None => {
                        return Err(crate::layout_error(
                            "image import has no retained physical import plan",
                        ));
                    }
                    FinalImageImportPlan::Normalized(locator) => locator,
                };
                let mut matches = self
                    .import_program
                    .imports
                    .iter()
                    .enumerate()
                    .filter(|(_, entry)| &entry.identity == locator);
                let Some((body_index, _)) = matches.next() else {
                    return Err(crate::layout_error(
                        "image import lacks one exact previously encoded body",
                    ));
                };
                if matches.next().is_some() {
                    return Err(crate::layout_error(
                        "image import lacks one exact previously encoded body",
                    ));
                }
                if !mark_bitset_slot(
                    &mut matched_body_inline,
                    &mut matched_body_overflow,
                    body_index,
                ) {
                    return Err(crate::layout_error(
                        "encoded import has duplicate image import rows",
                    ));
                }
            }
        }
        // Only ELF uses a shared lazy-binding resolver stub; PE and Mach-O
        // jump directly through per-import loader-filled pointer slots.
        let resolver_required = self.target.object_format == target::ObjectFormat::Elf
            && !self.import_program.imports.is_empty();
        if self.import_program.resolver.is_some() != resolver_required {
            return Err(crate::layout_error(
                "encoded import resolver does not match the image import roster",
            ));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use crate::{FinalImageInput, build_final_image};
    use native_object::{
        NormalizedImportPlan, ObjectPlan, RelocationPlan, SymbolKind, SymbolPlan, SymbolSection,
    };
    use target::{ForeignLocatorCandidate, NativeTarget, TargetProfile, normalize_foreign_locator};

    #[test]
    fn validate_import_program_rejects_duplicate_locators_across_distinct_symbols() {
        let target = NativeTarget::windows_x64();
        let loc_a = normalize_foreign_locator(
            ForeignLocatorCandidate::PeByOrdinal {
                library: b"a.dll".to_vec(),
                ordinal: 1,
            },
            TargetProfile::WindowsX64,
        )
        .expect("valid locator a");
        let loc_b = normalize_foreign_locator(
            ForeignLocatorCandidate::PeByOrdinal {
                library: b"a.dll".to_vec(),
                ordinal: 2,
            },
            TargetProfile::WindowsX64,
        )
        .expect("valid locator b");

        let mut object = ObjectPlan::with_capacity(target, 0, 2);
        let sym_a = object.layout.symbols.insert(SymbolPlan {
            name: "imp_a".into(),
            section: SymbolSection::None,
            offset: 0,
            size: 0,
            kind: SymbolKind::Import,
        });
        let sym_b = object.layout.symbols.insert(SymbolPlan {
            name: "imp_b".into(),
            section: SymbolSection::None,
            offset: 0,
            size: 0,
            kind: SymbolKind::Import,
        });
        object.layout.normalized_imports.push(NormalizedImportPlan {
            symbol: sym_a,
            locator: loc_a.clone().into(),
        });
        object.layout.normalized_imports.push(NormalizedImportPlan {
            symbol: sym_b,
            locator: loc_b.clone().into(),
        });
        let relocations = RelocationPlan::with_target(target);
        let program =
            crate::test_support::import_program(target, vec![loc_a.clone().into(), loc_b.into()]);

        let image = build_final_image(FinalImageInput {
            target,
            import_program: &program,
            object: &object,
            relocations: &relocations,
            text_bytes: &[],
            data_bytes: &[],
        });
        image
            .validate_import_program()
            .expect("distinct symbols with distinct locators form a valid 1:1 bijection");

        // Negative twin: reassign the second symbol to the first locator, leaving loc_b orphaned.
        object.layout.normalized_imports[1].locator = loc_a.into();
        let dup_image = build_final_image(FinalImageInput {
            target,
            import_program: &program,
            object: &object,
            relocations: &relocations,
            text_bytes: &[],
            data_bytes: &[],
        });
        assert!(
            dup_image.validate_import_program().is_err(),
            "duplicate locator across distinct symbols must fail closed"
        );
    }
}
