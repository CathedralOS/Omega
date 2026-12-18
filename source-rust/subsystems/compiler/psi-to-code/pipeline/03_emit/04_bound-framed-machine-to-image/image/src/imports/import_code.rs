//! Join an image's exact import rows to the bodies already carried by encoding.

use crate::{FinalImage, FinalImageImportPlan, FinalImageSymbolHandle};
use diagnostics::Diagnostic;
use machine_code::import_code::EncodedImportBody;
use target::NormalizedImportLocator;

impl FinalImage {
    pub fn import_locator(
        &self,
        symbol: FinalImageSymbolHandle,
    ) -> Result<&NormalizedImportLocator, Diagnostic> {
        if !self.symbol_table.symbols.is_valid(symbol) {
            return Err(
                Diagnostic::error("encoded import references an invalid image symbol")
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ),
            );
        }
        let mut rows = self
            .symbol_table
            .imports
            .iter()
            .filter(|(_, row)| row.symbol_handle == symbol);
        let (_, row) = rows.next().ok_or_else(|| {
            Diagnostic::error("encoded import has no exact image import row")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
        if rows.next().is_some() {
            return Err(
                Diagnostic::error("encoded import has duplicate image import rows")
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ),
            );
        }
        match &row.import {
            FinalImageImportPlan::None => Err(Diagnostic::error(
                "image import has no retained physical import plan",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)),
            FinalImageImportPlan::Normalized(locator) => Ok(locator),
        }
    }

    pub fn encoded_import_body(
        &self,
        symbol: FinalImageSymbolHandle,
    ) -> Result<&EncodedImportBody, Diagnostic> {
        if self.import_program.target != self.target {
            return Err(Diagnostic::error(
                "encoded import program belongs to another image target",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
        self.import_program
            .body(self.import_locator(symbol)?)
            .ok_or_else(|| {
                Diagnostic::error("image import lacks one exact previously encoded body")
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
            })
    }

    pub fn validate_import_program(&self) -> Result<(), Diagnostic> {
        if self.import_program.target != self.target
            || self.import_program.imports.len() != self.symbol_table.imports.len()
        {
            return Err(Diagnostic::error(
                "image import rows differ from the closed encoded program",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
        if !self.symbol_table.imports.is_empty() {
            let symbols = &self.symbol_table.symbols;
            // Track seen symbol slots and matched import bodies in a 256-bit
            // inline bitset (spilling to heap only above 256 entries) so we can
            // enforce a strict 1:1 bijection without hashing or allocating in
            // the common case.
            let mut seen_inline = [0u64; 4];
            let mut seen_overflow: Vec<u64> = Vec::new();
            let mut matched_body_inline = [0u64; 4];
            let mut matched_body_overflow: Vec<u64> = Vec::new();
            for (_, row) in self.symbol_table.imports.iter() {
                if !symbols.is_valid(row.symbol_handle) {
                    return Err(Diagnostic::error(
                        "encoded import references an invalid image symbol",
                    )
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ));
                }
                let slot = row.symbol_handle.arena_index() as usize;
                let word_index = slot >> 6;
                let bit = 1u64 << (slot & 63);
                let word = if word_index < seen_inline.len() {
                    &mut seen_inline[word_index]
                } else {
                    let overflow_index = word_index - seen_inline.len();
                    if overflow_index >= seen_overflow.len() {
                        seen_overflow.resize(overflow_index + 1, 0);
                    }
                    &mut seen_overflow[overflow_index]
                };
                if *word & bit != 0 {
                    return Err(Diagnostic::error(
                        "encoded import has duplicate image import rows",
                    )
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ));
                }
                *word |= bit;
                let locator = match &row.import {
                    FinalImageImportPlan::None => {
                        return Err(Diagnostic::error(
                            "image import has no retained physical import plan",
                        )
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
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
                    return Err(Diagnostic::error(
                        "image import lacks one exact previously encoded body",
                    )
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ));
                };
                if matches.next().is_some() {
                    return Err(Diagnostic::error(
                        "image import lacks one exact previously encoded body",
                    )
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ));
                }
                let body_word_index = body_index >> 6;
                let body_bit = 1u64 << (body_index & 63);
                let body_word = if body_word_index < matched_body_inline.len() {
                    &mut matched_body_inline[body_word_index]
                } else {
                    let overflow_index = body_word_index - matched_body_inline.len();
                    if overflow_index >= matched_body_overflow.len() {
                        matched_body_overflow.resize(overflow_index + 1, 0);
                    }
                    &mut matched_body_overflow[overflow_index]
                };
                if *body_word & body_bit != 0 {
                    return Err(Diagnostic::error(
                        "encoded import has duplicate image import rows",
                    )
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ));
                }
                *body_word |= body_bit;
            }
        }
        // Only ELF uses a shared lazy-binding resolver stub; PE and Mach-O
        // jump directly through per-import loader-filled pointer slots.
        let resolver_required = self.target.object_format == target::ObjectFormat::Elf
            && !self.import_program.imports.is_empty();
        if self.import_program.resolver.is_some() != resolver_required {
            return Err(Diagnostic::error(
                "encoded import resolver does not match the image import roster",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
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
