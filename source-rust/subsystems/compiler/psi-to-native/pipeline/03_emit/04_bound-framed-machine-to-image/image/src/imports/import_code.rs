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
            let max_valid_slot = self
                .symbol_table
                .imports
                .iter()
                .filter(|&(_, row)| symbols.is_valid(row.symbol_handle))
                .map(|(_, row)| row.symbol_handle.arena_index() as usize)
                .max();
            let mut seen_inline = 0u64;
            let mut seen_words = match max_valid_slot {
                Some(max_slot) if max_slot >= u64::BITS as usize => {
                    vec![0u64; (max_slot >> 6) + 1]
                }
                _ => Vec::new(),
            };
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
                let duplicate = if seen_words.is_empty() {
                    let bit = 1u64 << slot;
                    let already = seen_inline & bit != 0;
                    seen_inline |= bit;
                    already
                } else {
                    let word = &mut seen_words[slot >> 6];
                    let bit = 1u64 << (slot & 63);
                    let already = *word & bit != 0;
                    *word |= bit;
                    already
                };
                if duplicate {
                    return Err(Diagnostic::error(
                        "encoded import has duplicate image import rows",
                    )
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ));
                }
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
                if self.import_program.body(locator).is_none() {
                    return Err(Diagnostic::error(
                        "image import lacks one exact previously encoded body",
                    )
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ));
                }
            }
        }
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
