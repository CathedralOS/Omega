// Width-aware Omega source printer entry point and block dispatcher.

use super::rules::FormatRules;
use super::stream::{CodeToken, FormatterTokenStream};

mod declarations;
mod emit;
mod expressions;
mod scan;

use scan::{compute_matching_delimiter_indexes, compute_matching_generic_bracket_indexes};

pub(crate) fn print(formatter_tokens: &FormatterTokenStream<'_>, rules: &FormatRules) -> String {
    let (matching_delimiter_indexes, candidate_generic_less_indexes) =
        compute_matching_delimiter_indexes(&formatter_tokens.code_tokens);
    let matching_generic_bracket_indexes = compute_matching_generic_bracket_indexes(
        &formatter_tokens.code_tokens,
        &matching_delimiter_indexes,
        &candidate_generic_less_indexes,
    );
    let mut printer = Printer {
        formatter_tokens,
        tokens: &formatter_tokens.code_tokens,
        rules: *rules,
        output: String::with_capacity(
            formatter_tokens.source_byte_length + formatter_tokens.source_byte_length / 8,
        ),
        output_line_start_byte_offset: 0,
        matching_delimiter_indexes,
        matching_generic_bracket_indexes,
        scratch_item_token_ranges: Vec::with_capacity(64),
        scratch_clause_token_ranges: Vec::with_capacity(16),
    };
    printer.format_block_items(0, formatter_tokens.code_tokens.len(), 0, BlockKind::File);
    printer.emit_end_of_file_comments(formatter_tokens.end_of_file_leading_comments());
    printer.emit_end_of_file_comments(formatter_tokens.end_of_file_inline_comments());
    if !printer.output.is_empty() && !printer.output.ends_with('\n') {
        printer.output.push('\n');
    }
    printer.output
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BlockKind {
    File,
    MachineBody,
    DeclarationBody,
    AssemblyBody,
}

struct Printer<'a> {
    // Immutable inputs and formatting policy.
    formatter_tokens: &'a FormatterTokenStream<'a>,
    tokens: &'a [CodeToken<'a>],
    rules: FormatRules,

    // Output buffer state (width checks are byte-based from `output_line_start_byte_offset`).
    output: String,
    output_line_start_byte_offset: usize,

    // Precomputed O(1) partner tables (1-based indices; `0` = unmatched or not a delimiter).
    matching_delimiter_indexes: Vec<u32>, // `( )`, `[ ]`, `{ }` partners.
    matching_generic_bracket_indexes: Vec<u32>, // Generic `< >` partners; empty if no generic lists exist.

    // :ScratchStackRestore
    // Callers snapshot `len()` before pushing ranges into these shared stacks and `truncate`
    // back to that mark before returning, so nested recursive formatting reuses one backing
    // allocation without clobbering outer frames.
    scratch_item_token_ranges: Vec<(usize, usize, Option<usize>)>, // Comma lists and transition arms.
    scratch_clause_token_ranges: Vec<(usize, usize)>, // Machine and declaration header clauses.
}

impl<'a> Printer<'a> {
    // --- Block formatting ---------------------------------------------------

    fn format_block_items(
        &mut self,
        block_start_token_index: usize,
        block_token_limit_index: usize,
        indent: usize,
        block_kind: BlockKind,
    ) {
        let assembly_body = match block_kind {
            BlockKind::AssemblyBody => true,
            BlockKind::File | BlockKind::MachineBody | BlockKind::DeclarationBody => false,
        };
        let mut item_start_token_index = block_start_token_index;
        let mut is_first_item = true;
        let mut previous_item_was_machine_declaration = false;
        while item_start_token_index < block_token_limit_index {
            let machine_keyword_token_index = self
                .find_machine_declaration_keyword(item_start_token_index, block_token_limit_index);
            if !is_first_item
                && (previous_item_was_machine_declaration || machine_keyword_token_index.is_some())
            {
                self.ensure_blank_line();
            }
            self.emit_leading_comments_and_blank_lines(
                item_start_token_index,
                indent,
                !is_first_item,
            );
            is_first_item = false;

            previous_item_was_machine_declaration = machine_keyword_token_index.is_some();
            // Nested assembly continuations have ordinary machine headers. Only
            // non-declarations in an assembly body use instruction syntax.
            item_start_token_index = if let Some(keyword_index) = machine_keyword_token_index {
                self.format_machine_declaration(
                    item_start_token_index,
                    keyword_index,
                    block_token_limit_index,
                    indent,
                )
            } else if assembly_body {
                self.format_assembly_instruction(
                    item_start_token_index,
                    block_token_limit_index,
                    indent,
                )
            } else if self.is_use_item(item_start_token_index, block_token_limit_index) {
                self.format_use_item(item_start_token_index, block_token_limit_index, indent)
            } else if self
                .starts_transition_or_match(item_start_token_index, block_token_limit_index)
            {
                self.format_transition_statement(
                    item_start_token_index,
                    block_token_limit_index,
                    indent,
                )
            } else if self
                .is_declaration_with_block(item_start_token_index, block_token_limit_index)
            {
                self.format_declaration_block_item(
                    item_start_token_index,
                    block_token_limit_index,
                    indent,
                )
            } else {
                self.format_statement(item_start_token_index, block_token_limit_index, indent)
            };
        }
    }
}
