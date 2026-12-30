// Renders the target-neutral `omega-symbols.tsv` sidecar mapping emitted
// symbol names (`omega_terminal_machine_<N>` and the entry symbol) back to
// Terminal machine IDs, `.text` offsets, byte counts, authored machine names
// from `TerminalMachineProvenance`, and interned declaration coordinates.
//
// Writing this map as a sidecar beside the published executable, shared
// library, or dynamic ELF keeps emitted object symbol tables and binary bytes
// unchanged across Mach-O, ELF, and PE/COFF. On Mach-O, the final linker
// prepends `_` to emitted symbol names (`_omega_terminal_machine_<N>`).
//
// Format:
//   omega-symbols-v1
//   symbol\tmachine_id\ttext_offset\tbyte_count\tlabel\tdeclaration

use std::fmt::Write;

const SYMBOL_MAP_HEADER: &str =
    "omega-symbols-v1\nsymbol\tmachine_id\ttext_offset\tbyte_count\tlabel\tdeclaration\n";

fn write_tsv_field(output: &mut String, raw_value: &str) {
    if raw_value.is_empty() {
        output.push('-');
        return;
    }
    if !raw_value
        .bytes()
        .any(|byte| matches!(byte, b'\t' | b'\r' | b'\n'))
    {
        output.push_str(raw_value);
        return;
    }
    for character in raw_value.chars() {
        match character {
            '\t' | '\r' | '\n' => output.push(' '),
            other => output.push(other),
        }
    }
}

#[cfg(test)]
fn render_rows<'row>(
    rows: impl IntoIterator<Item = (&'row str, u64, usize, usize, &'row str, &'row str)>,
) -> String {
    let mut output = String::from(SYMBOL_MAP_HEADER);
    for (symbol_name, machine_id, text_offset, byte_count, display_label, declaration_text) in rows
    {
        write_tsv_field(&mut output, symbol_name);
        let _ = write!(output, "\t{machine_id}\t{text_offset}\t{byte_count}\t");
        write_tsv_field(&mut output, display_label);
        output.push('\t');
        write_tsv_field(&mut output, declaration_text);
        output.push('\n');
    }
    output
}

pub(super) fn render_machine_symbol_map(
    psi_artifact: &terminal_codec::CanonicalTerminalArtifact,
    object_artifact: &image_emission::ObjectArtifact,
) -> String {
    let provenance = psi_artifact
        .publication_metadata()
        .map(|metadata| metadata.machine_provenance());
    let closed_module = psi_artifact.view().closed_module();
    let symbols = &object_artifact.object().layout.symbols;
    let functions = object_artifact.functions();
    let mut output =
        String::with_capacity(SYMBOL_MAP_HEADER.len() + functions.len().saturating_mul(96));
    output.push_str(SYMBOL_MAP_HEADER);

    let mut write_function_row = |function_index: usize| {
        let location = &functions[function_index].location;
        let symbol_name = if symbols.is_valid(location.symbol) {
            symbols.get(location.symbol).name.as_ref()
        } else {
            ""
        };
        let machine_id = location.machine.get();
        write_tsv_field(&mut output, symbol_name);
        let _ = write!(
            output,
            "\t{machine_id}\t{}\t{}\t",
            location.text_offset, location.byte_count
        );
        match provenance {
            Some(provenance) => {
                if let Some(exact) = provenance.exact_name(location.machine) {
                    write_tsv_field(&mut output, exact);
                } else {
                    let label = provenance.label(location.machine);
                    write_tsv_field(&mut output, &label);
                }
            }
            None => {
                let _ = write!(output, "Terminal machine {machine_id}");
            }
        }
        output.push('\t');
        let declaration_text = closed_module.machine_declaration_text(location.machine);
        write_tsv_field(&mut output, declaration_text);
        output.push('\n');
    };

    let already_ordered = functions.windows(2).all(|pair| {
        (pair[0].location.text_offset, pair[0].location.machine.get())
            <= (pair[1].location.text_offset, pair[1].location.machine.get())
    });
    if already_ordered {
        for function_index in 0..functions.len() {
            write_function_row(function_index);
        }
    } else {
        let mut ordered_indices: Vec<usize> = (0..functions.len()).collect();
        ordered_indices.sort_unstable_by_key(|&function_index| {
            let location = &functions[function_index].location;
            (location.text_offset, location.machine.get())
        });
        for function_index in ordered_indices {
            write_function_row(function_index);
        }
    }
    output
}

#[cfg(test)]
mod tests {
    use super::render_rows;

    #[test]
    fn symbol_map_renders_header_and_sanitizes_fields() {
        let rendered = render_rows([
            (
                "omega_terminal_machine_1",
                7,
                0,
                48,
                "decode\tframe\nfast",
                "codecs/video/h264/wide420.omg::decode_frame",
            ),
            ("omega_terminal_machine_2", 9, 48, 16, "", ""),
        ]);
        let lines: Vec<&str> = rendered.lines().collect();
        assert_eq!(lines[0], "omega-symbols-v1");
        assert_eq!(
            lines[1],
            "symbol\tmachine_id\ttext_offset\tbyte_count\tlabel\tdeclaration"
        );
        assert_eq!(
            lines[2],
            "omega_terminal_machine_1\t7\t0\t48\tdecode frame fast\tcodecs/video/h264/wide420.omg::decode_frame"
        );
        assert_eq!(lines[3], "omega_terminal_machine_2\t9\t48\t16\t-\t-");
        for row in &lines[2..] {
            assert_eq!(row.split('\t').count(), 6);
        }
    }
}
