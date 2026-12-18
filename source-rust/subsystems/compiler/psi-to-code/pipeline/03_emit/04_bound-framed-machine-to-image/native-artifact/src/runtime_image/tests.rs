// Unit tests for `runtime_image`: verifies root namespace filtering, descriptor attribution matching, and bounds checks against `.text` and `.data`.

use super::*;

#[test]
fn another_in_range_descriptor_cannot_replace_the_selected_machine_or_namespace() {
    let data: Vec<_> = [0x104_u64, 0x218, 1, 0x100, 8, 0x10c, 0x240, 1, 0x108, 8]
        .into_iter()
        .flat_map(u64::to_le_bytes)
        .collect();
    let sections = RuntimeImageSections {
        text_address: 0x100,
        text: &[0; 16],
        data_address: 0x200,
        data: &data,
    };
    let root = terminal_psi::TerminalPsiIdentity {
        vocabulary_marker: terminal_psi::VocabularyMarker,
        program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([1; 32]),
    };
    let other = terminal_psi::TerminalPsiIdentity {
        program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([2; 32]),
        ..root
    };
    let machine = MachineId::new(1).unwrap();
    let mut row = image_emission::LinkedNativeCodeLayout {
        private_function: None,
        terminal_psi: root,
        machine,
        data_section_offset: 0,
        entry: 0x104,
        regions: vec![image_emission::LinkedNativeCodeRegion {
            base: 0x100,
            length: 8,
        }],
    };
    assert!(belongs_to_root(&row, root));
    assert!(!belongs_to_root(&row, other));
    assert!(sections.read_attributed_descriptor(&row).is_ok());
    row.data_section_offset = 40;
    assert!(
        sections
            .read_descriptor(machine, row.data_section_offset)
            .is_ok()
    );
    assert!(sections.read_attributed_descriptor(&row).is_err());
    row.data_section_offset = 0;
    row.regions[0].length -= 1;
    assert!(sections.read_attributed_descriptor(&row).is_err());
    row.private_function = function_identity::MachineFunctionIdentity::callback_thunk(root, 0);
    assert!(!belongs_to_root(&row, root));
}

#[test]
fn descriptor_must_resolve_inside_its_actual_text_and_initialized_data() {
    let text = [0; 16];
    let read = |words: &[u64]| {
        let data = words
            .iter()
            .flat_map(|word| word.to_le_bytes())
            .collect::<Vec<_>>();
        let sections = RuntimeImageSections {
            text_address: 0x100,
            text: &text,
            data_address: 0x200,
            data: &data,
        };
        sections.read_descriptor(MachineId::new(1).unwrap(), 0)
    };
    let layout = read(&[0x104, 0x218, 1, 0x100, 16]).unwrap();
    assert_eq!(
        (layout.entry, layout.regions.as_slice()),
        (0x104, [(0x100, 16)].as_slice())
    );
    assert!(read(&[0x104, 0x220, 1, 0x100, 16]).is_err());
    assert!(read(&[0x104, 0x218, 2, 0x100, 16]).is_err());
    assert!(read(&[0x104, 0x218, 1, 0x100, 17]).is_err());
    assert!(read(&[0x104, 0x218, 1, 0x100, 4]).is_err());
}
