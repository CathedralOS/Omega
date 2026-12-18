// Unit tests verifying `validate_data_relocation_roster` rejects extra,
// missing, and symbol-substituted data-section relocations.

use super::*;
use native_object::{RelocationKind, SymbolKind, SymbolPlan, SymbolSection};

#[test]
fn data_relocation_roster_rejects_extra_missing_and_substituted_entries() {
    let mut object = ObjectPlan::with_capacity(target::NativeTarget::macos_arm64(), 2, 2);
    let table = object.layout.symbols.insert(SymbolPlan {
        name: "table".into(),
        section: SymbolSection::Section(SectionKind::Data),
        offset: 0,
        size: 32,
        kind: SymbolKind::Object,
    });
    let function = object.layout.symbols.insert(SymbolPlan {
        name: "function".into(),
        section: SymbolSection::Section(SectionKind::Text),
        offset: 0,
        size: 4,
        kind: SymbolKind::Function,
    });
    let relocations = vec![
        RelocationRecord {
            origin: RelocationOrigin::Materialization {
                object_symbol_handle: table,
            },
            section: SectionKind::Data,
            offset: 8,
            byte_width: 8,
            symbol_handle: function,
            addend: 0,
            kind: RelocationKind::Absolute64,
        },
        RelocationRecord {
            origin: RelocationOrigin::Materialization {
                object_symbol_handle: table,
            },
            section: SectionKind::Data,
            offset: 24,
            byte_width: 8,
            symbol_handle: function,
            addend: 0,
            kind: RelocationKind::Absolute64,
        },
    ];
    let relocation_plan = |rows: &[RelocationRecord]| {
        let mut plan = RelocationPlan::with_target(object.target);
        for row in rows {
            plan.push_record(row.clone());
        }
        plan
    };
    assert!(validate_data_relocation_roster(&relocations, &relocation_plan(&relocations)).is_ok());
    let mut extra = relocations.clone();
    let mut trap = relocations[0].clone();
    trap.offset = 0;
    extra.push(trap);
    assert!(validate_data_relocation_roster(&relocations, &relocation_plan(&extra)).is_err());
    let mut substituted = relocations.clone();
    substituted[0].symbol_handle = table;
    assert!(validate_data_relocation_roster(&relocations, &relocation_plan(&substituted)).is_err());
    assert!(
        validate_data_relocation_roster(&relocations, &relocation_plan(&relocations[..1])).is_err()
    );
    assert!(validate_data_relocation_roster(&[], &relocation_plan(&relocations)).is_err());
}
