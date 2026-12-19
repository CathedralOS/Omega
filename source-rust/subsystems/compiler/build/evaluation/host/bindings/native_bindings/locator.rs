// Support decoders for `native_bindings` that validate and translate evaluated
// `ForeignBinding` and `ForeignExport` payloads into compiler-owned locator
// candidates.

use semantic_vocabulary::{ForeignExportCandidate, ForeignLocatorCandidate, NativeBindingLocator};

pub(super) trait NativeLocatorValue: Sized {
    fn case(&self) -> Result<NativeLocatorCase<'_, Self>, String>;
    fn integer(&self) -> Result<i128, String>;
    fn bytes(&self, width: u64, label: &str) -> Result<Vec<u8>, String>;
}

pub(super) struct NativeLocatorCase<'value, Value> {
    pub name: &'value str,
    pub fields: Vec<(&'value str, Value)>, // Ordered to match the compiler-owned variant declaration.
}

pub(super) fn decode_native_locator<Value: NativeLocatorValue>(
    value: Value,
    widths: [u64; 3],
) -> Result<NativeBindingLocator, String> {
    let binding = value.case()?;
    if binding.name == "Syscall" {
        require_unused_width(widths[0], "Syscall ObjectLength")?;
        require_unused_width(widths[1], "Syscall SymbolLength")?;
        require_unused_width(widths[2], "Syscall VersionLength")?;
        let [number] = exact_fields(binding, ["number"])?;
        let number = u64::try_from(number.integer()?)
            .map_err(|_| "ForeignBinding::Syscall number must fit u64".to_owned())?;
        return Ok(NativeBindingLocator::Syscall { number });
    }
    if binding.name != "DllImport" {
        return Err("native binding must evaluate to its exact ForeignBinding::DllImport or ForeignBinding::Syscall payload".to_owned());
    }
    let [import] = exact_fields(binding, ["import"])?;
    let case = import.case()?;
    let locator = match case.name {
        "PeByName" => {
            require_unused_width(widths[2], "PeByName VersionLength")?;
            let [library, export] = exact_fields(case, ["library", "export"])?;
            ForeignLocatorCandidate::PeByName {
                library: library.bytes(widths[0], "PeByName library")?,
                export: export.bytes(widths[1], "PeByName export")?,
            }
        }
        "PeByOrdinal" => {
            require_unused_width(widths[1], "PeByOrdinal SymbolLength")?;
            require_unused_width(widths[2], "PeByOrdinal VersionLength")?;
            let [library, ordinal] = exact_fields(case, ["library", "ordinal"])?;
            let ordinal = u16::try_from(ordinal.integer()?)
                .map_err(|_| "PeByOrdinal ordinal must fit nonzero u16".to_owned())?;
            if ordinal == 0 {
                return Err("PeByOrdinal ordinal must be nonzero".to_owned());
            }
            ForeignLocatorCandidate::PeByOrdinal {
                library: library.bytes(widths[0], "PeByOrdinal library")?,
                ordinal,
            }
        }
        "ElfVersioned" => {
            let [object, symbol, version] = exact_fields(case, ["object", "symbol", "version"])?;
            ForeignLocatorCandidate::ElfVersioned {
                object: object.bytes(widths[0], "ElfVersioned object")?,
                symbol: symbol.bytes(widths[1], "ElfVersioned symbol")?,
                version: version.bytes(widths[2], "ElfVersioned version")?,
            }
        }
        "MachODylibSymbol" => {
            require_unused_width(widths[2], "MachODylibSymbol VersionLength")?;
            let [install_name, symbol] = exact_fields(case, ["install_name", "symbol"])?;
            ForeignLocatorCandidate::MachODylibSymbol {
                install_name: install_name.bytes(widths[0], "MachODylibSymbol install_name")?,
                symbol: symbol.bytes(widths[1], "MachODylibSymbol symbol")?,
            }
        }
        "WasmImport" => {
            require_unused_width(widths[2], "WasmImport VersionLength")?;
            let [module, name] = exact_fields(case, ["module", "name"])?;
            let module = module.bytes(widths[0], "WasmImport module")?;
            let name = name.bytes(widths[1], "WasmImport name")?;
            if std::str::from_utf8(&module).is_err() || std::str::from_utf8(&name).is_err() {
                return Err("WasmImport module and name must be valid UTF-8".to_owned());
            }
            ForeignLocatorCandidate::WasmImport { module, name }
        }
        name => return Err(format!("unknown compiler-owned DllImport case `{name}`")),
    };
    Ok(NativeBindingLocator::Import(locator))
}

pub(super) fn decode_foreign_export_locator<Value: NativeLocatorValue>(
    value: Value,
    widths: [u64; 3],
) -> Result<ForeignExportCandidate, String> {
    let case = value.case()?;
    let decode_section = |field: Value| -> Result<Vec<u8>, String> {
        let bytes = field.bytes(widths[2], "ForeignExport section")?;
        if bytes.contains(&0) {
            return Err("ForeignExport section must not contain NUL bytes".to_owned());
        }
        Ok(bytes)
    };
    let require_symbol = |field: Value, label: &str| -> Result<Vec<u8>, String> {
        let bytes = field.bytes(widths[0], label)?;
        if bytes.is_empty() || bytes.contains(&0) {
            return Err(format!("{label} must be non-empty and NUL-free"));
        }
        Ok(bytes)
    };
    match case.name {
        "PeByName" => {
            require_unused_width(widths[1], "PeByName VersionLength")?;
            let [export, section] = exact_fields(case, ["export", "section"])?;
            Ok(ForeignExportCandidate::PeByName {
                export: require_symbol(export, "PeByName export")?,
                section: decode_section(section)?,
            })
        }
        "PeByOrdinal" => {
            require_unused_width(widths[1], "PeByOrdinal VersionLength")?;
            let [ordinal, export, section] = exact_fields(case, ["ordinal", "export", "section"])?;
            let ordinal = u16::try_from(ordinal.integer()?)
                .map_err(|_| "PeByOrdinal ordinal must fit nonzero u16".to_owned())?;
            if ordinal == 0 {
                return Err("PeByOrdinal ordinal must be nonzero".to_owned());
            }
            let export = export.bytes(widths[0], "PeByOrdinal export")?;
            if export.contains(&0) {
                return Err("PeByOrdinal export must not contain NUL bytes".to_owned());
            }
            Ok(ForeignExportCandidate::PeByOrdinal {
                ordinal,
                export,
                section: decode_section(section)?,
            })
        }
        "ElfVersioned" => {
            let [symbol, version, section] = exact_fields(case, ["symbol", "version", "section"])?;
            let version = version.bytes(widths[1], "ElfVersioned version")?;
            if version.contains(&0) {
                return Err("ElfVersioned version must not contain NUL bytes".to_owned());
            }
            Ok(ForeignExportCandidate::ElfVersioned {
                symbol: require_symbol(symbol, "ElfVersioned symbol")?,
                version,
                section: decode_section(section)?,
            })
        }
        "MachOSymbol" => {
            require_unused_width(widths[1], "MachOSymbol VersionLength")?;
            let [symbol, section] = exact_fields(case, ["symbol", "section"])?;
            Ok(ForeignExportCandidate::MachOSymbol {
                symbol: require_symbol(symbol, "MachOSymbol symbol")?,
                section: decode_section(section)?,
            })
        }
        "WasmExport" => {
            require_unused_width(widths[1], "WasmExport VersionLength")?;
            require_unused_width(widths[2], "WasmExport SectionLength")?;
            let [name] = exact_fields(case, ["name"])?;
            let name = require_symbol(name, "WasmExport name")?;
            if std::str::from_utf8(&name).is_err() {
                return Err("WasmExport name must be valid UTF-8".to_owned());
            }
            Ok(ForeignExportCandidate::WasmExport { name })
        }
        name => Err(format!(
            "unknown compiler-owned ForeignExport case `{name}`"
        )),
    }
}

// Enforce exact field count, names, and declaration order so schema drift
// between the stdlib declaration and this decoder fails closed immediately.
fn exact_fields<Value: NativeLocatorValue, const N: usize>(
    case: NativeLocatorCase<'_, Value>,
    names: [&str; N],
) -> Result<[Value; N], String> {
    if case.fields.len() != N
        || case
            .fields
            .iter()
            .zip(names)
            .any(|((actual, _), expected)| *actual != expected)
    {
        return Err(
            "evaluated foreign locator payload fields drifted from the compiler-owned declaration"
                .to_owned(),
        );
    }
    let mut fields = case.fields.into_iter();
    Ok(std::array::from_fn(|_| {
        fields.next().expect("checked field count").1
    }))
}

// Unused generic length parameters on a variant must be zero so callers cannot
// smuggle unconsumed width parameters through the locator schema.
fn require_unused_width(width: u64, label: &str) -> Result<(), String> {
    (width == 0)
        .then_some(())
        .ok_or_else(|| format!("{label} must be zero for this locator case"))
}

#[cfg(test)]
mod tests {
    use super::*;

    enum StubValue {
        Case {
            name: &'static str,
            fields: Vec<(&'static str, StubValue)>,
        },
        Int(i128),
        Bytes(Vec<u8>),
    }

    impl NativeLocatorValue for StubValue {
        fn case(&self) -> Result<NativeLocatorCase<'_, Self>, String> {
            match self {
                Self::Case { name, fields } => Ok(NativeLocatorCase {
                    name,
                    fields: fields
                        .iter()
                        .map(|(k, v)| {
                            (
                                *k,
                                match v {
                                    Self::Int(n) => Self::Int(*n),
                                    Self::Bytes(b) => Self::Bytes(b.clone()),
                                    Self::Case { name, fields } => Self::Case {
                                        name,
                                        fields: fields
                                            .iter()
                                            .map(|(fk, fv)| {
                                                (
                                                    *fk,
                                                    match fv {
                                                        Self::Int(n) => Self::Int(*n),
                                                        Self::Bytes(b) => Self::Bytes(b.clone()),
                                                        Self::Case { .. } => unreachable!(),
                                                    },
                                                )
                                            })
                                            .collect(),
                                    },
                                },
                            )
                        })
                        .collect(),
                }),
                Self::Int(_) | Self::Bytes(_) => Err("expected case".to_owned()),
            }
        }

        fn integer(&self) -> Result<i128, String> {
            match self {
                Self::Int(n) => Ok(*n),
                Self::Case { .. } | Self::Bytes(_) => Err("expected integer".to_owned()),
            }
        }

        fn bytes(&self, width: u64, _label: &str) -> Result<Vec<u8>, String> {
            match self {
                Self::Bytes(b) if b.len() as u64 == width => Ok(b.clone()),
                Self::Case { .. } | Self::Int(_) | Self::Bytes(_) => {
                    Err("width mismatch".to_owned())
                }
            }
        }
    }

    #[test]
    fn locator_decoders_enforce_widths_ordinals_nuls_and_utf8() {
        let syscall = StubValue::Case {
            name: "Syscall",
            fields: vec![("number", StubValue::Int(60))],
        };
        assert_eq!(
            decode_native_locator(syscall, [0, 0, 0]).unwrap(),
            NativeBindingLocator::Syscall { number: 60 }
        );

        let bad_wasm = StubValue::Case {
            name: "DllImport",
            fields: vec![(
                "import",
                StubValue::Case {
                    name: "WasmImport",
                    fields: vec![
                        ("module", StubValue::Bytes(vec![0xff, 0xfe])),
                        ("name", StubValue::Bytes(b"exit".to_vec())),
                    ],
                },
            )],
        };
        assert!(decode_native_locator(bad_wasm, [2, 4, 0]).is_err());

        let nul_export = StubValue::Case {
            name: "PeByName",
            fields: vec![
                ("export", StubValue::Bytes(b"exit".to_vec())),
                ("section", StubValue::Bytes(b"a\0b".to_vec())),
            ],
        };
        assert!(decode_foreign_export_locator(nul_export, [4, 0, 3]).is_err());
    }
}
