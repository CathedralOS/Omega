//! Parsed source file associations and standalone reusable parse units.

// This module pairs each parsed source file with its root item handles
// (`ParsedSource`, `ParsedSources`, `ParsedRootItems`) and defines `ParsedUnit`,
// a single-page `SyntaxTrees` parsed under private coordinates that can later
// be relocated onto an admitted `SourceId` and page generation without
// re-parsing the source bytes.

pub mod parsed;
