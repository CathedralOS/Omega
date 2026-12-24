//! Top-level and nested declaration parsers.
//!
//! Directory map (mirrors `source/.../01_tokens-to-syntax-trees/declarations/`):
//! - `items`: top-level and nested item dispatch (`ParsedDeclaration`, `parse_item`).
//! - `bindings/`: `constants`, `imports`, `namespaces`, and `operators`.
//! - `contracts_and_types/`: `capabilities`, `conformances`, `data/`, `domains`, `measures`, and `traits`.
//! - `machines_and_bindings/`: `machines`, `machine_bodies`, and `mathematical_bindings`.

pub(crate) mod bindings;
pub(crate) mod contracts_and_types;
pub(crate) mod items;
pub(crate) mod machines_and_bindings;

pub(crate) use bindings::{constants, imports, namespaces, operators};
pub(crate) use contracts_and_types::{capabilities, conformances, data, domains, measures, traits};
pub(crate) use machines_and_bindings::{machine_bodies, machines, mathematical_bindings};
