//! Callable and implementation contracts retained by native publication.
//!
//! These are the existing semantic records, not executable bodies. Their
//! canonical wire bytes are prepared once by the wire owner and shared with
//! the records, so artifact writing cannot introduce a second catalog format.

use std::sync::Arc;

use terminal_psi::TerminalCallableCatalog;

#[derive(Debug, Clone, Eq)]
pub struct NativeCodeCatalogs(Arc<CatalogRows>);

impl PartialEq for NativeCodeCatalogs {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
            || (self.0.callable_bytes == other.0.callable_bytes
                && self.0.callables == other.0.callables)
    }
}

#[derive(Debug, PartialEq, Eq)]
struct CatalogRows {
    callables: TerminalCallableCatalog,
    callable_bytes: Vec<u8>,
}

impl NativeCodeCatalogs {
    /// Freeze the existing records and their canonical publication bytes.
    /// Encoding checks scalar closure; it does not establish callable authority
    /// or replace source correspondence and artifact contract validation.
    pub fn seal(
        callables: TerminalCallableCatalog,
    ) -> Result<Self, psi_declaration_encoding::CodecError> {
        let callable_bytes = psi_callable_encoding::encode_callable_catalog(&callables)?;
        Ok(Self(Arc::new(CatalogRows {
            callables,
            callable_bytes,
        })))
    }

    pub fn callables(&self) -> &TerminalCallableCatalog {
        &self.0.callables
    }

    pub(crate) fn encoded_len(&self) -> usize {
        8 + self.0.callable_bytes.len()
    }

    pub(crate) fn encode(&self, mut write: impl FnMut(&[u8])) {
        write(&(self.0.callable_bytes.len() as u64).to_le_bytes());
        write(&self.0.callable_bytes);
    }
}

impl Default for NativeCodeCatalogs {
    fn default() -> Self {
        Self::seal(Default::default()).expect("empty semantic catalogs have a canonical encoding")
    }
}

#[cfg(test)]
mod tests;
