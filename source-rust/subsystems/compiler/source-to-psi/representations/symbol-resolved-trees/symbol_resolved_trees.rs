//! Symbol-resolved Omega trees between lexical name binding and typing.
//! The forest has ordered declaration roots, backing arenas and the symbol table
//! that gives each resolved occurrence its identity.

#![forbid(unsafe_code)]
#![allow(
    clippy::obfuscated_if_else,
    reason = "valid-handle copy expressions use one uniform then/fallback idiom"
)]

pub use crate as source_resolved;
use source_declarations::source_selections;
use source_symbol_table::{source_inputs, source_symbols, source_tables};
use source_symbols::SymbolTable;
use std::ops::{Deref, DerefMut};
use symbols::SymbolHandle;

macro_rules! deref_to_storage {
    ($wrapper:ty => $storage:ty) => {
        impl Deref for $wrapper {
            type Target = $storage;

            fn deref(&self) -> &Self::Target {
                &self.storage
            }
        }

        impl DerefMut for $wrapper {
            fn deref_mut(&mut self) -> &mut Self::Target {
                &mut self.storage
            }
        }
    };
}

mod alias_bodies;
pub mod continuations;
mod nodes;
mod roots;
mod selections;
pub mod side_table;
pub mod tables;

pub use nodes::{
    callable_values, calls, control_flow, data_definitions, declarations, evidence,
    machine_declarations, names, type_system, values,
};
pub use roots::SymbolResolvedRoots;
/// The statement spans of block values inside resolved statements.
pub mod block_values {
    pub use crate::nodes::state_bodies::{
        nested_block_statement_spans, statement_block_spans, statement_blocks,
    };
}
pub use selections::{
    AuthoredSelectionExtensionFrontier, AuthoredSelectionExtensionRebaseError,
    AuthoredSelectionOccurrenceStore,
};
pub use side_table::{
    CallRoute, CallRouteEntry, CallRouteKind, FileAliasEntry, MachineOverloadEntry, ResolveRefusal,
    ResolveRefusalKind, ResolvedSideTable, ResolvedSyntaxProgram, SymbolId,
};
pub use tables::{
    SymbolResolvedBodyStorage, SymbolResolvedDeclarationStorage, SymbolResolvedTypeStorage,
    TableAppendFrontier, lookup_indexes,
};

#[cfg(any(test, feature = "test-support"))]
pub mod storage {
    pub use super::tables;
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct SymbolResolvedTrees {
    pub roots: SymbolResolvedRoots,
    pub tables: SymbolResolvedTableStorage,
    pub symbols: SymbolTable,
    pub service_reaches:
        crate::source_tables::ServiceReachTable<crate::trait_definition::TraitRequirement>,
    pub service_reach_rows: crate::source_tables::ServiceReachRowTable,
    pub authored_service_reach_rows:
        source_symbol_table::owner_rows::OwnerSortedRows<signature::AuthoredServiceReachRow>,
    pub semantic_domains: crate::source_tables::SemanticDomainTable,
    pub external_bindings: crate::source_tables::ExternalBindingTable,
    pub evidence_forwardings: Vec<statement::EvidenceForwarding>,
    pub generic_binding_overlaps: Vec<GenericBindingOverlap>,
    pub pending_token_shape_comparisons: Vec<PendingTokenShapeComparison>,
}

/// Typing decides whether this visible generic's bound denotes a value or a type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct GenericBindingOverlap {
    pub machine: SymbolHandle,
    pub parameter: SymbolHandle,
    pub binding: source_text::SourceSpan,
}

/// Dependent operand shapes must be compared after their types are lowered.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct PendingTokenShapeComparison {
    pub earlier: SymbolHandle,
    pub later: SymbolHandle,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct SymbolResolvedTableStorage {
    pub declarations: SymbolResolvedDeclarationStorage,
    pub bodies: SymbolResolvedBodyStorage,
    pub types: SymbolResolvedTypeStorage,
    authored_declaration_selections: AuthoredDeclarationSelections,
}

impl SymbolResolvedTrees {
    pub fn replace_sources(&mut self, sources: std::sync::Arc<crate::source_inputs::SourceMap>) {
        self.symbols.replace_sources(sources);
    }

    pub fn write_deduplicated_symbols(
        &self,
        shared_symbols: Option<&SymbolTable>,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        use record_storage::Record;
        let reuse_symbols =
            shared_symbols.is_some_and(|shared| shared.same_without_sources(&self.symbols));
        output.record(|output| {
            self.roots.write(output)?;
            self.tables.write(output)?;
            reuse_symbols.write(output)?;
            if !reuse_symbols {
                self.symbols.write(output)?;
            }
            self.service_reaches.write(output)?;
            self.service_reach_rows.write(output)?;
            self.authored_service_reach_rows.write(output)?;
            self.semantic_domains.write(output)?;
            self.external_bindings.write(output)?;
            self.evidence_forwardings.write(output)?;
            self.generic_binding_overlaps.write(output)?;
            self.pending_token_shape_comparisons.write(output)
        })
    }

    pub fn read_deduplicated_symbols<Context>(
        shared_symbols: &SymbolTable,
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        use record_storage::Record;
        input.record(|input| {
            let roots = SymbolResolvedRoots::read(input)?;
            let tables = SymbolResolvedTableStorage::read(input)?;
            let reuse_symbols = bool::read(input)?;
            let symbols = if reuse_symbols {
                shared_symbols.clone()
            } else {
                SymbolTable::read(input)?
            };
            Ok(Self {
                roots,
                tables,
                symbols,
                service_reaches: Record::read(input)?,
                service_reach_rows: Record::read(input)?,
                authored_service_reach_rows: Record::read(input)?,
                semantic_domains: Record::read(input)?,
                external_bindings: Record::read(input)?,
                evidence_forwardings: Record::read(input)?,
                generic_binding_overlaps: Record::read(input)?,
                pending_token_shape_comparisons: Record::read(input)?,
            })
        })
    }

    pub fn with_roots(
        roots: SymbolResolvedRoots,
        tables: SymbolResolvedTableStorage,
        symbols: SymbolTable,
    ) -> Self {
        Self {
            roots,
            tables,
            symbols,
            service_reaches: crate::source_tables::ServiceReachTable::default(),
            service_reach_rows: crate::source_tables::ServiceReachRowTable::default(),
            authored_service_reach_rows: Default::default(),
            semantic_domains: crate::source_tables::SemanticDomainTable::default(),
            external_bindings: crate::source_tables::ExternalBindingTable::default(),
            evidence_forwardings: Vec::new(),
            generic_binding_overlaps: Vec::new(),
            pending_token_shape_comparisons: Vec::new(),
        }
    }

    /// Pre-size hot declaration, type, expression, and statement arenas from
    /// parsed syntax counts before fresh resolution populates this forest.
    pub fn reserve_for_syntax_counts(
        &mut self,
        root_items: usize,
        expressions: usize,
        statements: usize,
        transition_targets: usize,
        type_references: usize,
        constraints: usize,
    ) {
        self.tables.declarations.machine_states.reserve(root_items);
        self.tables
            .declarations
            .machine_state_handles
            .reserve(root_items);
        self.tables
            .declarations
            .state_parameters
            .reserve(root_items * 2);
        self.tables.declarations.data_members.reserve(root_items);
        self.tables
            .declarations
            .data_type_parameters
            .reserve(root_items);
        self.tables
            .declarations
            .signature_contracts
            .reserve(root_items);
        self.tables
            .declarations
            .child_type_references
            .reserve(type_references);
        self.tables.types.constraints.reserve(constraints);
        self.tables
            .types
            .references
            .reserve(type_references, constraints);
        self.tables.bodies.expressions.reserve(expressions);
        self.tables
            .bodies
            .statements
            .reserve(statements, transition_targets);
    }
}

impl Deref for SymbolResolvedTrees {
    type Target = SymbolResolvedRoots;

    fn deref(&self) -> &Self::Target {
        &self.roots
    }
}

impl DerefMut for SymbolResolvedTrees {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.roots
    }
}

pub use arena::OrderedRootArena;
pub use calls::signature;
pub use control_flow::{machine, state, statement};
#[cfg(any(test, feature = "test-support"))]
pub use declaration_selection::{
    AuthoredDeclarationSelection, ResolvedAuthoredDeclarationSelection,
};
pub use declaration_selection::{
    AuthoredDeclarationSelectionExposure, AuthoredDeclarationSelectionKind,
    AuthoredDeclarationSelectionLateBinding, AuthoredDeclarationSelectionOccurrenceId,
    AuthoredDeclarationSelectionRecordError, AuthoredDeclarationSelectionSuffixRebase,
    AuthoredDeclarationSelectionSuffixRebaseError, AuthoredDeclarationSelectionTarget,
    AuthoredDeclarationSelections,
};
pub use declarations::{constant, data, domain, measure, trait_definition, type_aliases, wire};
pub use evidence::{mathematical, proposition};
pub use names::name;
pub use type_system::types;
pub use values::expression;

pub mod declaration_selection {
    #[cfg(any(test, feature = "test-support"))]
    pub use crate::source_selections::{
        AuthoredDeclarationSelection, AuthoredDeclarationSelectionFinalizationError,
        CompilerDerivedSelectionPartition,
    };
    pub use crate::source_selections::{
        AuthoredDeclarationSelectionOccurrenceId, AuthoredDeclarationSelectionRecordError,
        AuthoredDeclarationSelectionSuffixRebase, AuthoredDeclarationSelectionSuffixRebaseError,
        AuthoredDeclarationSelections,
    };
    pub use source_declarations::declaration_selection::AuthoredDeclarationSelectionExposure;
    #[cfg(any(test, feature = "test-support"))]
    pub use source_declarations::declaration_selection::AuthoredDeclarationSelectionIntrinsic;
    pub use source_declarations::declaration_selection::AuthoredDeclarationSelectionKind;
    pub use source_declarations::declaration_selection::AuthoredDeclarationSelectionLateBinding;
    pub use source_declarations::declaration_selection::AuthoredDeclarationSelectionTarget;
    #[cfg(any(test, feature = "test-support"))]
    pub use source_declarations::declaration_selection::BuildOperation;
    #[cfg(any(test, feature = "test-support"))]
    pub use source_declarations::declaration_selection::CollectionMeasure;
    #[cfg(any(test, feature = "test-support"))]
    pub use source_declarations::declaration_selection::ResolvedAuthoredDeclarationSelection;
}

#[cfg(test)]
#[path = "tests/resolved_records/mod.rs"]
mod tests;
