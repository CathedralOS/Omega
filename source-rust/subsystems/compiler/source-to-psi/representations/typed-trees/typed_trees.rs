//! Typed Omega declarations and bodies after type checking.
//! Ordered roots select declarations from the tables. The symbol table, source
//! selections and retained type identities belong to the same checked forest.
#![forbid(unsafe_code)]
#![allow(
    clippy::obfuscated_if_else,
    reason = "valid-handle copy expressions use one uniform then/fallback idiom"
)]

pub use crate as source_state;
use crate::product_operand::ProductOperandApplication;
use crate::source_symbols::SymbolTable;
use arena::{Handle, OwnedInterner};
use source_declarations::{declaration_selection, source_selections};
use source_symbol_table::{source_inputs, source_symbols, source_tables};
use symbols::SymbolHandle;

#[derive(Debug, Default, PartialEq, Eq, record_storage::Record)]
#[record(
    format = b"OmegaTypedTrees4",
    write_scope = crate::source_state::type_identity::write_under_own_numbering
)]
pub struct TypedTrees {
    pub identity: ProgramIdentity,
    pub package_openings: arena::RootedArena<package_openings::PackageOpening>,
    /// Retained projection results, ordered by expression identity.
    pub package_projections: Vec<package_openings::OpenedPackageField>,
    /// The entered declaration of a private Build judgment, in this forest's
    /// source table. Its entry file is checked whole for a subject request.
    /// A later request establishes its own selection when reusing typed source.
    #[record(skip)]
    pub build_invocation_entry: Option<source_text::SourceSpan>,
    pub excluded_authored_selection_occurrences: AuthoredSelectionExclusions,
    pub roots: TypedTreeRoots,
    pub tables: TypedTreeTables,
    pub symbols: SymbolTable,
    pub service_reaches: crate::source_tables::ServiceReachTable<
        crate::source_state::trait_definition::RetainedTraitScope,
    >,
    pub service_reach_rows: crate::source_tables::ServiceReachRowTable,
    pub authored_service_reach_rows:
        source_symbol_table::owner_rows::OwnerSortedRows<signature::AuthoredServiceReachRow>,
    pub semantic_domains: crate::source_tables::SemanticDomainTable,
    pub applied_domain_applications: domain::AppliedDomainApplications,
    pub applied_data_cleanup_selections: Vec<domain::AppliedDataCleanupSelection>,
    /// Build's admitted carriers, ordered by the opaque declaration's symbol.
    pub opaque_representation_selections:
        Vec<opaque_representations::OpaqueRepresentationSelection>,
    pub external_bindings: crate::source_tables::ExternalBindingTable,
    pub plan_laid_layouts: Vec<PlanLaidLayout>,
    pub plan_laid_target_layouts: arena::RootedArena<PlanLaidTargetLayout>,
    pub plan_laid_schema_fields: arena::RootedArena<PlanLaidSchemaField>,
    pub plan_laid_schema_cases: arena::RootedArena<PlanLaidSchemaCase>,
    pub plan_laid_retired_identities: arena::RootedArena<PlanLaidRetiredIdentity>,
    pub access_view_plans: Vec<AccessViewPlan>,
    pub access_lifecycle_plans: arena::RootedArena<AccessLifecyclePlan>,
    pub access_policy_invocations: arena::RootedArena<source_text::SourceSpan>,
    pub access_borrow_factories: arena::RetainedRows<expression::AccessBorrowOperationRequest>,
    pub machine_specializations: MachineSpecializations,
    pub captured_machine_applications: CapturedMachineApplicationTable,
    pub captured_machine_states: arena::RootedArena<CapturedMachineState>,
    pub trait_implementation_applications: arena::RootedArena<TraitImplementationApplication>,
    pub data_implementation_applications: arena::RootedArena<DataImplementationApplication>,
    /// Requests no pass served, on the declarations that hold them, ordered
    /// by declaration (`deferred_refusals.rs`).
    pub deferred_refusals: arena::RetainedRows<deferred_refusals::DeferredRefusal>,
    pub evidence_forwardings: Vec<EvidenceForwarding>,
    pub proof_output_calls: Vec<ProofOutputCall>,
    pub ranking_expression_custody: source_symbol_table::owner_rows::OwnerSortedRows<
        crate::source_state::ranking::RankingExpressionCustody,
    >,
    pub pending_const_range_endpoints:
        crate::storage::HandleSet<crate::source_state::expression::ExpressionNode>,
    pub constant_recipes: arena::RootedArena<constant_recipes::RetainedConstantRecipe>,
    pub constant_expression_contexts:
        arena::RootedArena<constant_recipes::ConstantExpressionContext>,
    pub constant_recipe_closure: constant_recipes::ConstantRecipeClosure,
    pub callable_identities:
        OwnedInterner<crate::source_state::type_identity::CallableIdentityTable>,
    pub type_identities: crate::source_state::type_identity::TypeIdentityTable,
}

const PARALLEL_TYPED_TREES_FORMAT: &[u8] = b"OmegaTypedTreesP1";
const PARALLEL_SECTION_COUNT: usize = 6;

impl TypedTrees {
    /// Encodes `TypedTrees` as 6 independent length-prefixed frames
    /// (`expression_table`, `statement_table`, `type_reference_table`,
    /// `symbols`, remaining `tables`, remaining `TypedTrees` metadata)
    /// so `core_store` / `base_store` can decode them in parallel.
    pub fn write_parallel_sections(
        &self,
        limits: record_storage::RecordLimits,
        omit_symbol_sources: bool,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        use record_storage::Record;
        let encode_expr = || record_storage::encode(&self.tables.expression_table, limits);
        let encode_stmt = || record_storage::encode(&self.tables.statement_table, limits);
        let encode_type_ref = || record_storage::encode(&self.tables.type_reference_table, limits);
        let encode_symbols = || {
            if omit_symbol_sources {
                source_symbols::with_omitted_symbol_table_sources(|| {
                    record_storage::encode(&self.symbols, limits)
                })
            } else {
                record_storage::encode(&self.symbols, limits)
            }
        };
        let encode_other_tables = || {
            let mut writer = record_storage::RecordWriter::new(limits);
            self.tables.write_without_body_tables(&mut writer)?;
            Ok(writer.finish())
        };
        let encode_rest = || {
            let mut writer = record_storage::RecordWriter::new(limits);
            self.write_without_tables_and_symbols(&mut writer)?;
            Ok(writer.finish())
        };

        let frames: [Result<Vec<u8>, record_storage::RecordError>; PARALLEL_SECTION_COUNT] =
            if worker_budget::current_workers() > 1 {
                let (((f0, f1), f2), ((f3, f4), f5)) = worker_budget::join(
                    || {
                        worker_budget::join(
                            || worker_budget::join(encode_expr, encode_stmt),
                            encode_type_ref,
                        )
                    },
                    || {
                        worker_budget::join(
                            || worker_budget::join(encode_symbols, encode_other_tables),
                            encode_rest,
                        )
                    },
                );
                [f0, f1, f2, f3, f4, f5]
            } else {
                [
                    encode_expr(),
                    encode_stmt(),
                    encode_type_ref(),
                    encode_symbols(),
                    encode_other_tables(),
                    encode_rest(),
                ]
            };

        let mut encoded = Vec::with_capacity(PARALLEL_SECTION_COUNT);
        for frame in frames {
            encoded.push(frame?);
        }
        output.extend(PARALLEL_TYPED_TREES_FORMAT)?;
        for frame in &encoded {
            let len = u32::try_from(frame.len())
                .map_err(|_| output.error("parallel TypedTrees section exceeds u32 length"))?;
            len.write(output)?;
        }
        for frame in &encoded {
            output.extend(frame)?;
        }
        Ok(())
    }

    /// Decodes a `TypedTrees` encoded by [`Self::write_parallel_sections`],
    /// running all 6 section decoders in parallel when worker threads are available.
    pub fn read_parallel_sections<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
        limits: record_storage::RecordLimits,
    ) -> Result<Self, record_storage::RecordError> {
        use record_storage::Record;
        let format = input.take(PARALLEL_TYPED_TREES_FORMAT.len())?;
        if format != PARALLEL_TYPED_TREES_FORMAT {
            return Err(input.error("unsupported parallel TypedTrees record format"));
        }
        let mut lengths = [0usize; PARALLEL_SECTION_COUNT];
        let mut total_len = 0usize;
        for slot in &mut lengths {
            let len = u32::read(input)? as usize;
            total_len = total_len
                .checked_add(len)
                .ok_or_else(|| input.error("parallel TypedTrees total length overflow"))?;
            *slot = len;
        }
        let payload = input.take(total_len)?;
        let mut slices = [&[][..]; PARALLEL_SECTION_COUNT];
        let mut offset = 0usize;
        for (slot, &len) in slices.iter_mut().zip(&lengths) {
            *slot = &payload[offset..offset + len];
            offset += len;
        }

        let decode_expr =
            || record_storage::decode::<expression::ExpressionTable>(slices[0], limits);
        let decode_stmt = || {
            record_storage::decode::<crate::source_state::statement::StatementTable>(
                slices[1], limits,
            )
        };
        let decode_type_ref =
            || record_storage::decode::<types::TypeReferenceTable>(slices[2], limits);
        let decode_symbols = || record_storage::decode::<SymbolTable>(slices[3], limits);
        let decode_other_tables = || {
            let mut reader = record_storage::RecordReader::<()>::new(slices[4], limits)?;
            let tables = TypedTreeTables::read_with_body_tables(
                &mut reader,
                expression::ExpressionTable::default(),
                crate::source_state::statement::StatementTable::default(),
                types::TypeReferenceTable::default(),
            )?;
            reader.finish()?;
            Ok(tables)
        };
        let decode_rest = || {
            let mut reader = record_storage::RecordReader::<()>::new(slices[5], limits)?;
            let tree = Self::read_without_tables_and_symbols(&mut reader)?;
            reader.finish()?;
            Ok(tree)
        };

        let (expr, stmt, type_ref, symbols, other_tables, rest) =
            if worker_budget::current_workers() > 1 {
                let (((r0, r1), r2), ((r3, r4), r5)) = worker_budget::join(
                    || {
                        worker_budget::join(
                            || worker_budget::join(decode_expr, decode_stmt),
                            decode_type_ref,
                        )
                    },
                    || {
                        worker_budget::join(
                            || worker_budget::join(decode_symbols, decode_other_tables),
                            decode_rest,
                        )
                    },
                );
                (r0?, r1?, r2?, r3?, r4?, r5?)
            } else {
                (
                    decode_expr()?,
                    decode_stmt()?,
                    decode_type_ref()?,
                    decode_symbols()?,
                    decode_other_tables()?,
                    decode_rest()?,
                )
            };

        let mut tree = rest;
        let mut tables = other_tables;
        tables.expression_table = expr;
        tables.statement_table = stmt;
        tables.type_reference_table = type_ref;
        tree.tables = tables;
        tree.symbols = symbols;
        Ok(tree)
    }

    fn write_without_tables_and_symbols(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        use record_storage::Record;
        self.identity.write(output)?;
        self.package_openings.write(output)?;
        self.package_projections.write(output)?;
        self.excluded_authored_selection_occurrences.write(output)?;
        self.roots.write(output)?;
        self.service_reaches.write(output)?;
        self.service_reach_rows.write(output)?;
        self.authored_service_reach_rows.write(output)?;
        self.semantic_domains.write(output)?;
        self.applied_domain_applications.write(output)?;
        self.applied_data_cleanup_selections.write(output)?;
        self.opaque_representation_selections.write(output)?;
        self.external_bindings.write(output)?;
        self.plan_laid_layouts.write(output)?;
        self.plan_laid_target_layouts.write(output)?;
        self.plan_laid_schema_fields.write(output)?;
        self.plan_laid_schema_cases.write(output)?;
        self.plan_laid_retired_identities.write(output)?;
        self.access_view_plans.write(output)?;
        self.access_lifecycle_plans.write(output)?;
        self.access_policy_invocations.write(output)?;
        self.access_borrow_factories.write(output)?;
        self.machine_specializations.write(output)?;
        self.captured_machine_applications.write(output)?;
        self.captured_machine_states.write(output)?;
        self.trait_implementation_applications.write(output)?;
        self.data_implementation_applications.write(output)?;
        self.deferred_refusals.write(output)?;
        self.evidence_forwardings.write(output)?;
        self.proof_output_calls.write(output)?;
        self.ranking_expression_custody.write(output)?;
        self.pending_const_range_endpoints.write(output)?;
        self.constant_recipes.write(output)?;
        self.constant_expression_contexts.write(output)?;
        self.constant_recipe_closure.write(output)?;
        self.callable_identities.write(output)?;
        self.type_identities.write(output)
    }

    fn read_without_tables_and_symbols<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        use record_storage::Record;
        Ok(Self {
            identity: Record::read(input)?,
            package_openings: Record::read(input)?,
            package_projections: Record::read(input)?,
            build_invocation_entry: None,
            excluded_authored_selection_occurrences: Record::read(input)?,
            roots: Record::read(input)?,
            tables: TypedTreeTables::default(),
            symbols: SymbolTable::default(),
            service_reaches: Record::read(input)?,
            service_reach_rows: Record::read(input)?,
            authored_service_reach_rows: Record::read(input)?,
            semantic_domains: Record::read(input)?,
            applied_domain_applications: Record::read(input)?,
            applied_data_cleanup_selections: Record::read(input)?,
            opaque_representation_selections: Record::read(input)?,
            external_bindings: Record::read(input)?,
            plan_laid_layouts: Record::read(input)?,
            plan_laid_target_layouts: Record::read(input)?,
            plan_laid_schema_fields: Record::read(input)?,
            plan_laid_schema_cases: Record::read(input)?,
            plan_laid_retired_identities: Record::read(input)?,
            access_view_plans: Record::read(input)?,
            access_lifecycle_plans: Record::read(input)?,
            access_policy_invocations: Record::read(input)?,
            access_borrow_factories: Record::read(input)?,
            machine_specializations: Record::read(input)?,
            captured_machine_applications: Record::read(input)?,
            captured_machine_states: Record::read(input)?,
            trait_implementation_applications: Record::read(input)?,
            data_implementation_applications: Record::read(input)?,
            deferred_refusals: Record::read(input)?,
            evidence_forwardings: Record::read(input)?,
            proof_output_calls: Record::read(input)?,
            ranking_expression_custody: Record::read(input)?,
            pending_const_range_endpoints: Record::read(input)?,
            constant_recipes: Record::read(input)?,
            constant_expression_contexts: Record::read(input)?,
            constant_recipe_closure: Record::read(input)?,
            callable_identities: Record::read(input)?,
            type_identities: Record::read(input)?,
        })
    }
}

#[macro_use]
mod table_macros;
pub(crate) use table_macros::{declaration_columns, span_columns, typed_tree_table};
mod callables;
mod definitions;
mod exports;
mod expressions;
pub mod package_openings;
pub use callables::finite_family;
mod proofs;
mod storage;
mod type_records;
pub use exports::*;

#[derive(Debug, Clone, Copy, Eq)]
pub struct ProgramIdentity(u64);

impl ProgramIdentity {
    pub fn get(self) -> u64 {
        self.0
    }
}

impl Default for ProgramIdentity {
    fn default() -> Self {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        Self(NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
    }
}

impl PartialEq for ProgramIdentity {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl record_storage::Record for ProgramIdentity {
    fn write(
        &self,
        _: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        Ok(())
    }
    fn read<Context>(
        _: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        Ok(Self::default())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct EvidenceForwarding {
    pub machine_symbol: symbols::SymbolHandle,
    pub state_symbol: symbols::SymbolHandle,
    pub statement_index: usize,
    pub source_statement_index: usize,
    pub target: crate::source_state::name::Identifier,
    pub source: crate::source_state::name::Identifier,
    pub source_conformance: Option<symbols::SymbolHandle>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ProofOutputCall {
    pub machine_symbol: symbols::SymbolHandle,
    pub state_symbol: symbols::SymbolHandle,
    pub statement_index: usize,
    pub source_statement_index: usize,
    pub runtime_call_statement_index: Option<usize>,
    pub bindings: Box<[ProofOutputSelector]>,
    pub call: crate::source_state::expression::ExpressionHandle,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ProofOutputSelector {
    pub output_field: crate::source_state::name::Identifier,
    pub binding: crate::source_state::name::Identifier,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct DataApplicationView {
    definition: Handle<data::DataDefinition>,
    is_closed: bool,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct DesignatedStaticTypeArgument {
    pub owner: symbols::SymbolHandle,
    pub reference: types::TypeReferenceHandle,
    pub source_span: source_text::SourceSpan,
}

fn proof_fact_source_span_index(handle: Handle<domain::ProofFact>) -> usize {
    usize::try_from(handle.arena_index())
        .expect("proof fact source-span index exceeds usize")
        .checked_sub(1)
        .expect("proof fact source-span handle must be valid")
}

pub(crate) fn remapped<'scope>(
    symbol: SymbolHandle,
    symbols: impl Into<SymbolRebinding<'scope>>,
) -> SymbolHandle {
    symbols.into().lookup(symbol).unwrap_or(symbol)
}

pub(crate) fn escape(value: &str) -> String {
    let mut out = String::with_capacity(value.len());
    for character in value.chars() {
        if matches!(character, '\\' | '(' | ')' | ',') {
            out.push('\\');
        }
        out.push(character);
    }
    out
}

pub mod typed_trees {
    pub use crate::source_state::*;
}
