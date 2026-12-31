// Intrinsic publication, build-member registration, toolchain/build scope flags,
// and core-service lookup on `SideTableSymbolIndex`.

use super::*;

impl SideTableSymbolIndex {
    pub(crate) fn publish_intrinsics(
        &self,
        resolved: &mut symbol_resolved_trees::side_table::ResolvedSideTable,
    ) {
        self.publish_declaration_intrinsics_from(resolved, 0);
        self.publish_transient_builtin_types(resolved);
    }

    pub(in crate::side_table) fn publish_transient_builtin_types(
        &self,
        resolved: &mut ResolvedSideTable,
    ) {
        resolved
            .builtin_types
            .extend_from_slice(&self.transient_builtin_types);
    }

    pub(in crate::side_table) fn publish_intrinsics_from(
        &self,
        resolved: &mut ResolvedSideTable,
        first: usize,
    ) {
        self.publish_declaration_intrinsics_from(resolved, first);
        self.publish_transient_builtin_types(resolved);
    }

    pub(in crate::side_table) fn publish_declaration_intrinsics_from(
        &self,
        resolved: &mut ResolvedSideTable,
        first: usize,
    ) {
        use symbol_resolved_trees::side_table::IntrinsicDeclaration as Intrinsic;
        let total_decls = self.declaration_count();
        if first >= total_decls {
            return;
        }
        // Module symbols are allocated before declarations. Limit the
        // lookup table to that prefix and preserve the first owner match.
        let installed_builtins = self
            .installed
            .as_ref()
            .map_or(&[][..], |prefix| prefix.builtin_modules.as_slice());
        let mut modules = Vec::new();
        if first == 0 || !self.local.builtin_modules.is_empty() {
            for &(owner, file) in installed_builtins.iter().chain(&self.local.builtin_modules) {
                let slot = owner.zero_based_index();
                if slot >= modules.len() {
                    modules.resize(slot + 1, None);
                }
                modules[slot].get_or_insert(file);
            }
        }
        for (slot, record) in self.declarations().enumerate().skip(first) {
            let symbol = SymbolId::from_zero_based(slot);
            if matches!(
                record.kind,
                SideTableSymbolKind::BuiltinType | SideTableSymbolKind::FixedCore
            ) {
                resolved.builtin_types.push(symbol);
            }
            let Some(name) = self.names.spelling(record.name_id) else {
                continue;
            };
            use language_core::bundled_files::BundledFile;
            let module = record
                .parent()
                .and_then(|parent| modules.get(parent.zero_based_index()).copied().flatten());
            if record.kind == SideTableSymbolKind::Machine
                && let Some(lemma_kind) =
                    symbol_resolved_trees::side_table::NaturalOrderLemmaKind::from_name(name)
            {
                resolved.natural_order_lemmas.push((lemma_kind, symbol));
            }
            if record.kind == SideTableSymbolKind::Machine
                && self
                    .decl_meta_by_slot(symbol.zero_based_index())
                    .is_some_and(|meta| meta.parameter_count == 2)
                && record
                    .parent()
                    .and_then(|parent| self.record(parent))
                    .is_some_and(|owner| owner.kind == SideTableSymbolKind::Module)
            {
                resolved.binary_machines.push(symbol);
            }
            let intrinsic = match record.kind {
                SideTableSymbolKind::Trait if module == Some(BundledFile::CoreUnsafe) => {
                    let Some(atom) = language_core::core_vocabulary::UnsafeAtom::ALL
                        .into_iter()
                        .find(|atom| atom.name() == name)
                    else {
                        continue;
                    };
                    Intrinsic::UnsafeAtom(atom)
                }
                SideTableSymbolKind::Trait
                    if module == Some(BundledFile::CoreSecret) && name == "Declassification" =>
                {
                    Intrinsic::DeclassificationService
                }
                SideTableSymbolKind::Data if module == Some(BundledFile::CoreSecret) => {
                    if name == "Secrecy" {
                        Intrinsic::Secrecy
                    } else if name == "Classified" {
                        Intrinsic::Classified
                    } else {
                        continue;
                    }
                }
                SideTableSymbolKind::TypeAlias
                    if module == Some(BundledFile::CoreSecret) && name == "Secret" =>
                {
                    Intrinsic::SecretAlias
                }
                SideTableSymbolKind::Machine if module == Some(BundledFile::CoreSecret) => {
                    if name == "select" {
                        Intrinsic::SecretSelect
                    } else if name == "declassify" {
                        Intrinsic::SecretDeclassify
                    } else {
                        continue;
                    }
                }
                SideTableSymbolKind::Trait
                    if module == Some(BundledFile::CoreRelation) && name == "MereEquivalence" =>
                {
                    Intrinsic::MereEquivalence
                }
                SideTableSymbolKind::MathematicalDefinition
                    if module == Some(BundledFile::CoreRelation) && name == "IsMere" =>
                {
                    Intrinsic::IsMere
                }
                SideTableSymbolKind::BuiltinFunction
                    if name == "lift"
                        && record
                            .parent()
                            .and_then(|parent| self.record(parent))
                            .is_some_and(|owner| {
                                owner.kind == SideTableSymbolKind::BuiltinType
                                    && self.names.spelling(owner.name_id) == Some("Quotient")
                            }) =>
                {
                    Intrinsic::QuotientLift
                }
                SideTableSymbolKind::MathematicalDefinition
                    if name == "Bound"
                        && record
                            .parent()
                            .and_then(|parent| self.record(parent))
                            .is_some_and(|owner| {
                                owner.kind == SideTableSymbolKind::BuiltinType
                                    && self.names.spelling(owner.name_id) == Some("address")
                            }) =>
                {
                    Intrinsic::AddressBound
                }
                SideTableSymbolKind::Data
                    if record.parent().is_some()
                        && record.parent() == self.build_prelude_module
                        && self.is_toolchain_source(record.source_id()) =>
                {
                    if name == "CompositionMode" {
                        Intrinsic::CompositionMode
                    } else {
                        Intrinsic::BuildFacet(
                            match language_core::build_operations::BuildFacet::installed(name) {
                                Some(facet) => facet,
                                None => continue,
                            },
                        )
                    }
                }
                SideTableSymbolKind::Machine
                    if module == Some(BundledFile::CoreAtomic) && name == "fence" =>
                {
                    Intrinsic::AtomicFence
                }
                SideTableSymbolKind::Machine
                    if record.is_public()
                        && self.is_toolchain_source(record.source_id())
                        && record
                            .parent()
                            .and_then(|parent| self.record(parent))
                            .is_some_and(|owner| owner.kind == SideTableSymbolKind::Module)
                        && let Some(namespace) = self
                            .local
                            .build_prelude_namespaces
                            .iter()
                            .find_map(|&(namespace_name, source_id)| {
                                (source_id == record.source_id()).then_some(namespace_name)
                            })
                            .and_then(|namespace_name| self.names.spelling(namespace_name))
                        && let Some(method) = match namespace {
                            "TestGroup" => {
                                Some(language_core::build_operations::BuildFacet::TestGroupSettings)
                            }
                            other => language_core::build_operations::BuildFacet::installed(other),
                        }
                        .and_then(|facet| facet.method(name)) =>
                {
                    Intrinsic::BuildFacetMethod(method)
                }
                SideTableSymbolKind::Domain if module == Some(BundledFile::CoreNumericPolicy) => {
                    match name {
                        "Wrapping" => Intrinsic::Wrapping,
                        "Saturating" => Intrinsic::Saturating,
                        "Trapping" => Intrinsic::Trapping,
                        _ => continue,
                    }
                }
                SideTableSymbolKind::Machine if module == Some(BundledFile::CoreInteger) => {
                    match name {
                        "bounds" => Intrinsic::IntegerBounds,
                        "carrier" => Intrinsic::IntegerCarrier,
                        "is_fixed_width_integer" => Intrinsic::FixedWidthInteger,
                        "quotient" => Intrinsic::IntegerQuotient,
                        "remainder" => Intrinsic::IntegerRemainder,
                        "embed" => Intrinsic::Embed,
                        _ => continue,
                    }
                }
                SideTableSymbolKind::Data
                    if record.parent().is_some()
                        && record.parent() == self.core_nat_module
                        && name == "Nat" =>
                {
                    Intrinsic::Natural
                }
                SideTableSymbolKind::Machine if module == Some(BundledFile::CoreReflect) => {
                    match name {
                        "inspect_record_fields" => Intrinsic::InspectRecordFields,
                        "visit_runtime_fields" => Intrinsic::VisitRuntimeFields,
                        "visit_runtime_fields_mut" => Intrinsic::VisitRuntimeFieldsMut,
                        "visit_active_fields" => Intrinsic::VisitActiveFields,
                        "visit_active_fields_mut" => Intrinsic::VisitActiveFieldsMut,
                        "callable" | "field" | "parameter" | "case_of" => Intrinsic::Reflection,
                        _ => continue,
                    }
                }
                SideTableSymbolKind::Data if module == Some(BundledFile::CoreReflect) => match name
                {
                    "FieldInfo" => Intrinsic::FieldInfo,
                    "CaseInfo" => Intrinsic::CaseInfo,
                    _ => continue,
                },
                SideTableSymbolKind::Data if module == Some(BundledFile::CoreMeasure) => match name
                {
                    "Quantity" => Intrinsic::Quantity,
                    "IntervalSet" => Intrinsic::IntervalSet,
                    _ => continue,
                },
                SideTableSymbolKind::Data
                    if module == Some(BundledFile::CoreResident) && name == "Resident" =>
                {
                    Intrinsic::Resident
                }
                SideTableSymbolKind::Data if module == Some(BundledFile::CoreEach) => match name {
                    "EachQuantity" => Intrinsic::EachQuantity,
                    "Each" => Intrinsic::Each,
                    "EachAt" => Intrinsic::EachAt,
                    "SparseEach" => Intrinsic::SparseEach,
                    "SparseEachAt" => Intrinsic::SparseEachAt,
                    _ => continue,
                },
                SideTableSymbolKind::Data if module == Some(BundledFile::CoreActivation) => {
                    match name {
                        "ActivationClaim" => Intrinsic::ActivationClaim,
                        "ReadyActivation" | "SuspendedActivation" | "SuspensionLease" => {
                            Intrinsic::BorrowingOpaqueActivation
                        }
                        _ => continue,
                    }
                }
                SideTableSymbolKind::Variant
                    if record
                        .parent()
                        .and_then(|parent| self.record(parent))
                        .is_some_and(|data| {
                            data.kind == SideTableSymbolKind::Data
                                && data.parent().is_some()
                                && data.parent() == self.core_nat_module
                                && self.names.spelling(data.name_id) == Some("Nat")
                        }) =>
                {
                    match name {
                        "Zero" => Intrinsic::NaturalZero,
                        "Succ" => Intrinsic::NaturalSuccessor,
                        _ => continue,
                    }
                }
                SideTableSymbolKind::Data
                    if name == "FloatMeaning"
                        && resolved
                            .core_float_meaning_sources
                            .contains(&record.source_id()) =>
                {
                    Intrinsic::FloatMeaning
                }
                SideTableSymbolKind::Data
                    if name == "FloatClass"
                        && resolved
                            .core_float_operation_sources
                            .contains(&record.source_id()) =>
                {
                    Intrinsic::FloatClass
                }
                SideTableSymbolKind::Machine
                    if resolved
                        .core_float_operation_sources
                        .contains(&record.source_id()) =>
                {
                    let owner = record
                        .parent()
                        .and_then(|parent| self.record(parent))
                        .and_then(|parent| self.names.spelling(parent.name_id));
                    match (owner, name) {
                        (Some("F32"), "meaning") | (Some("Float"), "meaning32") => {
                            Intrinsic::FloatProjection32
                        }
                        (Some("F64"), "meaning") | (Some("Float"), "meaning64") => {
                            Intrinsic::FloatProjection64
                        }
                        (
                            Some("FloatSemantics"),
                            "to_i8" | "to_i16" | "to_i32" | "to_i64" | "to_u8" | "to_u16"
                            | "to_u32" | "to_u64" | "to_i8_saturating" | "to_i16_saturating"
                            | "to_i32_saturating" | "to_i64_saturating" | "to_u8_saturating"
                            | "to_u16_saturating" | "to_u32_saturating" | "to_u64_saturating"
                            | "equal" | "not_equal" | "less" | "less_or_equal" | "greater"
                            | "greater_or_equal" | "is_finite" | "is_nan" | "is_infinite"
                            | "is_normal" | "is_subnormal",
                        ) => Intrinsic::FloatComparison,
                        (Some("FloatSemantics"), _) => Intrinsic::FloatSemantics,
                        (Some(_) | None, _) => continue,
                    }
                }
                SideTableSymbolKind::Data if resolved.layout_storage_symbols.contains(&symbol) => {
                    Intrinsic::LayoutStorage
                }
                SideTableSymbolKind::Data
                    if record
                        .parent()
                        .is_some_and(|scope| self.local.layout_modules.contains(&scope)) =>
                {
                    let Some(kind) = Intrinsic::layout_data(name) else {
                        continue;
                    };
                    kind
                }
                SideTableSymbolKind::Data
                    if record
                        .parent()
                        .is_some_and(|scope| self.code_layout_modules.contains(&scope))
                        && name == "CodeLayout" =>
                {
                    Intrinsic::CodeLayoutRecord
                }
                SideTableSymbolKind::BuiltinType if name == "MachineControl" => {
                    Intrinsic::MachineControl
                }
                SideTableSymbolKind::FixedCore
                    if record
                        .parent()
                        .is_some_and(|scope| self.is_proof_foundation_module(scope)) =>
                {
                    match name {
                        "Type" => Intrinsic::TypeWitness,
                        "Strict" => Intrinsic::Strict,
                        "Level" => Intrinsic::UniverseLevel,
                        "Empty" => Intrinsic::ProofEmpty,
                        "Squash" | "Box" => Intrinsic::Proposition,
                        "Identity" => Intrinsic::Identity,
                        "absurd" => Intrinsic::ProofAbsurd,
                        "box" => Intrinsic::ProofBoxIntro,
                        "unbox" => Intrinsic::ProofUnbox,
                        "open_box" => Intrinsic::ProofOpenBox,
                        "squash" => Intrinsic::ProofSquashIntro,
                        "open_squash" => Intrinsic::ProofOpenSquash,
                        "reflexivity" => Intrinsic::ProofReflexivity,
                        "eliminate_identity" => Intrinsic::ProofEliminateIdentity,
                        "maximum_level" => Intrinsic::ProofMaximumLevel,
                        _ => continue,
                    }
                }
                SideTableSymbolKind::BuiltinType | SideTableSymbolKind::FixedCore => match name {
                    "Type" => Intrinsic::TypeWitness,
                    "Int" => Intrinsic::MathematicalInteger,
                    "f32" => Intrinsic::Binary32,
                    "f64" => Intrinsic::Binary64,
                    "Strict" => Intrinsic::Strict,
                    "Level" => Intrinsic::UniverseLevel,
                    "Squash" | "Box" | "Prop" | "Proposition" | "Truth" => Intrinsic::Proposition,
                    "Identity" => Intrinsic::Identity,
                    "Atomic" => Intrinsic::Atomic,
                    "bool" => Intrinsic::Boolean,
                    "u" => Intrinsic::Unsigned,
                    "i" => Intrinsic::Signed,
                    _ => continue,
                },
                SideTableSymbolKind::BuiltinFunction | SideTableSymbolKind::Machine
                    if record.kind == SideTableSymbolKind::BuiltinFunction
                        || self.is_toolchain_source(record.source_id()) =>
                {
                    match name {
                        "code_layout" => Intrinsic::CodeLayout,
                        "Identity" => Intrinsic::Identity,
                        "ensures" | "requires" | "holds" => Intrinsic::Predicate,
                        "old" => Intrinsic::Old,
                        "separate" => Intrinsic::Snapshot,
                        "remainder" => Intrinsic::Remainder,
                        "embed" => Intrinsic::Embed,
                        "size_of" | "align_of" => Intrinsic::Extent,
                        "address_of" => Intrinsic::Address,
                        _ => continue,
                    }
                }
                SideTableSymbolKind::Root
                | SideTableSymbolKind::Module
                | SideTableSymbolKind::Machine
                | SideTableSymbolKind::State
                | SideTableSymbolKind::Data
                | SideTableSymbolKind::Trait
                | SideTableSymbolKind::Domain
                | SideTableSymbolKind::TypeAlias
                | SideTableSymbolKind::Constant
                | SideTableSymbolKind::GenericParam
                | SideTableSymbolKind::Parameter
                | SideTableSymbolKind::Local
                | SideTableSymbolKind::Variant
                | SideTableSymbolKind::Field
                | SideTableSymbolKind::LifetimeParam
                | SideTableSymbolKind::BlockScope
                | SideTableSymbolKind::PatternBinding
                | SideTableSymbolKind::MathematicalDefinition
                | SideTableSymbolKind::Proposition
                | SideTableSymbolKind::BuiltinFunction
                | SideTableSymbolKind::Conformance
                | SideTableSymbolKind::Measure
                | SideTableSymbolKind::GenericConstParam
                | SideTableSymbolKind::Namespace => continue,
            };
            resolved.intrinsics.push((symbol, intrinsic));
        }
        resolved.intrinsics.sort_unstable_by_key(|row| row.0.raw());
    }

    #[inline]
    pub(crate) fn record(&self, symbol: SymbolId) -> Option<&SymbolRecord> {
        self.record_by_slot(symbol.zero_based_index())
    }

    #[inline]
    pub(crate) fn record_mut(&mut self, symbol: SymbolId) -> Option<&mut SymbolRecord> {
        self.record_mut_by_slot(symbol.zero_based_index())
    }

    /// A generated state owns parameters and locals but introduces no lexical
    /// name. Zero keeps its scope out of the parent-name index.
    pub(in crate::side_table) fn state_scope(
        &mut self,
        syntax: &SyntaxTrees,
        machine: SymbolId,
        name: &Identifier,
        source: SourceId,
    ) -> SymbolId {
        let name_id = if name.is_source_backed() {
            let name_id = self.intern_identifier(syntax, name);
            if let Some(scope) = self.find_direct_child_by_name_and_kind(
                machine,
                name_id,
                SideTableSymbolKind::State,
            ) {
                return scope;
            }
            name_id
        } else {
            0
        };
        self.insert_symbol(
            SideTableSymbolKind::State,
            Some(machine),
            name_id,
            source,
            false,
            None,
        )
    }

    pub(crate) fn intern_identifier(
        &mut self,
        syntax: &SyntaxTrees,
        identifier: &Identifier,
    ) -> u32 {
        self.names.intern(identifier.as_str(syntax))
    }

    pub(crate) fn mark_toolchain_source(&mut self, source_id: SourceId) {
        if let Err(position) = self
            .local
            .toolchain_sources
            .binary_search_by_key(&source_id.0, |existing| existing.0)
        {
            self.local.toolchain_sources.insert(position, source_id);
        }
    }

    pub(crate) fn is_toolchain_source(&self, source_id: SourceId) -> bool {
        if let Some(prefix) = &self.installed
            && prefix
                .toolchain_sources
                .binary_search_by_key(&source_id.0, |existing| existing.0)
                .is_ok()
        {
            return true;
        }
        self.local
            .toolchain_sources
            .binary_search_by_key(&source_id.0, |existing| existing.0)
            .is_ok()
    }

    #[inline]
    pub(crate) fn has_build_members(&self) -> bool {
        !self.local.build_members.is_empty()
            || self
                .installed
                .as_ref()
                .is_some_and(|prefix| !prefix.build_members.is_empty())
    }

    #[inline]
    pub(crate) fn find_build_member(
        &self,
        selected: SymbolId,
    ) -> Option<symbol_resolved_trees::side_table::BuildCall> {
        if let Some(operation) = self
            .local
            .build_members
            .iter()
            .find_map(|&(symbol, operation)| (symbol == selected).then_some(operation))
        {
            return Some(operation);
        }
        self.installed.as_ref().and_then(|prefix| {
            prefix
                .build_members
                .iter()
                .find_map(|&(symbol, operation)| (symbol == selected).then_some(operation))
        })
    }

    #[inline]
    pub(crate) fn find_build_member_for_owner(
        &self,
        owner: SymbolId,
        name: u32,
    ) -> Option<symbol_resolved_trees::side_table::BuildCall> {
        let lookup = |entries: &[(SymbolId, symbol_resolved_trees::side_table::BuildCall)]| {
            entries.iter().find_map(|&(member, operation)| {
                let declaration = self.record(member)?;
                (declaration.parent() == Some(owner) && declaration.name_id == name)
                    .then_some(operation)
            })
        };
        lookup(&self.local.build_members).or_else(|| {
            self.installed
                .as_ref()
                .and_then(|prefix| lookup(&prefix.build_members))
        })
    }

    #[inline]
    pub(crate) fn has_build_reflection_modules(&self) -> bool {
        !self.local.build_reflection_modules.is_empty()
            || self
                .installed
                .as_ref()
                .is_some_and(|prefix| !prefix.build_reflection_modules.is_empty())
    }

    #[inline]
    pub(crate) fn is_build_reflection_module(&self, module: SymbolId) -> bool {
        self.local.build_reflection_modules.contains(&module)
            || self
                .installed
                .as_ref()
                .is_some_and(|prefix| prefix.build_reflection_modules.contains(&module))
    }

    #[inline]
    pub(crate) fn has_cpu_feature_modules(&self) -> bool {
        !self.local.cpu_feature_modules.is_empty()
            || self
                .installed
                .as_ref()
                .is_some_and(|prefix| !prefix.cpu_feature_modules.is_empty())
    }

    #[inline]
    pub(crate) fn cpu_feature_module_for(
        &self,
        module: SymbolId,
    ) -> Option<language_core::bundled_files::BundledFile> {
        if let Some(&(_, hardware)) = self
            .local
            .cpu_feature_modules
            .iter()
            .find(|(registered, _)| *registered == module)
        {
            return Some(hardware);
        }
        self.installed.as_ref().and_then(|prefix| {
            prefix
                .cpu_feature_modules
                .iter()
                .find(|(registered, _)| *registered == module)
                .map(|&(_, hardware)| hardware)
        })
    }

    #[inline]
    pub(crate) fn is_layout_module(&self, module: SymbolId) -> bool {
        self.local.layout_modules.contains(&module)
            || self
                .installed
                .as_ref()
                .is_some_and(|prefix| prefix.layout_modules.contains(&module))
    }

    #[inline]
    pub(crate) fn is_proof_foundation_module(&self, module: SymbolId) -> bool {
        self.local.proof_foundation_modules.contains(&module)
            || self
                .installed
                .as_ref()
                .is_some_and(|prefix| prefix.proof_foundation_modules.contains(&module))
    }

    pub(crate) fn insert_build_member(
        &mut self,
        owner: SymbolId,
        name_id: u32,
        source: SourceId,
        name: &str,
    ) {
        let member = self.insert_symbol(
            SideTableSymbolKind::FixedCore,
            Some(owner),
            name_id,
            source,
            true,
            None,
        );
        if let Some(operation) = symbol_resolved_trees::side_table::BuildCall::from_member(name) {
            self.local.build_members.push((member, operation));
        }
    }

    pub(crate) fn set_build_prelude_module(&mut self, module_scope: SymbolId) {
        self.build_prelude_module = Some(module_scope);
    }

    pub(crate) fn build_prelude_module(&self) -> Option<SymbolId> {
        self.build_prelude_module
    }

    pub(in crate::side_table) fn build_namespace_source(&self, name: u32) -> Option<SourceId> {
        if let Some(source) = self
            .local
            .build_prelude_namespaces
            .iter()
            .find_map(|&(namespace, source)| (namespace == name).then_some(source))
        {
            return Some(source);
        }
        self.installed.as_ref().and_then(|prefix| {
            prefix
                .build_prelude_namespaces
                .iter()
                .find_map(|&(namespace, source)| (namespace == name).then_some(source))
        })
    }

    pub(crate) fn mark_build_scope_source(&mut self, source_id: SourceId) {
        if let Err(position) = self
            .local
            .build_scope_sources
            .binary_search_by_key(&source_id.0, |existing| existing.0)
        {
            self.local.build_scope_sources.insert(position, source_id);
        }
    }

    #[inline]
    pub(crate) fn has_build_scope_sources(&self) -> bool {
        !self.local.build_scope_sources.is_empty()
            || self
                .installed
                .as_ref()
                .is_some_and(|prefix| !prefix.build_scope_sources.is_empty())
    }

    pub(crate) fn is_build_scope_source(&self, source_id: SourceId) -> bool {
        if !self.local.build_scope_sources.is_empty()
            && self
                .local
                .build_scope_sources
                .binary_search_by_key(&source_id.0, |existing| existing.0)
                .is_ok()
        {
            return true;
        }
        self.installed.as_ref().is_some_and(|prefix| {
            !prefix.build_scope_sources.is_empty()
                && prefix
                    .build_scope_sources
                    .binary_search_by_key(&source_id.0, |existing| existing.0)
                    .is_ok()
        })
    }

    pub(crate) fn set_core_nat_module(&mut self, module_scope: SymbolId) {
        self.core_nat_module = Some(module_scope);
    }

    /// Both columns are nonempty. Modules arrive sorted and unique within each package.
    pub(crate) fn add_build_package_product_groups<Sources, Modules>(
        &mut self,
        groups: impl IntoIterator<Item = (Sources, Modules)>,
    ) where
        Sources: ExactSizeIterator<Item = SourceId>,
        Modules: ExactSizeIterator<Item = SymbolId>,
    {
        let mut added = false;
        for (build_sources, product_modules) in groups {
            debug_assert!(build_sources.len() > 0 && product_modules.len() > 0);
            let group_index = u32::try_from(self.local.product_module_group_ranges.len())
                .expect("product module group count fits in u32");
            let start = u32::try_from(self.local.product_module_group_items.len())
                .expect("product module group items fit in u32");
            self.local
                .product_module_group_items
                .extend(product_modules);
            let end = u32::try_from(self.local.product_module_group_items.len())
                .expect("product module group items fit in u32");
            self.local.product_module_group_ranges.push((start, end));
            self.local
                .build_package_product_groups
                .reserve(build_sources.len());
            for build_source_id in build_sources {
                self.local
                    .build_package_product_groups
                    .push((build_source_id, group_index));
            }
            added = true;
        }
        if added {
            self.local
                .build_package_product_groups
                .sort_unstable_by_key(|&(source_id, group_index)| (source_id.0, group_index));
            self.local.build_package_product_groups.dedup();
        }
    }

    pub(crate) fn add_core_service_module(&mut self, module_scope: SymbolId) {
        if !self.local.core_service_modules.contains(&module_scope) {
            self.local.core_service_modules.push(module_scope);
        }
    }

    pub(crate) fn lookup_core_service_in_reaches(&self, name: &str) -> Option<SymbolId> {
        let name_id = self.names.lookup(name)?;
        if let Some(prefix) = &self.installed {
            for &module_scope in &prefix.core_service_modules {
                if let Some(found) =
                    self.find_public_direct_child_in_namespace(module_scope, name_id, NS_TYPE)
                {
                    return Some(found);
                }
            }
        }
        for &module_scope in &self.local.core_service_modules {
            if let Some(found) =
                self.find_public_direct_child_in_namespace(module_scope, name_id, NS_TYPE)
            {
                return Some(found);
            }
        }
        None
    }
}
