//! Fail-closed structural, identity, type, secrecy, borrow, SIMD, reach,
//! crash, and termination-ranking validation for external Chi modules.

use crate::environment::{
    HostMachineDecl, HostNominalDecl, HostType, HostTypeId, ReceivingEnvironment,
};
use crate::error::{ChiAdmissionError, ChiAdmissionRule};
use chi::internal_seal::{ChiAdmissionSeal, seal_admitted_chi};
use chi::{
    AdmittedChi, AdmittedImports, ChiAdmissionProvenance, ChiBinaryOp, ChiBorrowMode,
    ChiCallTarget, ChiExprId, ChiExprKind, ChiMachine, ChiModuleView, ChiMultiplicity,
    ChiNominalKind, ChiOrigin, ChiOverflowPolicy, ChiParameter, ChiPattern, ChiPropId, ChiPropKind,
    ChiRanking, ChiScalarType, ChiSecrecy, ChiSimdOp, ChiStmtId, ChiStmtKind, ChiStrId, ChiTermId,
    ChiTermKind, ChiType, ChiTypeId, ChiUnaryOp, ResolvedHostMachineId, ResolvedHostNominalId,
};

const MAX_LOCALS_PER_MACHINE: usize = 65_536;

/// Dense index into `CanonTypeArena`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
struct CanonTypeId(u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CanonicalType {
    Unit,
    Scalar {
        scalar: ChiScalarType,
        secrecy: ChiSecrecy,
        policy: ChiOverflowPolicy,
    },
    FixedArray {
        element: CanonTypeId,
        length: u64,
    },
    SharedSlice {
        element: CanonTypeId,
    },
    MutableSlice {
        element: CanonTypeId,
    },
    SharedRef {
        target: CanonTypeId,
    },
    MutableRef {
        target: CanonTypeId,
    },
    LocalNominal {
        decl_index: u32,
    },
    HostNominal {
        host_id: ResolvedHostNominalId,
    },
    PackedVector {
        element: ChiScalarType,
        lanes: u16,
        secrecy: ChiSecrecy,
    },
}

struct CanonTypeArena {
    types: Vec<CanonicalType>,
}

impl CanonTypeArena {
    fn new() -> Self {
        Self { types: Vec::new() }
    }

    fn intern(&mut self, value: CanonicalType) -> CanonTypeId {
        if let Some(position) = self.types.iter().position(|entry| *entry == value) {
            return CanonTypeId(position as u32);
        }
        let id = CanonTypeId(self.types.len() as u32);
        self.types.push(value);
        id
    }

    #[inline]
    fn get(&self, id: CanonTypeId) -> CanonicalType {
        self.types[id.0 as usize]
    }
}

#[derive(Debug, Clone, Copy)]
struct LocalSlotState {
    declared: bool,
    slot_type: CanonTypeId,
    mutable: bool,
    moved: bool,
}

impl Default for LocalSlotState {
    fn default() -> Self {
        Self {
            declared: false,
            slot_type: CanonTypeId(0),
            mutable: false,
            moved: false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ContractScope {
    Precondition,
    Postcondition,
    Ranking,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ContractTermType {
    Integer,
    Typed(CanonTypeId),
}

pub(crate) fn run_admission(
    view: ChiModuleView<'_>,
    environment: &ReceivingEnvironment,
) -> Result<AdmittedChi, ChiAdmissionError> {
    let mut validator = AdmissionValidator::new(view, environment);
    validator.validate_all()?;
    let resolved_imports = AdmittedImports {
        resolved_nominals: validator.resolved_nominals,
        resolved_machines: validator.resolved_machines,
        environment_fingerprint: environment.fingerprint(),
    };
    let sealed_module = view.to_owned_module();
    let seal = ChiAdmissionSeal::mint_for_compiler_boundary();
    Ok(seal_admitted_chi(
        seal,
        sealed_module,
        ChiAdmissionProvenance::ExternalAdmission,
        resolved_imports,
    ))
}

struct AdmissionValidator<'a> {
    view: ChiModuleView<'a>,
    environment: &'a ReceivingEnvironment,
    arena: CanonTypeArena,
    host_type_to_canon: Vec<Option<CanonTypeId>>,
    chi_type_to_canon: Vec<Option<CanonTypeId>>,
    resolved_nominals: Vec<ResolvedHostNominalId>,
    resolved_machines: Vec<ResolvedHostMachineId>,
    /// Flat call graph edges for local/nested machines: `call_edges[machine_idx]` -> callee indices
    /// stored via flat `(caller, callee)` pairs to avoid nested `Vec<Vec<_>>`.
    call_edges: Vec<(u32, u32)>,
}

impl<'a> AdmissionValidator<'a> {
    fn new(view: ChiModuleView<'a>, environment: &'a ReceivingEnvironment) -> Self {
        Self {
            view,
            environment,
            arena: CanonTypeArena::new(),
            host_type_to_canon: vec![None; environment.types.len()],
            chi_type_to_canon: vec![None; view.types.len()],
            resolved_nominals: vec![ResolvedHostNominalId(0); view.imported_nominals.len()],
            resolved_machines: vec![ResolvedHostMachineId(0); view.imported_machines.len()],
            call_edges: Vec::new(),
        }
    }

    fn validate_all(&mut self) -> Result<(), ChiAdmissionError> {
        self.validate_string_pool_and_parallel_tables()?;
        self.validate_and_lower_host_types()?;
        self.validate_local_nominals_structure()?;
        self.validate_types_and_acyclicity()?;
        self.resolve_imported_nominals_and_lower_chi_types()?;
        self.resolve_imported_machines()?;
        self.validate_dag_acyclicity()?;
        self.validate_machines_headers_and_nesting()?;
        for machine_index in 0..self.view.machines.len() {
            self.validate_machine_contracts_and_body(machine_index as u32)?;
        }
        self.validate_recursion_rankings()?;
        Ok(())
    }

    // -------------------------------------------------------------------------
    // 1. String pool, origins, and structural lengths
    // -------------------------------------------------------------------------

    fn validate_string_pool_and_parallel_tables(&self) -> Result<(), ChiAdmissionError> {
        if !self.view.strings.validate() {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::MalformedStringPool,
                ChiOrigin::None,
                0,
            ));
        }
        if self.view.term_origins.len() != self.view.terms.len()
            || self.view.prop_origins.len() != self.view.props.len()
            || self.view.expr_origins.len() != self.view.exprs.len()
            || self.view.stmt_origins.len() != self.view.stmts.len()
        {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::ParallelOriginLengthMismatch,
                ChiOrigin::None,
                0,
            ));
        }
        if let Some(entry_index) = self.view.entry_machine
            && (entry_index as usize) >= self.view.machines.len()
        {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::InvalidEntryMachine,
                ChiOrigin::None,
                entry_index,
            ));
        }
        for (slot, &origin) in self.view.term_origins.iter().enumerate() {
            self.check_origin(origin, slot as u32)?;
        }
        for (slot, &origin) in self.view.prop_origins.iter().enumerate() {
            self.check_origin(origin, slot as u32)?;
        }
        for (slot, &origin) in self.view.expr_origins.iter().enumerate() {
            self.check_origin(origin, slot as u32)?;
        }
        for (slot, &origin) in self.view.stmt_origins.iter().enumerate() {
            self.check_origin(origin, slot as u32)?;
        }
        Ok(())
    }

    fn check_origin(&self, origin: ChiOrigin, subject: u32) -> Result<(), ChiAdmissionError> {
        match origin {
            ChiOrigin::None | ChiOrigin::SourceSpan { .. } => Ok(()),
            ChiOrigin::GeneratorLocation { tag, .. } => {
                if self.view.str_text(tag).is_none() {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidStringId,
                        origin,
                        subject,
                    ));
                }
                Ok(())
            }
        }
    }

    fn require_str(
        &self,
        id: ChiStrId,
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<&'a str, ChiAdmissionError> {
        self.view.str_text(id).ok_or_else(|| {
            ChiAdmissionError::new(ChiAdmissionRule::InvalidStringId, origin, subject)
        })
    }

    fn require_non_empty_str(
        &self,
        id: ChiStrId,
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<&'a str, ChiAdmissionError> {
        let text = self.require_str(id, origin, subject)?;
        if text.is_empty() {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::EmptyDeclarationName,
                origin,
                subject,
            ));
        }
        Ok(text)
    }

    // -------------------------------------------------------------------------
    // 2. Host environment types lowering
    // -------------------------------------------------------------------------

    fn validate_and_lower_host_types(&mut self) -> Result<(), ChiAdmissionError> {
        let count = self.environment.types.len();
        let mut visit_state = vec![0u8; count];
        for slot in 0..count {
            if visit_state[slot] == 0 {
                self.lower_host_type_slot(slot, &mut visit_state)?;
            }
        }
        Ok(())
    }

    fn lower_host_type_slot(
        &mut self,
        slot: usize,
        visit_state: &mut [u8],
    ) -> Result<CanonTypeId, ChiAdmissionError> {
        if let Some(existing) = self.host_type_to_canon[slot] {
            return Ok(existing);
        }
        if visit_state[slot] == 1 {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::MalformedReceivingEnvironment,
                ChiOrigin::None,
                slot as u32,
            ));
        }
        visit_state[slot] = 1;
        let host_type = self.environment.types[slot];
        let canonical = match host_type {
            HostType::Unit => CanonicalType::Unit,
            HostType::Scalar {
                scalar,
                secrecy,
                policy,
            } => CanonicalType::Scalar {
                scalar,
                secrecy,
                policy,
            },
            HostType::FixedArray { element, length } => {
                let elem_canon = self.lower_host_type_id(element, visit_state)?;
                CanonicalType::FixedArray {
                    element: elem_canon,
                    length,
                }
            }
            HostType::SharedSlice { element } => {
                let elem_canon = self.lower_host_type_id(element, visit_state)?;
                CanonicalType::SharedSlice {
                    element: elem_canon,
                }
            }
            HostType::MutableSlice { element } => {
                let elem_canon = self.lower_host_type_id(element, visit_state)?;
                CanonicalType::MutableSlice {
                    element: elem_canon,
                }
            }
            HostType::SharedRef { target } => {
                let target_canon = self.lower_host_type_id(target, visit_state)?;
                CanonicalType::SharedRef {
                    target: target_canon,
                }
            }
            HostType::MutableRef { target } => {
                let target_canon = self.lower_host_type_id(target, visit_state)?;
                CanonicalType::MutableRef {
                    target: target_canon,
                }
            }
            HostType::HostNominal { nominal_id } => {
                if self.environment.nominal(nominal_id).is_none() {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::MalformedReceivingEnvironment,
                        ChiOrigin::None,
                        nominal_id.0,
                    ));
                }
                CanonicalType::HostNominal {
                    host_id: nominal_id,
                }
            }
            HostType::PackedVector {
                element,
                lanes,
                secrecy,
            } => {
                if !is_valid_simd_vector(element, lanes) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::MalformedReceivingEnvironment,
                        ChiOrigin::None,
                        slot as u32,
                    ));
                }
                CanonicalType::PackedVector {
                    element,
                    lanes,
                    secrecy,
                }
            }
        };
        visit_state[slot] = 2;
        let canon_id = self.arena.intern(canonical);
        self.host_type_to_canon[slot] = Some(canon_id);
        Ok(canon_id)
    }

    fn lower_host_type_id(
        &mut self,
        id: HostTypeId,
        visit_state: &mut [u8],
    ) -> Result<CanonTypeId, ChiAdmissionError> {
        let slot = id.index().ok_or_else(|| {
            ChiAdmissionError::new(
                ChiAdmissionRule::MalformedReceivingEnvironment,
                ChiOrigin::None,
                id.0,
            )
        })?;
        if slot >= self.environment.types.len() {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::MalformedReceivingEnvironment,
                ChiOrigin::None,
                id.0,
            ));
        }
        self.lower_host_type_slot(slot, visit_state)
    }

    fn canon_of_host_type(&self, id: HostTypeId) -> Result<CanonTypeId, ChiAdmissionError> {
        let slot = id.index().ok_or_else(|| {
            ChiAdmissionError::new(
                ChiAdmissionRule::MalformedReceivingEnvironment,
                ChiOrigin::None,
                id.0,
            )
        })?;
        self.host_type_to_canon
            .get(slot)
            .and_then(|entry| *entry)
            .ok_or_else(|| {
                ChiAdmissionError::new(
                    ChiAdmissionRule::MalformedReceivingEnvironment,
                    ChiOrigin::None,
                    id.0,
                )
            })
    }

    // -------------------------------------------------------------------------
    // 3. Local nominals structure & types acyclicity
    // -------------------------------------------------------------------------

    fn validate_local_nominals_structure(&self) -> Result<(), ChiAdmissionError> {
        for (decl_index, nominal) in self.view.local_nominals.iter().enumerate() {
            self.check_origin(nominal.origin, decl_index as u32)?;
            let name =
                self.require_non_empty_str(nominal.name, nominal.origin, decl_index as u32)?;
            for prior in &self.view.local_nominals[..decl_index] {
                if self.view.str_text(prior.name) == Some(name) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::DuplicateDeclarationName,
                        nominal.origin,
                        decl_index as u32,
                    ));
                }
            }
            match nominal.kind {
                ChiNominalKind::Record => {
                    if !nominal.cases.is_empty() {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::InvalidNominalBody,
                            nominal.origin,
                            decl_index as u32,
                        ));
                    }
                    let fields = nominal
                        .fields
                        .checked_slice(self.view.record_fields)
                        .ok_or_else(|| {
                            ChiAdmissionError::new(
                                ChiAdmissionRule::InvalidRange,
                                nominal.origin,
                                decl_index as u32,
                            )
                        })?;
                    for (field_pos, field) in fields.iter().enumerate() {
                        let field_name = self.require_non_empty_str(
                            field.name,
                            nominal.origin,
                            decl_index as u32,
                        )?;
                        for prior_field in &fields[..field_pos] {
                            if self.view.str_text(prior_field.name) == Some(field_name) {
                                return Err(ChiAdmissionError::new(
                                    ChiAdmissionRule::DuplicateFieldOrCaseName,
                                    nominal.origin,
                                    decl_index as u32,
                                ));
                            }
                        }
                        self.check_type_id(field.field_type, nominal.origin, decl_index as u32)?;
                    }
                }
                ChiNominalKind::Sum => {
                    if !nominal.fields.is_empty() {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::InvalidNominalBody,
                            nominal.origin,
                            decl_index as u32,
                        ));
                    }
                    let cases = nominal
                        .cases
                        .checked_slice(self.view.sum_cases)
                        .ok_or_else(|| {
                            ChiAdmissionError::new(
                                ChiAdmissionRule::InvalidRange,
                                nominal.origin,
                                decl_index as u32,
                            )
                        })?;
                    if cases.is_empty() {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::InvalidNominalBody,
                            nominal.origin,
                            decl_index as u32,
                        ));
                    }
                    for (case_pos, sum_case) in cases.iter().enumerate() {
                        let case_name = self.require_non_empty_str(
                            sum_case.name,
                            nominal.origin,
                            decl_index as u32,
                        )?;
                        for prior_case in &cases[..case_pos] {
                            if self.view.str_text(prior_case.name) == Some(case_name) {
                                return Err(ChiAdmissionError::new(
                                    ChiAdmissionRule::DuplicateFieldOrCaseName,
                                    nominal.origin,
                                    decl_index as u32,
                                ));
                            }
                        }
                        if let Some(payload_ty) = sum_case.payload_type {
                            self.check_type_id(payload_ty, nominal.origin, decl_index as u32)?;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn check_type_id(
        &self,
        id: ChiTypeId,
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<usize, ChiAdmissionError> {
        let slot = id.index().ok_or_else(|| {
            ChiAdmissionError::new(ChiAdmissionRule::InvalidTypeId, origin, subject)
        })?;
        if slot >= self.view.types.len() {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::InvalidTypeId,
                origin,
                subject,
            ));
        }
        Ok(slot)
    }

    fn validate_types_and_acyclicity(&self) -> Result<(), ChiAdmissionError> {
        for (import_index, imported) in self.view.imported_nominals.iter().enumerate() {
            self.check_origin(imported.origin, import_index as u32)?;
            self.require_str(imported.package_name, imported.origin, import_index as u32)?;
            self.require_str(imported.module_path, imported.origin, import_index as u32)?;
            self.require_non_empty_str(
                imported.declaration_name,
                imported.origin,
                import_index as u32,
            )?;
            let args = imported
                .type_args
                .checked_slice(self.view.type_arg_ids)
                .ok_or_else(|| {
                    ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidRange,
                        imported.origin,
                        import_index as u32,
                    )
                })?;
            for &arg_type in args {
                self.check_type_id(arg_type, imported.origin, import_index as u32)?;
            }
        }

        let mut visit_state = vec![0u8; self.view.types.len()];
        for slot in 0..self.view.types.len() {
            if visit_state[slot] == 0 {
                self.dfs_type_acyclic(slot, &mut visit_state)?;
            }
        }
        Ok(())
    }

    fn dfs_type_acyclic(
        &self,
        slot: usize,
        visit_state: &mut [u8],
    ) -> Result<(), ChiAdmissionError> {
        if visit_state[slot] == 2 {
            return Ok(());
        }
        if visit_state[slot] == 1 {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::CyclicType,
                ChiOrigin::None,
                (slot + 1) as u32,
            ));
        }
        visit_state[slot] = 1;
        let chi_type = self.view.types[slot];
        match chi_type {
            ChiType::Unit | ChiType::Scalar { .. } => {}
            ChiType::FixedArray { element, .. }
            | ChiType::SharedSlice { element }
            | ChiType::MutableSlice { element } => {
                let elem_slot = self.check_type_id(element, ChiOrigin::None, (slot + 1) as u32)?;
                self.dfs_type_acyclic(elem_slot, visit_state)?;
            }
            ChiType::SharedRef { target } | ChiType::MutableRef { target } => {
                let target_slot = self.check_type_id(target, ChiOrigin::None, (slot + 1) as u32)?;
                self.dfs_type_acyclic(target_slot, visit_state)?;
            }
            ChiType::LocalNominal { decl_index } => {
                let nominal = self
                    .view
                    .local_nominals
                    .get(decl_index as usize)
                    .ok_or_else(|| {
                        ChiAdmissionError::new(
                            ChiAdmissionRule::InvalidLocalNominalIndex,
                            ChiOrigin::None,
                            decl_index,
                        )
                    })?;
                match nominal.kind {
                    ChiNominalKind::Record => {
                        let fields = nominal
                            .fields
                            .checked_slice(self.view.record_fields)
                            .ok_or_else(|| {
                                ChiAdmissionError::new(
                                    ChiAdmissionRule::InvalidRange,
                                    nominal.origin,
                                    decl_index,
                                )
                            })?;
                        for field in fields {
                            let field_slot =
                                self.check_type_id(field.field_type, nominal.origin, decl_index)?;
                            self.dfs_type_acyclic(field_slot, visit_state)?;
                        }
                    }
                    ChiNominalKind::Sum => {
                        let cases = nominal
                            .cases
                            .checked_slice(self.view.sum_cases)
                            .ok_or_else(|| {
                                ChiAdmissionError::new(
                                    ChiAdmissionRule::InvalidRange,
                                    nominal.origin,
                                    decl_index,
                                )
                            })?;
                        for sum_case in cases {
                            if let Some(payload_ty) = sum_case.payload_type {
                                let payload_slot =
                                    self.check_type_id(payload_ty, nominal.origin, decl_index)?;
                                self.dfs_type_acyclic(payload_slot, visit_state)?;
                            }
                        }
                    }
                }
            }
            ChiType::ImportedNominal { import_index } => {
                let imported = self
                    .view
                    .imported_nominals
                    .get(import_index as usize)
                    .ok_or_else(|| {
                        ChiAdmissionError::new(
                            ChiAdmissionRule::InvalidImportedNominalIndex,
                            ChiOrigin::None,
                            import_index,
                        )
                    })?;
                let args = imported
                    .type_args
                    .checked_slice(self.view.type_arg_ids)
                    .ok_or_else(|| {
                        ChiAdmissionError::new(
                            ChiAdmissionRule::InvalidRange,
                            imported.origin,
                            import_index,
                        )
                    })?;
                for &arg_ty in args {
                    let arg_slot = self.check_type_id(arg_ty, imported.origin, import_index)?;
                    self.dfs_type_acyclic(arg_slot, visit_state)?;
                }
            }
            ChiType::PackedVector { element, lanes, .. } => {
                if !is_valid_simd_vector(element, lanes) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdVectorType,
                        ChiOrigin::None,
                        (slot + 1) as u32,
                    ));
                }
            }
        }
        visit_state[slot] = 2;
        Ok(())
    }

    // -------------------------------------------------------------------------
    // 4. Resolve imported nominals & lower all ChiTypes into CanonTypeArena
    // -------------------------------------------------------------------------

    fn resolve_imported_nominals_and_lower_chi_types(&mut self) -> Result<(), ChiAdmissionError> {
        let mut import_resolved = vec![false; self.view.imported_nominals.len()];
        for import_index in 0..self.view.imported_nominals.len() {
            if !import_resolved[import_index] {
                self.resolve_one_imported_nominal(import_index, &mut import_resolved)?;
            }
        }
        for slot in 0..self.view.types.len() {
            self.lower_chi_type_slot(slot, &mut import_resolved)?;
        }
        Ok(())
    }

    fn resolve_one_imported_nominal(
        &mut self,
        import_index: usize,
        import_resolved: &mut [bool],
    ) -> Result<ResolvedHostNominalId, ChiAdmissionError> {
        if import_resolved[import_index] {
            return Ok(self.resolved_nominals[import_index]);
        }
        let imported = self.view.imported_nominals[import_index];
        let pkg_name =
            self.require_str(imported.package_name, imported.origin, import_index as u32)?;
        let mod_path =
            self.require_str(imported.module_path, imported.origin, import_index as u32)?;
        let decl_name = self.require_non_empty_str(
            imported.declaration_name,
            imported.origin,
            import_index as u32,
        )?;
        let raw_args = imported
            .type_args
            .checked_slice(self.view.type_arg_ids)
            .ok_or_else(|| {
                ChiAdmissionError::new(
                    ChiAdmissionRule::InvalidRange,
                    imported.origin,
                    import_index as u32,
                )
            })?;
        let mut resolved_args = Vec::with_capacity(raw_args.len());
        for &arg_id in raw_args {
            let arg_slot = self.check_type_id(arg_id, imported.origin, import_index as u32)?;
            resolved_args.push(self.lower_chi_type_slot(arg_slot, import_resolved)?);
        }

        let mut matched: Option<&HostNominalDecl> = None;
        for candidate in &self.environment.nominals {
            if self.environment.str_text(candidate.package_name) != Some(pkg_name)
                || self.environment.str_text(candidate.module_path) != Some(mod_path)
                || self.environment.str_text(candidate.declaration_name) != Some(decl_name)
            {
                continue;
            }
            let cand_args = candidate
                .type_args
                .checked_slice(&self.environment.type_arg_ids)
                .ok_or_else(|| {
                    ChiAdmissionError::new(
                        ChiAdmissionRule::MalformedReceivingEnvironment,
                        imported.origin,
                        import_index as u32,
                    )
                })?;
            if cand_args.len() != resolved_args.len() {
                continue;
            }
            let mut args_equal = true;
            for (cand_arg, &req_arg) in cand_args.iter().zip(resolved_args.iter()) {
                if self.canon_of_host_type(*cand_arg)? != req_arg {
                    args_equal = false;
                    break;
                }
            }
            if !args_equal {
                continue;
            }
            if matched.is_some() {
                return Err(ChiAdmissionError::new(
                    ChiAdmissionRule::AmbiguousHostNominal,
                    imported.origin,
                    import_index as u32,
                ));
            }
            matched = Some(candidate);
        }

        let resolved = matched.ok_or_else(|| {
            ChiAdmissionError::new(
                ChiAdmissionRule::MissingHostNominal,
                imported.origin,
                import_index as u32,
            )
        })?;
        if resolved.is_stale {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::StaleHostNominal,
                imported.origin,
                import_index as u32,
            ));
        }
        if !resolved.is_visible {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::InaccessibleHostNominal,
                imported.origin,
                import_index as u32,
            ));
        }
        let host_id = resolved.id;
        self.resolved_nominals[import_index] = host_id;
        import_resolved[import_index] = true;
        Ok(host_id)
    }

    fn lower_chi_type_slot(
        &mut self,
        slot: usize,
        import_resolved: &mut [bool],
    ) -> Result<CanonTypeId, ChiAdmissionError> {
        if let Some(existing) = self.chi_type_to_canon[slot] {
            return Ok(existing);
        }
        let chi_type = self.view.types[slot];
        let canonical = match chi_type {
            ChiType::Unit => CanonicalType::Unit,
            ChiType::Scalar {
                scalar,
                secrecy,
                policy,
            } => CanonicalType::Scalar {
                scalar,
                secrecy,
                policy,
            },
            ChiType::FixedArray { element, length } => {
                let elem_slot = element.index().expect("validated ChiTypeId");
                let elem_canon = self.lower_chi_type_slot(elem_slot, import_resolved)?;
                CanonicalType::FixedArray {
                    element: elem_canon,
                    length,
                }
            }
            ChiType::SharedSlice { element } => {
                let elem_slot = element.index().expect("validated ChiTypeId");
                let elem_canon = self.lower_chi_type_slot(elem_slot, import_resolved)?;
                CanonicalType::SharedSlice {
                    element: elem_canon,
                }
            }
            ChiType::MutableSlice { element } => {
                let elem_slot = element.index().expect("validated ChiTypeId");
                let elem_canon = self.lower_chi_type_slot(elem_slot, import_resolved)?;
                CanonicalType::MutableSlice {
                    element: elem_canon,
                }
            }
            ChiType::SharedRef { target } => {
                let target_slot = target.index().expect("validated ChiTypeId");
                let target_canon = self.lower_chi_type_slot(target_slot, import_resolved)?;
                CanonicalType::SharedRef {
                    target: target_canon,
                }
            }
            ChiType::MutableRef { target } => {
                let target_slot = target.index().expect("validated ChiTypeId");
                let target_canon = self.lower_chi_type_slot(target_slot, import_resolved)?;
                CanonicalType::MutableRef {
                    target: target_canon,
                }
            }
            ChiType::LocalNominal { decl_index } => CanonicalType::LocalNominal { decl_index },
            ChiType::ImportedNominal { import_index } => {
                let host_id =
                    self.resolve_one_imported_nominal(import_index as usize, import_resolved)?;
                CanonicalType::HostNominal { host_id }
            }
            ChiType::PackedVector {
                element,
                lanes,
                secrecy,
            } => CanonicalType::PackedVector {
                element,
                lanes,
                secrecy,
            },
        };
        let canon_id = self.arena.intern(canonical);
        self.chi_type_to_canon[slot] = Some(canon_id);
        Ok(canon_id)
    }

    fn canon_of_chi_type(
        &self,
        id: ChiTypeId,
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<CanonTypeId, ChiAdmissionError> {
        let slot = self.check_type_id(id, origin, subject)?;
        self.chi_type_to_canon[slot]
            .ok_or_else(|| ChiAdmissionError::new(ChiAdmissionRule::InvalidTypeId, origin, subject))
    }

    // -------------------------------------------------------------------------
    // 5. Resolve imported machines & requirement slots
    // -------------------------------------------------------------------------

    fn resolve_imported_machines(&mut self) -> Result<(), ChiAdmissionError> {
        for (import_index, imported) in self.view.imported_machines.iter().enumerate() {
            self.check_origin(imported.origin, import_index as u32)?;
            let pkg_name =
                self.require_str(imported.package_name, imported.origin, import_index as u32)?;
            let mod_path =
                self.require_str(imported.module_path, imported.origin, import_index as u32)?;
            let decl_name = self.require_non_empty_str(
                imported.declaration_name,
                imported.origin,
                import_index as u32,
            )?;

            let params = imported
                .parameters
                .checked_slice(self.view.parameters)
                .ok_or_else(|| {
                    ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidRange,
                        imported.origin,
                        import_index as u32,
                    )
                })?;
            for (param_pos, param) in params.iter().enumerate() {
                let param_name =
                    self.require_non_empty_str(param.name, imported.origin, import_index as u32)?;
                for prior in &params[..param_pos] {
                    if self.view.str_text(prior.name) == Some(param_name) {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::DuplicateDeclarationName,
                            imported.origin,
                            import_index as u32,
                        ));
                    }
                }
                self.canon_of_chi_type(param.param_type, imported.origin, import_index as u32)?;
            }
            let import_ret_canon =
                self.canon_of_chi_type(imported.return_type, imported.origin, import_index as u32)?;
            let declared_reaches = imported
                .declared_reaches
                .checked_slice(self.view.reach_names)
                .ok_or_else(|| {
                    ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidRange,
                        imported.origin,
                        import_index as u32,
                    )
                })?;
            for &reach_id in declared_reaches {
                self.require_non_empty_str(reach_id, imported.origin, import_index as u32)?;
            }

            let mut matched: Option<&HostMachineDecl> = None;
            for candidate in &self.environment.machines {
                if self.environment.str_text(candidate.package_name) == Some(pkg_name)
                    && self.environment.str_text(candidate.module_path) == Some(mod_path)
                    && self.environment.str_text(candidate.declaration_name) == Some(decl_name)
                {
                    if matched.is_some() {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::AmbiguousHostMachine,
                            imported.origin,
                            import_index as u32,
                        ));
                    }
                    matched = Some(candidate);
                }
            }
            let host = matched.ok_or_else(|| {
                ChiAdmissionError::new(
                    ChiAdmissionRule::MissingHostMachine,
                    imported.origin,
                    import_index as u32,
                )
            })?;
            if !host.is_visible {
                return Err(ChiAdmissionError::new(
                    ChiAdmissionRule::InaccessibleHostMachine,
                    imported.origin,
                    import_index as u32,
                ));
            }
            if imported.is_requirement_slot != host.is_requirement_slot {
                return Err(ChiAdmissionError::new(
                    ChiAdmissionRule::HostMachineKindMismatch,
                    imported.origin,
                    import_index as u32,
                ));
            }
            if imported.is_requirement_slot && !host.is_build_admitted {
                return Err(ChiAdmissionError::new(
                    ChiAdmissionRule::UnadmittedRequirementSlot,
                    imported.origin,
                    import_index as u32,
                ));
            }

            let host_params = host
                .parameters
                .checked_slice(&self.environment.parameters)
                .ok_or_else(|| {
                    ChiAdmissionError::new(
                        ChiAdmissionRule::MalformedReceivingEnvironment,
                        imported.origin,
                        import_index as u32,
                    )
                })?;
            if host_params.len() != params.len() {
                return Err(ChiAdmissionError::new(
                    ChiAdmissionRule::HostSignatureMismatch,
                    imported.origin,
                    import_index as u32,
                ));
            }
            for (imp_param, host_param) in params.iter().zip(host_params.iter()) {
                let imp_ty = self.canon_of_chi_type(
                    imp_param.param_type,
                    imported.origin,
                    import_index as u32,
                )?;
                let host_ty = self.canon_of_host_type(host_param.param_type)?;
                if imp_ty != host_ty || imp_param.borrow_mode != host_param.borrow_mode {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::HostSignatureMismatch,
                        imported.origin,
                        import_index as u32,
                    ));
                }
            }
            if import_ret_canon != self.canon_of_host_type(host.return_type)? {
                return Err(ChiAdmissionError::new(
                    ChiAdmissionRule::HostSignatureMismatch,
                    imported.origin,
                    import_index as u32,
                ));
            }

            // Every effect reach of the host machine must be declared on the import
            // (an import cannot conceal host effects), and every reach must be admitted.
            let host_reaches = host
                .reaches
                .checked_slice(&self.environment.reach_names)
                .ok_or_else(|| {
                    ChiAdmissionError::new(
                        ChiAdmissionRule::MalformedReceivingEnvironment,
                        imported.origin,
                        import_index as u32,
                    )
                })?;
            for &host_reach_id in host_reaches {
                let host_reach_text =
                    self.environment.str_text(host_reach_id).ok_or_else(|| {
                        ChiAdmissionError::new(
                            ChiAdmissionRule::MalformedReceivingEnvironment,
                            imported.origin,
                            import_index as u32,
                        )
                    })?;
                if !self.environment.is_service_admitted(host_reach_text) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::UnapprovedReach,
                        imported.origin,
                        import_index as u32,
                    ));
                }
                let declared = declared_reaches
                    .iter()
                    .any(|&imp_reach_id| self.view.str_text(imp_reach_id) == Some(host_reach_text));
                if !declared {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::HostSignatureMismatch,
                        imported.origin,
                        import_index as u32,
                    ));
                }
            }
            for &imp_reach_id in declared_reaches {
                let reach_text =
                    self.require_non_empty_str(imp_reach_id, imported.origin, import_index as u32)?;
                if !self.environment.is_service_admitted(reach_text) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::UnapprovedReach,
                        imported.origin,
                        import_index as u32,
                    ));
                }
            }

            self.resolved_machines[import_index] = host.id;
        }
        Ok(())
    }

    // -------------------------------------------------------------------------
    // 6. Strict DAG acyclicity across terms, props, exprs, stmts
    // -------------------------------------------------------------------------

    fn validate_dag_acyclicity(&self) -> Result<(), ChiAdmissionError> {
        // Terms
        let mut term_state = vec![0u8; self.view.terms.len()];
        for slot in 0..self.view.terms.len() {
            if term_state[slot] == 0 {
                self.dfs_term(slot, &mut term_state)?;
            }
        }
        // Props
        let mut prop_state = vec![0u8; self.view.props.len()];
        for slot in 0..self.view.props.len() {
            if prop_state[slot] == 0 {
                self.dfs_prop(slot, &mut prop_state)?;
            }
        }
        // Exprs
        let mut expr_state = vec![0u8; self.view.exprs.len()];
        for slot in 0..self.view.exprs.len() {
            if expr_state[slot] == 0 {
                self.dfs_expr(slot, &mut expr_state)?;
            }
        }
        // Stmts
        let mut stmt_state = vec![0u8; self.view.stmts.len()];
        for slot in 0..self.view.stmts.len() {
            if stmt_state[slot] == 0 {
                self.dfs_stmt(slot, &mut stmt_state)?;
            }
        }
        Ok(())
    }

    fn check_term_id(
        &self,
        id: ChiTermId,
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<usize, ChiAdmissionError> {
        let slot = id.index().ok_or_else(|| {
            ChiAdmissionError::new(ChiAdmissionRule::InvalidTermId, origin, subject)
        })?;
        if slot >= self.view.terms.len() {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::InvalidTermId,
                origin,
                subject,
            ));
        }
        Ok(slot)
    }

    fn check_prop_id(
        &self,
        id: ChiPropId,
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<usize, ChiAdmissionError> {
        let slot = id.index().ok_or_else(|| {
            ChiAdmissionError::new(ChiAdmissionRule::InvalidPropId, origin, subject)
        })?;
        if slot >= self.view.props.len() {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::InvalidPropId,
                origin,
                subject,
            ));
        }
        Ok(slot)
    }

    fn check_expr_id(
        &self,
        id: ChiExprId,
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<usize, ChiAdmissionError> {
        let slot = id.index().ok_or_else(|| {
            ChiAdmissionError::new(ChiAdmissionRule::InvalidExprId, origin, subject)
        })?;
        if slot >= self.view.exprs.len() {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::InvalidExprId,
                origin,
                subject,
            ));
        }
        Ok(slot)
    }

    fn check_stmt_id(
        &self,
        id: ChiStmtId,
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<usize, ChiAdmissionError> {
        let slot = id.index().ok_or_else(|| {
            ChiAdmissionError::new(ChiAdmissionRule::InvalidStmtId, origin, subject)
        })?;
        if slot >= self.view.stmts.len() {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::InvalidStmtId,
                origin,
                subject,
            ));
        }
        Ok(slot)
    }

    fn dfs_term(&self, slot: usize, state: &mut [u8]) -> Result<(), ChiAdmissionError> {
        if state[slot] == 2 {
            return Ok(());
        }
        let origin = self.view.term_origins[slot];
        if state[slot] == 1 {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::CyclicTerm,
                origin,
                (slot + 1) as u32,
            ));
        }
        state[slot] = 1;
        match self.view.terms[slot] {
            ChiTermKind::IntConst(_) | ChiTermKind::Param(_) | ChiTermKind::Result => {}
            ChiTermKind::SliceLength(inner) | ChiTermKind::Old(inner) => {
                let child = self.check_term_id(inner, origin, (slot + 1) as u32)?;
                self.dfs_term(child, state)?;
            }
            ChiTermKind::Field { base, field_name } => {
                self.require_non_empty_str(field_name, origin, (slot + 1) as u32)?;
                let child = self.check_term_id(base, origin, (slot + 1) as u32)?;
                self.dfs_term(child, state)?;
            }
            ChiTermKind::Binary { left, right, .. } => {
                let left_slot = self.check_term_id(left, origin, (slot + 1) as u32)?;
                let right_slot = self.check_term_id(right, origin, (slot + 1) as u32)?;
                self.dfs_term(left_slot, state)?;
                self.dfs_term(right_slot, state)?;
            }
        }
        state[slot] = 2;
        Ok(())
    }

    fn dfs_prop(&self, slot: usize, state: &mut [u8]) -> Result<(), ChiAdmissionError> {
        if state[slot] == 2 {
            return Ok(());
        }
        let origin = self.view.prop_origins[slot];
        if state[slot] == 1 {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::CyclicProposition,
                origin,
                (slot + 1) as u32,
            ));
        }
        state[slot] = 1;
        match self.view.props[slot] {
            ChiPropKind::BoolConst(_) => {}
            ChiPropKind::Compare { left, right, .. } => {
                self.check_term_id(left, origin, (slot + 1) as u32)?;
                self.check_term_id(right, origin, (slot + 1) as u32)?;
            }
            ChiPropKind::And { left, right } | ChiPropKind::Or { left, right } => {
                let left_slot = self.check_prop_id(left, origin, (slot + 1) as u32)?;
                let right_slot = self.check_prop_id(right, origin, (slot + 1) as u32)?;
                self.dfs_prop(left_slot, state)?;
                self.dfs_prop(right_slot, state)?;
            }
            ChiPropKind::Not(inner) => {
                let inner_slot = self.check_prop_id(inner, origin, (slot + 1) as u32)?;
                self.dfs_prop(inner_slot, state)?;
            }
            ChiPropKind::Implies {
                premise,
                conclusion,
            } => {
                let premise_slot = self.check_prop_id(premise, origin, (slot + 1) as u32)?;
                let conclusion_slot = self.check_prop_id(conclusion, origin, (slot + 1) as u32)?;
                self.dfs_prop(premise_slot, state)?;
                self.dfs_prop(conclusion_slot, state)?;
            }
        }
        state[slot] = 2;
        Ok(())
    }

    fn dfs_expr(&self, slot: usize, state: &mut [u8]) -> Result<(), ChiAdmissionError> {
        if state[slot] == 2 {
            return Ok(());
        }
        let origin = self.view.expr_origins[slot];
        if state[slot] == 1 {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::CyclicExpression,
                origin,
                (slot + 1) as u32,
            ));
        }
        state[slot] = 1;
        let subject = (slot + 1) as u32;
        match self.view.exprs[slot] {
            ChiExprKind::ConstBool(_)
            | ChiExprKind::ConstInt { .. }
            | ChiExprKind::ConstFloat { .. }
            | ChiExprKind::Param(_)
            | ChiExprKind::Local(_) => {}
            ChiExprKind::Binary { left, right, .. } => {
                let left_slot = self.check_expr_id(left, origin, subject)?;
                let right_slot = self.check_expr_id(right, origin, subject)?;
                self.dfs_expr(left_slot, state)?;
                self.dfs_expr(right_slot, state)?;
            }
            ChiExprKind::Unary { operand, .. }
            | ChiExprKind::Classify { operand }
            | ChiExprKind::Declassify { operand, .. }
            | ChiExprKind::Move(operand) => {
                let child = self.check_expr_id(operand, origin, subject)?;
                self.dfs_expr(child, state)?;
            }
            ChiExprKind::Cast { operand, target } => {
                self.check_type_id(target, origin, subject)?;
                let child = self.check_expr_id(operand, origin, subject)?;
                self.dfs_expr(child, state)?;
            }
            ChiExprKind::Select {
                condition,
                when_true,
                when_false,
            } => {
                let cond_slot = self.check_expr_id(condition, origin, subject)?;
                let true_slot = self.check_expr_id(when_true, origin, subject)?;
                let false_slot = self.check_expr_id(when_false, origin, subject)?;
                self.dfs_expr(cond_slot, state)?;
                self.dfs_expr(true_slot, state)?;
                self.dfs_expr(false_slot, state)?;
            }
            ChiExprKind::SliceLength { slice } => {
                let child = self.check_expr_id(slice, origin, subject)?;
                self.dfs_expr(child, state)?;
            }
            ChiExprKind::IndexLoad { base, index } => {
                let base_slot = self.check_expr_id(base, origin, subject)?;
                let index_slot = self.check_expr_id(index, origin, subject)?;
                self.dfs_expr(base_slot, state)?;
                self.dfs_expr(index_slot, state)?;
            }
            ChiExprKind::Subslice {
                base, start, end, ..
            } => {
                let base_slot = self.check_expr_id(base, origin, subject)?;
                let start_slot = self.check_expr_id(start, origin, subject)?;
                let end_slot = self.check_expr_id(end, origin, subject)?;
                self.dfs_expr(base_slot, state)?;
                self.dfs_expr(start_slot, state)?;
                self.dfs_expr(end_slot, state)?;
            }
            ChiExprKind::FieldRead { base, field_name } => {
                self.require_non_empty_str(field_name, origin, subject)?;
                let base_slot = self.check_expr_id(base, origin, subject)?;
                self.dfs_expr(base_slot, state)?;
            }
            ChiExprKind::BorrowPlace { base, .. } => {
                let base_slot = self.check_expr_id(base, origin, subject)?;
                self.dfs_expr(base_slot, state)?;
            }
            ChiExprKind::RecordLiteral {
                nominal_type,
                fields,
            } => {
                self.check_type_id(nominal_type, origin, subject)?;
                let inits = fields.checked_slice(self.view.field_inits).ok_or_else(|| {
                    ChiAdmissionError::new(ChiAdmissionRule::InvalidRange, origin, subject)
                })?;
                for init in inits {
                    self.require_non_empty_str(init.field_name, origin, subject)?;
                    let val_slot = self.check_expr_id(init.value, origin, subject)?;
                    self.dfs_expr(val_slot, state)?;
                }
            }
            ChiExprKind::SumLiteral {
                nominal_type,
                case_name,
                payload,
            } => {
                self.check_type_id(nominal_type, origin, subject)?;
                self.require_non_empty_str(case_name, origin, subject)?;
                if let Some(payload_id) = payload {
                    let payload_slot = self.check_expr_id(payload_id, origin, subject)?;
                    self.dfs_expr(payload_slot, state)?;
                }
            }
            ChiExprKind::ArrayLiteral {
                element_type,
                elements,
            } => {
                self.check_type_id(element_type, origin, subject)?;
                let elems = elements.checked_slice(self.view.expr_args).ok_or_else(|| {
                    ChiAdmissionError::new(ChiAdmissionRule::InvalidRange, origin, subject)
                })?;
                for &elem_id in elems {
                    let elem_slot = self.check_expr_id(elem_id, origin, subject)?;
                    self.dfs_expr(elem_slot, state)?;
                }
            }
            ChiExprKind::Call { args, .. } | ChiExprKind::SimdOp { args, .. } => {
                let arg_slice = args.checked_slice(self.view.expr_args).ok_or_else(|| {
                    ChiAdmissionError::new(ChiAdmissionRule::InvalidRange, origin, subject)
                })?;
                for &arg_id in arg_slice {
                    let arg_slot = self.check_expr_id(arg_id, origin, subject)?;
                    self.dfs_expr(arg_slot, state)?;
                }
            }
        }
        state[slot] = 2;
        Ok(())
    }

    fn dfs_stmt(&self, slot: usize, state: &mut [u8]) -> Result<(), ChiAdmissionError> {
        if state[slot] == 2 {
            return Ok(());
        }
        let origin = self.view.stmt_origins[slot];
        if state[slot] == 1 {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::CyclicStatement,
                origin,
                (slot + 1) as u32,
            ));
        }
        state[slot] = 1;
        let subject = (slot + 1) as u32;
        match self.view.stmts[slot] {
            ChiStmtKind::Let {
                name,
                value_type,
                init,
                ..
            } => {
                self.require_non_empty_str(name, origin, subject)?;
                self.check_type_id(value_type, origin, subject)?;
                self.check_expr_id(init, origin, subject)?;
            }
            ChiStmtKind::AssignLocal { value, .. } => {
                self.check_expr_id(value, origin, subject)?;
            }
            ChiStmtKind::AssignField {
                base,
                field_name,
                value,
            } => {
                self.require_non_empty_str(field_name, origin, subject)?;
                self.check_expr_id(base, origin, subject)?;
                self.check_expr_id(value, origin, subject)?;
            }
            ChiStmtKind::IndexStore { base, index, value } => {
                self.check_expr_id(base, origin, subject)?;
                self.check_expr_id(index, origin, subject)?;
                self.check_expr_id(value, origin, subject)?;
            }
            ChiStmtKind::ExprStmt { expr } => {
                self.check_expr_id(expr, origin, subject)?;
            }
            ChiStmtKind::LocalMatch { scrutinee, arms } => {
                self.check_expr_id(scrutinee, origin, subject)?;
                let arm_slice = arms.checked_slice(self.view.match_arms).ok_or_else(|| {
                    ChiAdmissionError::new(ChiAdmissionRule::InvalidRange, origin, subject)
                })?;
                for arm in arm_slice {
                    self.check_origin(arm.origin, subject)?;
                    if let ChiPattern::SumCase { case_name, .. } = arm.pattern {
                        self.require_non_empty_str(case_name, arm.origin, subject)?;
                    }
                    if let Some(res_expr) = arm.result_expr {
                        self.check_expr_id(res_expr, arm.origin, subject)?;
                    }
                    let nested_stmts = arm
                        .body_stmts
                        .checked_slice(self.view.stmt_lists)
                        .ok_or_else(|| {
                            ChiAdmissionError::new(
                                ChiAdmissionRule::InvalidRange,
                                arm.origin,
                                subject,
                            )
                        })?;
                    for &nested_id in nested_stmts {
                        let nested_slot = self.check_stmt_id(nested_id, arm.origin, subject)?;
                        self.dfs_stmt(nested_slot, state)?;
                    }
                }
            }
            ChiStmtKind::Return { value } => {
                if let Some(expr_id) = value {
                    self.check_expr_id(expr_id, origin, subject)?;
                }
            }
            ChiStmtKind::Transition { args, .. } => {
                let arg_slice = args.checked_slice(self.view.expr_args).ok_or_else(|| {
                    ChiAdmissionError::new(ChiAdmissionRule::InvalidRange, origin, subject)
                })?;
                for &arg_id in arg_slice {
                    self.check_expr_id(arg_id, origin, subject)?;
                }
            }
            ChiStmtKind::Crash { .. } => {}
        }
        state[slot] = 2;
        Ok(())
    }

    // -------------------------------------------------------------------------
    // 7. Machine headers, parent nesting, reaches, contracts
    // -------------------------------------------------------------------------

    fn validate_machines_headers_and_nesting(&self) -> Result<(), ChiAdmissionError> {
        let machine_count = self.view.machines.len();
        for (machine_index, machine) in self.view.machines.iter().enumerate() {
            self.check_origin(machine.origin, machine_index as u32)?;
            let name =
                self.require_non_empty_str(machine.name, machine.origin, machine_index as u32)?;

            // Check sibling name uniqueness under same parent.
            for prior in &self.view.machines[..machine_index] {
                if prior.parent_machine == machine.parent_machine
                    && self.view.str_text(prior.name) == Some(name)
                {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::DuplicateDeclarationName,
                        machine.origin,
                        machine_index as u32,
                    ));
                }
            }

            // Parent nesting acyclicity.
            if let Some(parent_idx) = machine.parent_machine {
                if (parent_idx as usize) >= machine_count || parent_idx == machine_index as u32 {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::CyclicMachineNesting,
                        machine.origin,
                        machine_index as u32,
                    ));
                }
                let mut cursor = Some(parent_idx);
                let mut steps = 0usize;
                while let Some(ancestor) = cursor {
                    if ancestor == machine_index as u32 || steps > machine_count {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::CyclicMachineNesting,
                            machine.origin,
                            machine_index as u32,
                        ));
                    }
                    let ancestor_row =
                        self.view.machines.get(ancestor as usize).ok_or_else(|| {
                            ChiAdmissionError::new(
                                ChiAdmissionRule::InvalidMachineIndex,
                                machine.origin,
                                ancestor,
                            )
                        })?;
                    cursor = ancestor_row.parent_machine;
                    steps += 1;
                }
            }

            // Parameters, return type, reaches, crashes, requires, ensures, ranking, body_stmts.
            let params = machine
                .parameters
                .checked_slice(self.view.parameters)
                .ok_or_else(|| {
                    ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidRange,
                        machine.origin,
                        machine_index as u32,
                    )
                })?;
            for (param_pos, param) in params.iter().enumerate() {
                let param_name =
                    self.require_non_empty_str(param.name, machine.origin, machine_index as u32)?;
                for prior in &params[..param_pos] {
                    if self.view.str_text(prior.name) == Some(param_name) {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::DuplicateDeclarationName,
                            machine.origin,
                            machine_index as u32,
                        ));
                    }
                }
                self.check_type_id(param.param_type, machine.origin, machine_index as u32)?;
            }
            self.check_type_id(machine.return_type, machine.origin, machine_index as u32)?;

            let reaches = machine
                .reaches
                .checked_slice(self.view.reach_names)
                .ok_or_else(|| {
                    ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidRange,
                        machine.origin,
                        machine_index as u32,
                    )
                })?;
            for &reach_id in reaches {
                let reach_name =
                    self.require_non_empty_str(reach_id, machine.origin, machine_index as u32)?;
                if !self.environment.is_service_admitted(reach_name) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::UnapprovedReach,
                        machine.origin,
                        machine_index as u32,
                    ));
                }
            }

            machine
                .crashes
                .checked_slice(self.view.crash_causes)
                .ok_or_else(|| {
                    ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidRange,
                        machine.origin,
                        machine_index as u32,
                    )
                })?;

            let reqs = machine
                .requires
                .checked_slice(self.view.prop_lists)
                .ok_or_else(|| {
                    ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidRange,
                        machine.origin,
                        machine_index as u32,
                    )
                })?;
            for &prop_id in reqs {
                self.check_prop_id(prop_id, machine.origin, machine_index as u32)?;
            }

            let ens = machine
                .ensures
                .checked_slice(self.view.prop_lists)
                .ok_or_else(|| {
                    ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidRange,
                        machine.origin,
                        machine_index as u32,
                    )
                })?;
            for &prop_id in ens {
                self.check_prop_id(prop_id, machine.origin, machine_index as u32)?;
            }

            match machine.ranking {
                ChiRanking::None => {}
                ChiRanking::Term(term_id) => {
                    self.check_term_id(term_id, machine.origin, machine_index as u32)?;
                }
                ChiRanking::Lexicographic(range) => {
                    let terms = range.checked_slice(self.view.term_lists).ok_or_else(|| {
                        ChiAdmissionError::new(
                            ChiAdmissionRule::InvalidRange,
                            machine.origin,
                            machine_index as u32,
                        )
                    })?;
                    if terms.is_empty() {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::InvalidTermInRanking,
                            machine.origin,
                            machine_index as u32,
                        ));
                    }
                    for &term_id in terms {
                        self.check_term_id(term_id, machine.origin, machine_index as u32)?;
                    }
                }
            }

            let body = machine
                .body_stmts
                .checked_slice(self.view.stmt_lists)
                .ok_or_else(|| {
                    ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidRange,
                        machine.origin,
                        machine_index as u32,
                    )
                })?;
            for &stmt_id in body {
                self.check_stmt_id(stmt_id, machine.origin, machine_index as u32)?;
            }
        }
        Ok(())
    }

    // -------------------------------------------------------------------------
    // 8. Machine contracts & body validation
    // -------------------------------------------------------------------------

    fn validate_machine_contracts_and_body(
        &mut self,
        machine_index: u32,
    ) -> Result<(), ChiAdmissionError> {
        let machine = self.view.machines[machine_index as usize];
        let params = machine
            .parameters
            .checked_slice(self.view.parameters)
            .expect("validated machine parameters");
        let ret_canon =
            self.canon_of_chi_type(machine.return_type, machine.origin, machine_index)?;

        // Contracts: requires, ensures, ranking.
        let reqs = machine
            .requires
            .checked_slice(self.view.prop_lists)
            .expect("validated requires");
        for &prop_id in reqs {
            self.check_prop(prop_id, params, ret_canon, ContractScope::Precondition)?;
        }
        let ens = machine
            .ensures
            .checked_slice(self.view.prop_lists)
            .expect("validated ensures");
        for &prop_id in ens {
            self.check_prop(prop_id, params, ret_canon, ContractScope::Postcondition)?;
        }
        match machine.ranking {
            ChiRanking::None => {}
            ChiRanking::Term(term_id) => {
                let term_ty =
                    self.check_term(term_id, params, ret_canon, ContractScope::Ranking)?;
                if !self.contract_term_is_integer(term_ty) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidTermInRanking,
                        self.view.get_term_origin(term_id),
                        term_id.raw(),
                    ));
                }
            }
            ChiRanking::Lexicographic(range) => {
                let terms = range
                    .checked_slice(self.view.term_lists)
                    .expect("validated ranking terms");
                for &term_id in terms {
                    let term_ty =
                        self.check_term(term_id, params, ret_canon, ContractScope::Ranking)?;
                    if !self.contract_term_is_integer(term_ty) {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::InvalidTermInRanking,
                            self.view.get_term_origin(term_id),
                            term_id.raw(),
                        ));
                    }
                }
            }
        }

        // Body checking.
        let mut param_moved = vec![false; params.len()];
        let mut locals: Vec<LocalSlotState> = Vec::new();
        let body = machine
            .body_stmts
            .checked_slice(self.view.stmt_lists)
            .expect("validated body_stmts");
        self.check_stmt_block(
            machine_index,
            &machine,
            params,
            ret_canon,
            body,
            &mut param_moved,
            &mut locals,
        )?;
        Ok(())
    }

    fn check_prop(
        &self,
        prop_id: ChiPropId,
        params: &[ChiParameter],
        ret_canon: CanonTypeId,
        scope: ContractScope,
    ) -> Result<(), ChiAdmissionError> {
        let slot = prop_id.index().expect("validated prop_id");
        let origin = self.view.prop_origins[slot];
        match self.view.props[slot] {
            ChiPropKind::BoolConst(_) => Ok(()),
            ChiPropKind::Compare { left, right, .. } => {
                let left_ty = self.check_term(left, params, ret_canon, scope)?;
                let right_ty = self.check_term(right, params, ret_canon, scope)?;
                if !self.contract_terms_comparable(left_ty, right_ty) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidContractTermType,
                        origin,
                        prop_id.raw(),
                    ));
                }
                Ok(())
            }
            ChiPropKind::And { left, right } | ChiPropKind::Or { left, right } => {
                self.check_prop(left, params, ret_canon, scope)?;
                self.check_prop(right, params, ret_canon, scope)
            }
            ChiPropKind::Not(inner) => self.check_prop(inner, params, ret_canon, scope),
            ChiPropKind::Implies {
                premise,
                conclusion,
            } => {
                self.check_prop(premise, params, ret_canon, scope)?;
                self.check_prop(conclusion, params, ret_canon, scope)
            }
        }
    }

    fn check_term(
        &self,
        term_id: ChiTermId,
        params: &[ChiParameter],
        ret_canon: CanonTypeId,
        scope: ContractScope,
    ) -> Result<ContractTermType, ChiAdmissionError> {
        let slot = term_id.index().expect("validated term_id");
        let origin = self.view.term_origins[slot];
        match self.view.terms[slot] {
            ChiTermKind::IntConst(_) => Ok(ContractTermType::Integer),
            ChiTermKind::Param(param_index) => {
                let param = params.get(param_index as usize).ok_or_else(|| {
                    ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidParameterIndex,
                        origin,
                        param_index,
                    )
                })?;
                let canon = self.canon_of_chi_type(param.param_type, origin, term_id.raw())?;
                Ok(ContractTermType::Typed(canon))
            }
            ChiTermKind::Result => match scope {
                ContractScope::Precondition => Err(ChiAdmissionError::new(
                    ChiAdmissionRule::InvalidTermInPrecondition,
                    origin,
                    term_id.raw(),
                )),
                ContractScope::Ranking => Err(ChiAdmissionError::new(
                    ChiAdmissionRule::InvalidTermInRanking,
                    origin,
                    term_id.raw(),
                )),
                ContractScope::Postcondition => Ok(ContractTermType::Typed(ret_canon)),
            },
            ChiTermKind::SliceLength(inner) => {
                let inner_ty = self.check_term(inner, params, ret_canon, scope)?;
                let ContractTermType::Typed(canon) = inner_ty else {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidContractTermType,
                        origin,
                        term_id.raw(),
                    ));
                };
                if !self.is_slice_or_ref_to_slice(canon) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidContractTermType,
                        origin,
                        term_id.raw(),
                    ));
                }
                Ok(ContractTermType::Integer)
            }
            ChiTermKind::Field { base, field_name } => {
                let base_ty = self.check_term(base, params, ret_canon, scope)?;
                let ContractTermType::Typed(canon) = base_ty else {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidContractTermType,
                        origin,
                        term_id.raw(),
                    ));
                };
                let field_text = self.require_non_empty_str(field_name, origin, term_id.raw())?;
                let field_canon =
                    self.resolve_record_field(canon, field_text, origin, term_id.raw())?;
                Ok(ContractTermType::Typed(field_canon))
            }
            ChiTermKind::Binary { left, right, .. } => {
                let left_ty = self.check_term(left, params, ret_canon, scope)?;
                let right_ty = self.check_term(right, params, ret_canon, scope)?;
                if !self.contract_term_is_integer(left_ty)
                    || !self.contract_term_is_integer(right_ty)
                {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidContractTermType,
                        origin,
                        term_id.raw(),
                    ));
                }
                Ok(ContractTermType::Integer)
            }
            ChiTermKind::Old(inner) => match scope {
                ContractScope::Precondition => Err(ChiAdmissionError::new(
                    ChiAdmissionRule::InvalidTermInPrecondition,
                    origin,
                    term_id.raw(),
                )),
                ContractScope::Ranking => Err(ChiAdmissionError::new(
                    ChiAdmissionRule::InvalidTermInRanking,
                    origin,
                    term_id.raw(),
                )),
                ContractScope::Postcondition => self.check_term(inner, params, ret_canon, scope),
            },
        }
    }

    fn contract_term_is_integer(&self, term_ty: ContractTermType) -> bool {
        match term_ty {
            ContractTermType::Integer => true,
            ContractTermType::Typed(canon) => match self.arena.get(canon) {
                CanonicalType::Scalar { scalar, .. } => scalar.is_integer(),
                CanonicalType::Unit
                | CanonicalType::FixedArray { .. }
                | CanonicalType::SharedSlice { .. }
                | CanonicalType::MutableSlice { .. }
                | CanonicalType::SharedRef { .. }
                | CanonicalType::MutableRef { .. }
                | CanonicalType::LocalNominal { .. }
                | CanonicalType::HostNominal { .. }
                | CanonicalType::PackedVector { .. } => false,
            },
        }
    }

    fn contract_terms_comparable(&self, left: ContractTermType, right: ContractTermType) -> bool {
        match (left, right) {
            (ContractTermType::Integer, ContractTermType::Integer) => true,
            (ContractTermType::Integer, ContractTermType::Typed(canon))
            | (ContractTermType::Typed(canon), ContractTermType::Integer) => {
                self.contract_term_is_integer(ContractTermType::Typed(canon))
            }
            (ContractTermType::Typed(left_c), ContractTermType::Typed(right_c)) => {
                match (self.arena.get(left_c), self.arena.get(right_c)) {
                    (
                        CanonicalType::Scalar { scalar: s_left, .. },
                        CanonicalType::Scalar {
                            scalar: s_right, ..
                        },
                    ) => s_left == s_right || (s_left.is_integer() && s_right.is_integer()),
                    (CanonicalType::Unit, _)
                    | (CanonicalType::Scalar { .. }, _)
                    | (CanonicalType::FixedArray { .. }, _)
                    | (CanonicalType::SharedSlice { .. }, _)
                    | (CanonicalType::MutableSlice { .. }, _)
                    | (CanonicalType::SharedRef { .. }, _)
                    | (CanonicalType::MutableRef { .. }, _)
                    | (CanonicalType::LocalNominal { .. }, _)
                    | (CanonicalType::HostNominal { .. }, _)
                    | (CanonicalType::PackedVector { .. }, _) => false,
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_stmt_block(
        &mut self,
        machine_index: u32,
        machine: &ChiMachine,
        params: &[ChiParameter],
        ret_canon: CanonTypeId,
        stmts: &[ChiStmtId],
        param_moved: &mut [bool],
        locals: &mut Vec<LocalSlotState>,
    ) -> Result<(), ChiAdmissionError> {
        let mut terminated = false;
        for &stmt_id in stmts {
            let slot = stmt_id.index().expect("validated stmt_id");
            let origin = self.view.stmt_origins[slot];
            if terminated {
                return Err(ChiAdmissionError::new(
                    ChiAdmissionRule::UnreachableAfterTerminator,
                    origin,
                    stmt_id.raw(),
                ));
            }
            match self.view.stmts[slot] {
                ChiStmtKind::Let {
                    local_index,
                    value_type,
                    mutable,
                    init,
                    ..
                } => {
                    let local_slot = local_index as usize;
                    if local_slot >= MAX_LOCALS_PER_MACHINE {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::InvalidLocalIndex,
                            origin,
                            local_index,
                        ));
                    }
                    if local_slot >= locals.len() {
                        locals.resize(local_slot + 1, LocalSlotState::default());
                    }
                    if locals[local_slot].declared {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::DuplicateLocalDeclaration,
                            origin,
                            local_index,
                        ));
                    }
                    let expected_ty = self.canon_of_chi_type(value_type, origin, stmt_id.raw())?;
                    let init_ty = self.check_expr(
                        init,
                        machine_index,
                        machine,
                        params,
                        param_moved,
                        locals,
                        true,
                    )?;
                    self.require_same_type(expected_ty, init_ty, origin, stmt_id.raw())?;
                    locals[local_slot] = LocalSlotState {
                        declared: true,
                        slot_type: expected_ty,
                        mutable,
                        moved: false,
                    };
                }
                ChiStmtKind::AssignLocal { local_index, value } => {
                    let local_slot = local_index as usize;
                    let Some(existing) = locals.get(local_slot).copied() else {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::UndeclaredLocal,
                            origin,
                            local_index,
                        ));
                    };
                    if !existing.declared {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::UndeclaredLocal,
                            origin,
                            local_index,
                        ));
                    }
                    if !existing.mutable {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::MutabilityViolation,
                            origin,
                            local_index,
                        ));
                    }
                    let val_ty = self.check_expr(
                        value,
                        machine_index,
                        machine,
                        params,
                        param_moved,
                        locals,
                        true,
                    )?;
                    self.require_same_type(existing.slot_type, val_ty, origin, stmt_id.raw())?;
                    locals[local_slot].moved = false;
                }
                ChiStmtKind::AssignField {
                    base,
                    field_name,
                    value,
                } => {
                    let base_ty = self.check_expr(
                        base,
                        machine_index,
                        machine,
                        params,
                        param_moved,
                        locals,
                        false,
                    )?;
                    if !self.has_mutable_field_authority(base, base_ty, params, locals) {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::MutabilityViolation,
                            origin,
                            stmt_id.raw(),
                        ));
                    }
                    let field_text =
                        self.require_non_empty_str(field_name, origin, stmt_id.raw())?;
                    let field_ty =
                        self.resolve_record_field(base_ty, field_text, origin, stmt_id.raw())?;
                    let val_ty = self.check_expr(
                        value,
                        machine_index,
                        machine,
                        params,
                        param_moved,
                        locals,
                        true,
                    )?;
                    self.require_same_type(field_ty, val_ty, origin, stmt_id.raw())?;
                }
                ChiStmtKind::IndexStore { base, index, value } => {
                    let base_ty = self.check_expr(
                        base,
                        machine_index,
                        machine,
                        params,
                        param_moved,
                        locals,
                        false,
                    )?;
                    let elem_ty = self.check_mutable_index_target(
                        base,
                        base_ty,
                        params,
                        locals,
                        origin,
                        stmt_id.raw(),
                    )?;
                    let index_ty = self.check_expr(
                        index,
                        machine_index,
                        machine,
                        params,
                        param_moved,
                        locals,
                        true,
                    )?;
                    self.require_public_index(index_ty, origin, stmt_id.raw())?;
                    let val_ty = self.check_expr(
                        value,
                        machine_index,
                        machine,
                        params,
                        param_moved,
                        locals,
                        true,
                    )?;
                    self.require_same_type(elem_ty, val_ty, origin, stmt_id.raw())?;
                }
                ChiStmtKind::ExprStmt { expr } => {
                    self.check_expr(
                        expr,
                        machine_index,
                        machine,
                        params,
                        param_moved,
                        locals,
                        true,
                    )?;
                }
                ChiStmtKind::LocalMatch { scrutinee, arms } => {
                    let scrutinee_ty = self.check_expr(
                        scrutinee,
                        machine_index,
                        machine,
                        params,
                        param_moved,
                        locals,
                        false,
                    )?;
                    if self.type_is_secret(scrutinee_ty) {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::SecretControlFlowViolation,
                            origin,
                            stmt_id.raw(),
                        ));
                    }
                    let arm_slice = arms
                        .checked_slice(self.view.match_arms)
                        .expect("validated match arms");
                    if arm_slice.is_empty() {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::EmptyMatch,
                            origin,
                            stmt_id.raw(),
                        ));
                    }
                    let mut arm_result_ty: Option<Option<CanonTypeId>> = None;
                    let saved_locals = locals.clone();
                    let saved_param_moved = param_moved.to_vec();
                    let mut merged_param_moved = saved_param_moved.clone();
                    let mut merged_local_moved: Vec<bool> = saved_locals
                        .iter()
                        .map(|slot_state| slot_state.moved)
                        .collect();

                    for arm in arm_slice {
                        let mut arm_locals = saved_locals.clone();
                        let mut arm_param_moved = saved_param_moved.clone();
                        self.check_match_pattern(
                            arm.pattern,
                            scrutinee_ty,
                            &mut arm_locals,
                            arm.origin,
                            stmt_id.raw(),
                        )?;
                        let arm_stmts = arm
                            .body_stmts
                            .checked_slice(self.view.stmt_lists)
                            .expect("validated arm body_stmts");
                        self.check_stmt_block(
                            machine_index,
                            machine,
                            params,
                            ret_canon,
                            arm_stmts,
                            &mut arm_param_moved,
                            &mut arm_locals,
                        )?;
                        let this_res_ty = match arm.result_expr {
                            None => None,
                            Some(res_id) => Some(self.check_expr(
                                res_id,
                                machine_index,
                                machine,
                                params,
                                &mut arm_param_moved,
                                &mut arm_locals,
                                true,
                            )?),
                        };
                        match arm_result_ty {
                            None => arm_result_ty = Some(this_res_ty),
                            Some(expected_opt) => {
                                if expected_opt != this_res_ty {
                                    return Err(ChiAdmissionError::new(
                                        ChiAdmissionRule::TypeMismatch,
                                        arm.origin,
                                        stmt_id.raw(),
                                    ));
                                }
                            }
                        }
                        for (idx, &was_moved) in arm_param_moved.iter().enumerate() {
                            if was_moved {
                                merged_param_moved[idx] = true;
                            }
                        }
                        for (idx, moved_flag) in merged_local_moved.iter_mut().enumerate() {
                            if arm_locals[idx].moved {
                                *moved_flag = true;
                            }
                        }
                    }
                    param_moved.copy_from_slice(&merged_param_moved);
                    for (idx, &was_moved) in merged_local_moved.iter().enumerate() {
                        locals[idx].moved = was_moved;
                    }
                }
                ChiStmtKind::Return { value } => {
                    match value {
                        None => {
                            if self.arena.get(ret_canon) != CanonicalType::Unit {
                                return Err(ChiAdmissionError::new(
                                    ChiAdmissionRule::ReturnTypeMismatch,
                                    origin,
                                    stmt_id.raw(),
                                ));
                            }
                        }
                        Some(val_id) => {
                            let val_ty = self.check_expr(
                                val_id,
                                machine_index,
                                machine,
                                params,
                                param_moved,
                                locals,
                                true,
                            )?;
                            if val_ty != ret_canon {
                                return Err(ChiAdmissionError::new(
                                    ChiAdmissionRule::ReturnTypeMismatch,
                                    origin,
                                    stmt_id.raw(),
                                ));
                            }
                        }
                    }
                    terminated = true;
                }
                ChiStmtKind::Transition { target, args } => {
                    let arg_slice = args
                        .checked_slice(self.view.expr_args)
                        .expect("validated transition args");
                    let callee_ret = self.check_call_like(
                        target,
                        arg_slice,
                        machine_index,
                        machine,
                        params,
                        param_moved,
                        locals,
                        origin,
                        stmt_id.raw(),
                    )?;
                    if callee_ret != ret_canon {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::TransitionReturnTypeMismatch,
                            origin,
                            stmt_id.raw(),
                        ));
                    }
                    terminated = true;
                }
                ChiStmtKind::Crash { cause } => {
                    let allowed = machine
                        .crashes
                        .checked_slice(self.view.crash_causes)
                        .expect("validated crashes");
                    if !allowed.contains(&cause) {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::UncoveredCrashRoute,
                            origin,
                            stmt_id.raw(),
                        ));
                    }
                    terminated = true;
                }
            }
        }
        Ok(())
    }

    fn check_match_pattern(
        &self,
        pattern: ChiPattern,
        scrutinee_ty: CanonTypeId,
        arm_locals: &mut Vec<LocalSlotState>,
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<(), ChiAdmissionError> {
        match pattern {
            ChiPattern::Wildcard => Ok(()),
            ChiPattern::BoolLiteral(_) => match self.arena.get(scrutinee_ty) {
                CanonicalType::Scalar {
                    scalar: ChiScalarType::Bool8,
                    secrecy: ChiSecrecy::Public,
                    ..
                } => Ok(()),
                CanonicalType::Unit
                | CanonicalType::Scalar { .. }
                | CanonicalType::FixedArray { .. }
                | CanonicalType::SharedSlice { .. }
                | CanonicalType::MutableSlice { .. }
                | CanonicalType::SharedRef { .. }
                | CanonicalType::MutableRef { .. }
                | CanonicalType::LocalNominal { .. }
                | CanonicalType::HostNominal { .. }
                | CanonicalType::PackedVector { .. } => Err(ChiAdmissionError::new(
                    ChiAdmissionRule::InvalidMatchPattern,
                    origin,
                    subject,
                )),
            },
            ChiPattern::IntLiteral(value) => match self.arena.get(scrutinee_ty) {
                CanonicalType::Scalar {
                    scalar,
                    secrecy: ChiSecrecy::Public,
                    ..
                } if scalar.is_integer() && scalar.integer_in_range(value) => Ok(()),
                CanonicalType::Unit
                | CanonicalType::Scalar { .. }
                | CanonicalType::FixedArray { .. }
                | CanonicalType::SharedSlice { .. }
                | CanonicalType::MutableSlice { .. }
                | CanonicalType::SharedRef { .. }
                | CanonicalType::MutableRef { .. }
                | CanonicalType::LocalNominal { .. }
                | CanonicalType::HostNominal { .. }
                | CanonicalType::PackedVector { .. } => Err(ChiAdmissionError::new(
                    ChiAdmissionRule::InvalidMatchPattern,
                    origin,
                    subject,
                )),
            },
            ChiPattern::SumCase {
                case_name,
                binding_local,
            } => {
                let case_text = self.require_non_empty_str(case_name, origin, subject)?;
                let payload_ty = self.resolve_sum_case(scrutinee_ty, case_text, origin, subject)?;
                match (payload_ty, binding_local) {
                    (None, None) => Ok(()),
                    (None, Some(_)) => Err(ChiAdmissionError::new(
                        ChiAdmissionRule::SumPayloadMismatch,
                        origin,
                        subject,
                    )),
                    (Some(_), None) => Ok(()),
                    (Some(bound_ty), Some(local_index)) => {
                        let local_slot = local_index as usize;
                        if local_slot >= MAX_LOCALS_PER_MACHINE {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::InvalidLocalIndex,
                                origin,
                                local_index,
                            ));
                        }
                        if local_slot >= arm_locals.len() {
                            arm_locals.resize(local_slot + 1, LocalSlotState::default());
                        }
                        if arm_locals[local_slot].declared {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::DuplicateLocalDeclaration,
                                origin,
                                local_index,
                            ));
                        }
                        arm_locals[local_slot] = LocalSlotState {
                            declared: true,
                            slot_type: bound_ty,
                            mutable: false,
                            moved: false,
                        };
                        Ok(())
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_expr(
        &mut self,
        expr_id: ChiExprId,
        machine_index: u32,
        machine: &ChiMachine,
        params: &[ChiParameter],
        param_moved: &mut [bool],
        locals: &mut [LocalSlotState],
        consume_linear: bool,
    ) -> Result<CanonTypeId, ChiAdmissionError> {
        let slot = expr_id.index().expect("validated expr_id");
        let origin = self.view.expr_origins[slot];
        let subject = expr_id.raw();
        match self.view.exprs[slot] {
            ChiExprKind::ConstBool(_) => Ok(self.arena.intern(CanonicalType::Scalar {
                scalar: ChiScalarType::Bool8,
                secrecy: ChiSecrecy::Public,
                policy: ChiOverflowPolicy::Exact,
            })),
            ChiExprKind::ConstInt {
                value,
                scalar,
                secrecy,
                policy,
            } => {
                if !scalar.is_integer() || !scalar.integer_in_range(value) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidConstantLiteral,
                        origin,
                        subject,
                    ));
                }
                Ok(self.arena.intern(CanonicalType::Scalar {
                    scalar,
                    secrecy,
                    policy,
                }))
            }
            ChiExprKind::ConstFloat { bits, scalar } => {
                let valid = match scalar {
                    ChiScalarType::F16 => (bits >> 16) == 0,
                    ChiScalarType::F32 => (bits >> 32) == 0,
                    ChiScalarType::F64 => true,
                    ChiScalarType::Bool8
                    | ChiScalarType::U8
                    | ChiScalarType::U16
                    | ChiScalarType::U32
                    | ChiScalarType::U64
                    | ChiScalarType::U128
                    | ChiScalarType::I8
                    | ChiScalarType::I16
                    | ChiScalarType::I32
                    | ChiScalarType::I64
                    | ChiScalarType::I128
                    | ChiScalarType::Usize
                    | ChiScalarType::Isize => false,
                };
                if !valid {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidConstantLiteral,
                        origin,
                        subject,
                    ));
                }
                Ok(self.arena.intern(CanonicalType::Scalar {
                    scalar,
                    secrecy: ChiSecrecy::Public,
                    policy: ChiOverflowPolicy::Exact,
                }))
            }
            ChiExprKind::Param(param_index) => {
                let param = params.get(param_index as usize).ok_or_else(|| {
                    ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidParameterIndex,
                        origin,
                        param_index,
                    )
                })?;
                if param_moved[param_index as usize] {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::UseAfterMove,
                        origin,
                        param_index,
                    ));
                }
                let ty = self.canon_of_chi_type(param.param_type, origin, subject)?;
                if consume_linear
                    && param.borrow_mode == ChiBorrowMode::Owned
                    && self.type_is_linear(ty)
                {
                    param_moved[param_index as usize] = true;
                }
                Ok(ty)
            }
            ChiExprKind::Local(local_index) => {
                let local_slot = local_index as usize;
                let Some(entry) = locals.get(local_slot).copied() else {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::UndeclaredLocal,
                        origin,
                        local_index,
                    ));
                };
                if !entry.declared {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::UndeclaredLocal,
                        origin,
                        local_index,
                    ));
                }
                if entry.moved {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::UseAfterMove,
                        origin,
                        local_index,
                    ));
                }
                if consume_linear && self.type_is_linear(entry.slot_type) {
                    locals[local_slot].moved = true;
                }
                Ok(entry.slot_type)
            }
            ChiExprKind::Binary { op, left, right } => {
                let left_ty = self.check_expr(
                    left,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    true,
                )?;
                let right_ty = self.check_expr(
                    right,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    true,
                )?;
                let (
                    CanonicalType::Scalar {
                        scalar: left_scalar,
                        secrecy: left_sec,
                        policy: left_policy,
                    },
                    CanonicalType::Scalar {
                        scalar: right_scalar,
                        secrecy: right_sec,
                        policy: right_policy,
                    },
                ) = (self.arena.get(left_ty), self.arena.get(right_ty))
                else {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::TypeMismatch,
                        origin,
                        subject,
                    ));
                };
                if left_scalar != right_scalar {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::TypeMismatch,
                        origin,
                        subject,
                    ));
                }
                let combined_secrecy = left_sec.join(right_sec);
                match op {
                    ChiBinaryOp::Add | ChiBinaryOp::Sub | ChiBinaryOp::Mul => {
                        if !left_scalar.is_numeric() || left_policy != right_policy {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::TypeMismatch,
                                origin,
                                subject,
                            ));
                        }
                        Ok(self.arena.intern(CanonicalType::Scalar {
                            scalar: left_scalar,
                            secrecy: combined_secrecy,
                            policy: left_policy,
                        }))
                    }
                    ChiBinaryOp::Div | ChiBinaryOp::Rem => {
                        if !left_scalar.is_numeric()
                            || (op == ChiBinaryOp::Rem && !left_scalar.is_integer())
                            || left_policy != right_policy
                        {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::TypeMismatch,
                                origin,
                                subject,
                            ));
                        }
                        if left_sec == ChiSecrecy::Secret || right_sec == ChiSecrecy::Secret {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::SecretTimingViolation,
                                origin,
                                subject,
                            ));
                        }
                        Ok(self.arena.intern(CanonicalType::Scalar {
                            scalar: left_scalar,
                            secrecy: ChiSecrecy::Public,
                            policy: left_policy,
                        }))
                    }
                    ChiBinaryOp::BitAnd | ChiBinaryOp::BitOr | ChiBinaryOp::BitXor => {
                        if !left_scalar.is_integer() {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::TypeMismatch,
                                origin,
                                subject,
                            ));
                        }
                        Ok(self.arena.intern(CanonicalType::Scalar {
                            scalar: left_scalar,
                            secrecy: combined_secrecy,
                            policy: left_policy,
                        }))
                    }
                    ChiBinaryOp::Shl | ChiBinaryOp::Shr => {
                        if !left_scalar.is_integer() {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::TypeMismatch,
                                origin,
                                subject,
                            ));
                        }
                        if right_sec == ChiSecrecy::Secret {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::SecretTimingViolation,
                                origin,
                                subject,
                            ));
                        }
                        Ok(self.arena.intern(CanonicalType::Scalar {
                            scalar: left_scalar,
                            secrecy: combined_secrecy,
                            policy: left_policy,
                        }))
                    }
                    ChiBinaryOp::Eq | ChiBinaryOp::Ne => {
                        Ok(self.arena.intern(CanonicalType::Scalar {
                            scalar: ChiScalarType::Bool8,
                            secrecy: combined_secrecy,
                            policy: ChiOverflowPolicy::Exact,
                        }))
                    }
                    ChiBinaryOp::Lt | ChiBinaryOp::Le | ChiBinaryOp::Gt | ChiBinaryOp::Ge => {
                        if !left_scalar.is_numeric() {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::TypeMismatch,
                                origin,
                                subject,
                            ));
                        }
                        Ok(self.arena.intern(CanonicalType::Scalar {
                            scalar: ChiScalarType::Bool8,
                            secrecy: combined_secrecy,
                            policy: ChiOverflowPolicy::Exact,
                        }))
                    }
                    ChiBinaryOp::LogAnd | ChiBinaryOp::LogOr => {
                        if !left_scalar.is_bool() {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::TypeMismatch,
                                origin,
                                subject,
                            ));
                        }
                        Ok(self.arena.intern(CanonicalType::Scalar {
                            scalar: ChiScalarType::Bool8,
                            secrecy: combined_secrecy,
                            policy: ChiOverflowPolicy::Exact,
                        }))
                    }
                }
            }
            ChiExprKind::Unary { op, operand } => {
                let op_ty = self.check_expr(
                    operand,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    true,
                )?;
                let CanonicalType::Scalar {
                    scalar,
                    secrecy,
                    policy,
                } = self.arena.get(op_ty)
                else {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::TypeMismatch,
                        origin,
                        subject,
                    ));
                };
                let valid = match op {
                    ChiUnaryOp::Neg => scalar.is_signed_integer() || scalar.is_float(),
                    ChiUnaryOp::Not => scalar.is_bool(),
                    ChiUnaryOp::BitNot => scalar.is_integer(),
                };
                if !valid {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::TypeMismatch,
                        origin,
                        subject,
                    ));
                }
                Ok(self.arena.intern(CanonicalType::Scalar {
                    scalar,
                    secrecy,
                    policy,
                }))
            }
            ChiExprKind::Cast { operand, target } => {
                let op_ty = self.check_expr(
                    operand,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    true,
                )?;
                let target_canon = self.canon_of_chi_type(target, origin, subject)?;
                let (
                    CanonicalType::Scalar {
                        secrecy: src_sec, ..
                    },
                    CanonicalType::Scalar {
                        secrecy: dst_sec, ..
                    },
                ) = (self.arena.get(op_ty), self.arena.get(target_canon))
                else {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::TypeMismatch,
                        origin,
                        subject,
                    ));
                };
                if src_sec == ChiSecrecy::Secret && dst_sec == ChiSecrecy::Public {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::UnauthorizedDeclassification,
                        origin,
                        subject,
                    ));
                }
                Ok(target_canon)
            }
            ChiExprKind::Classify { operand } => {
                let op_ty = self.check_expr(
                    operand,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    true,
                )?;
                match self.arena.get(op_ty) {
                    CanonicalType::Scalar { scalar, policy, .. } => {
                        Ok(self.arena.intern(CanonicalType::Scalar {
                            scalar,
                            secrecy: ChiSecrecy::Secret,
                            policy,
                        }))
                    }
                    CanonicalType::PackedVector { element, lanes, .. } => {
                        Ok(self.arena.intern(CanonicalType::PackedVector {
                            element,
                            lanes,
                            secrecy: ChiSecrecy::Secret,
                        }))
                    }
                    CanonicalType::Unit
                    | CanonicalType::FixedArray { .. }
                    | CanonicalType::SharedSlice { .. }
                    | CanonicalType::MutableSlice { .. }
                    | CanonicalType::SharedRef { .. }
                    | CanonicalType::MutableRef { .. }
                    | CanonicalType::LocalNominal { .. }
                    | CanonicalType::HostNominal { .. } => Err(ChiAdmissionError::new(
                        ChiAdmissionRule::TypeMismatch,
                        origin,
                        subject,
                    )),
                }
            }
            ChiExprKind::Declassify {
                operand,
                service_import,
            } => {
                let op_ty = self.check_expr(
                    operand,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    true,
                )?;
                let resolved_id = *self
                    .resolved_machines
                    .get(service_import as usize)
                    .ok_or_else(|| {
                        ChiAdmissionError::new(
                            ChiAdmissionRule::UnauthorizedDeclassification,
                            origin,
                            service_import,
                        )
                    })?;
                let host = self.environment.machine(resolved_id).ok_or_else(|| {
                    ChiAdmissionError::new(
                        ChiAdmissionRule::UnauthorizedDeclassification,
                        origin,
                        service_import,
                    )
                })?;
                if !host.is_requirement_slot
                    || !host.is_build_admitted
                    || !host.grants_declassification
                {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::UnauthorizedDeclassification,
                        origin,
                        subject,
                    ));
                }
                // Enclosing machine must declare the declassification service reach!
                self.require_machine_reaches_cover_host(machine, host, origin, subject)?;
                match self.arena.get(op_ty) {
                    CanonicalType::Scalar {
                        scalar,
                        secrecy: ChiSecrecy::Secret,
                        policy,
                    } => Ok(self.arena.intern(CanonicalType::Scalar {
                        scalar,
                        secrecy: ChiSecrecy::Public,
                        policy,
                    })),
                    CanonicalType::PackedVector {
                        element,
                        lanes,
                        secrecy: ChiSecrecy::Secret,
                    } => Ok(self.arena.intern(CanonicalType::PackedVector {
                        element,
                        lanes,
                        secrecy: ChiSecrecy::Public,
                    })),
                    CanonicalType::Scalar {
                        secrecy: ChiSecrecy::Public,
                        ..
                    }
                    | CanonicalType::PackedVector {
                        secrecy: ChiSecrecy::Public,
                        ..
                    }
                    | CanonicalType::Unit
                    | CanonicalType::FixedArray { .. }
                    | CanonicalType::SharedSlice { .. }
                    | CanonicalType::MutableSlice { .. }
                    | CanonicalType::SharedRef { .. }
                    | CanonicalType::MutableRef { .. }
                    | CanonicalType::LocalNominal { .. }
                    | CanonicalType::HostNominal { .. } => Err(ChiAdmissionError::new(
                        ChiAdmissionRule::SecrecyMismatch,
                        origin,
                        subject,
                    )),
                }
            }
            ChiExprKind::Select {
                condition,
                when_true,
                when_false,
            } => {
                let cond_ty = self.check_expr(
                    condition,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    true,
                )?;
                let CanonicalType::Scalar {
                    scalar: ChiScalarType::Bool8,
                    secrecy: cond_sec,
                    ..
                } = self.arena.get(cond_ty)
                else {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::TypeMismatch,
                        origin,
                        subject,
                    ));
                };
                let true_ty = self.check_expr(
                    when_true,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    true,
                )?;
                let false_ty = self.check_expr(
                    when_false,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    true,
                )?;
                match (self.arena.get(true_ty), self.arena.get(false_ty)) {
                    (
                        CanonicalType::Scalar {
                            scalar: s_t,
                            secrecy: sec_t,
                            policy: pol_t,
                        },
                        CanonicalType::Scalar {
                            scalar: s_f,
                            secrecy: sec_f,
                            policy: pol_f,
                        },
                    ) if s_t == s_f && pol_t == pol_f => {
                        Ok(self.arena.intern(CanonicalType::Scalar {
                            scalar: s_t,
                            secrecy: cond_sec.join(sec_t.join(sec_f)),
                            policy: pol_t,
                        }))
                    }
                    (
                        CanonicalType::PackedVector {
                            element: el_t,
                            lanes: ln_t,
                            secrecy: sec_t,
                        },
                        CanonicalType::PackedVector {
                            element: el_f,
                            lanes: ln_f,
                            secrecy: sec_f,
                        },
                    ) if el_t == el_f && ln_t == ln_f => {
                        Ok(self.arena.intern(CanonicalType::PackedVector {
                            element: el_t,
                            lanes: ln_t,
                            secrecy: cond_sec.join(sec_t.join(sec_f)),
                        }))
                    }
                    (CanonicalType::Unit, _)
                    | (CanonicalType::Scalar { .. }, _)
                    | (CanonicalType::FixedArray { .. }, _)
                    | (CanonicalType::SharedSlice { .. }, _)
                    | (CanonicalType::MutableSlice { .. }, _)
                    | (CanonicalType::SharedRef { .. }, _)
                    | (CanonicalType::MutableRef { .. }, _)
                    | (CanonicalType::LocalNominal { .. }, _)
                    | (CanonicalType::HostNominal { .. }, _)
                    | (CanonicalType::PackedVector { .. }, _) => Err(ChiAdmissionError::new(
                        ChiAdmissionRule::TypeMismatch,
                        origin,
                        subject,
                    )),
                }
            }
            ChiExprKind::SliceLength { slice } => {
                let slice_ty = self.check_expr(
                    slice,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    false,
                )?;
                if !self.is_slice_or_ref_to_slice(slice_ty) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::TypeMismatch,
                        origin,
                        subject,
                    ));
                }
                Ok(self.arena.intern(CanonicalType::Scalar {
                    scalar: ChiScalarType::Usize,
                    secrecy: ChiSecrecy::Public,
                    policy: ChiOverflowPolicy::Exact,
                }))
            }
            ChiExprKind::IndexLoad { base, index } => {
                let base_ty = self.check_expr(
                    base,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    false,
                )?;
                let elem_ty = self.readable_index_element(base_ty, origin, subject)?;
                let index_ty = self.check_expr(
                    index,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    true,
                )?;
                self.require_public_index(index_ty, origin, subject)?;
                Ok(elem_ty)
            }
            ChiExprKind::Subslice {
                base,
                start,
                end,
                mutable,
            } => {
                let base_ty = self.check_expr(
                    base,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    false,
                )?;
                let elem_ty = if mutable {
                    self.check_mutable_index_target(base, base_ty, params, locals, origin, subject)?
                } else {
                    self.readable_index_element(base_ty, origin, subject)?
                };
                let start_ty = self.check_expr(
                    start,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    true,
                )?;
                let end_ty = self.check_expr(
                    end,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    true,
                )?;
                self.require_public_index(start_ty, origin, subject)?;
                self.require_public_index(end_ty, origin, subject)?;
                if mutable {
                    Ok(self
                        .arena
                        .intern(CanonicalType::MutableSlice { element: elem_ty }))
                } else {
                    Ok(self
                        .arena
                        .intern(CanonicalType::SharedSlice { element: elem_ty }))
                }
            }
            ChiExprKind::FieldRead { base, field_name } => {
                let base_ty = self.check_expr(
                    base,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    false,
                )?;
                let field_text = self.require_non_empty_str(field_name, origin, subject)?;
                self.resolve_record_field(base_ty, field_text, origin, subject)
            }
            ChiExprKind::BorrowPlace { base, mutable } => {
                if !self.is_place_expr(base) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidPlaceExpression,
                        origin,
                        subject,
                    ));
                }
                let base_ty = self.check_expr(
                    base,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    false,
                )?;
                if mutable && !self.has_mutable_field_authority(base, base_ty, params, locals) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::MutabilityViolation,
                        origin,
                        subject,
                    ));
                }
                if mutable {
                    Ok(self
                        .arena
                        .intern(CanonicalType::MutableRef { target: base_ty }))
                } else {
                    Ok(self
                        .arena
                        .intern(CanonicalType::SharedRef { target: base_ty }))
                }
            }
            ChiExprKind::RecordLiteral {
                nominal_type,
                fields,
            } => {
                let nom_canon = self.canon_of_chi_type(nominal_type, origin, subject)?;
                let inits = fields
                    .checked_slice(self.view.field_inits)
                    .expect("validated record literal fields");
                match self.arena.get(nom_canon) {
                    CanonicalType::LocalNominal { decl_index } => {
                        let decl = self.view.local_nominals[decl_index as usize];
                        if decl.kind != ChiNominalKind::Record {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::TypeMismatch,
                                origin,
                                subject,
                            ));
                        }
                        let decl_fields = decl
                            .fields
                            .checked_slice(self.view.record_fields)
                            .expect("validated record fields");
                        let mut seen = vec![false; decl_fields.len()];
                        for init in inits {
                            let init_name =
                                self.require_non_empty_str(init.field_name, origin, subject)?;
                            let pos = decl_fields
                                .iter()
                                .position(|fld| self.view.str_text(fld.name) == Some(init_name))
                                .ok_or_else(|| {
                                    ChiAdmissionError::new(
                                        ChiAdmissionRule::UnknownField,
                                        origin,
                                        subject,
                                    )
                                })?;
                            if seen[pos] {
                                return Err(ChiAdmissionError::new(
                                    ChiAdmissionRule::DuplicateFieldOrCaseName,
                                    origin,
                                    subject,
                                ));
                            }
                            seen[pos] = true;
                            let expected = self.canon_of_chi_type(
                                decl_fields[pos].field_type,
                                origin,
                                subject,
                            )?;
                            let val_ty = self.check_expr(
                                init.value,
                                machine_index,
                                machine,
                                params,
                                param_moved,
                                locals,
                                true,
                            )?;
                            self.require_same_type(expected, val_ty, origin, subject)?;
                        }
                        if seen.iter().any(|&present| !present) {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::IncompleteRecordLiteral,
                                origin,
                                subject,
                            ));
                        }
                        Ok(nom_canon)
                    }
                    CanonicalType::HostNominal { host_id } => {
                        let host = self
                            .environment
                            .nominal(host_id)
                            .expect("validated host nominal");
                        if host.kind != ChiNominalKind::Record {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::TypeMismatch,
                                origin,
                                subject,
                            ));
                        }
                        let host_fields = host
                            .fields
                            .checked_slice(&self.environment.nominal_fields)
                            .ok_or_else(|| {
                                ChiAdmissionError::new(
                                    ChiAdmissionRule::MalformedReceivingEnvironment,
                                    origin,
                                    subject,
                                )
                            })?;
                        if host_fields.iter().any(|fld| !fld.is_public) {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::InaccessibleHostField,
                                origin,
                                subject,
                            ));
                        }
                        let mut seen = vec![false; host_fields.len()];
                        for init in inits {
                            let init_name =
                                self.require_non_empty_str(init.field_name, origin, subject)?;
                            let pos = host_fields
                                .iter()
                                .position(|fld| {
                                    self.environment.str_text(fld.name) == Some(init_name)
                                })
                                .ok_or_else(|| {
                                    ChiAdmissionError::new(
                                        ChiAdmissionRule::UnknownField,
                                        origin,
                                        subject,
                                    )
                                })?;
                            if seen[pos] {
                                return Err(ChiAdmissionError::new(
                                    ChiAdmissionRule::DuplicateFieldOrCaseName,
                                    origin,
                                    subject,
                                ));
                            }
                            seen[pos] = true;
                            let expected = self.canon_of_host_type(host_fields[pos].field_type)?;
                            let val_ty = self.check_expr(
                                init.value,
                                machine_index,
                                machine,
                                params,
                                param_moved,
                                locals,
                                true,
                            )?;
                            self.require_same_type(expected, val_ty, origin, subject)?;
                        }
                        if seen.iter().any(|&present| !present) {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::IncompleteRecordLiteral,
                                origin,
                                subject,
                            ));
                        }
                        Ok(nom_canon)
                    }
                    CanonicalType::Unit
                    | CanonicalType::Scalar { .. }
                    | CanonicalType::FixedArray { .. }
                    | CanonicalType::SharedSlice { .. }
                    | CanonicalType::MutableSlice { .. }
                    | CanonicalType::SharedRef { .. }
                    | CanonicalType::MutableRef { .. }
                    | CanonicalType::PackedVector { .. } => Err(ChiAdmissionError::new(
                        ChiAdmissionRule::TypeMismatch,
                        origin,
                        subject,
                    )),
                }
            }
            ChiExprKind::SumLiteral {
                nominal_type,
                case_name,
                payload,
            } => {
                let nom_canon = self.canon_of_chi_type(nominal_type, origin, subject)?;
                let case_text = self.require_non_empty_str(case_name, origin, subject)?;
                let expected_payload =
                    self.resolve_sum_case(nom_canon, case_text, origin, subject)?;
                match (expected_payload, payload) {
                    (None, None) => Ok(nom_canon),
                    (Some(expected_ty), Some(payload_expr)) => {
                        let actual_ty = self.check_expr(
                            payload_expr,
                            machine_index,
                            machine,
                            params,
                            param_moved,
                            locals,
                            true,
                        )?;
                        self.require_same_type(expected_ty, actual_ty, origin, subject)?;
                        Ok(nom_canon)
                    }
                    (None, Some(_)) | (Some(_), None) => Err(ChiAdmissionError::new(
                        ChiAdmissionRule::SumPayloadMismatch,
                        origin,
                        subject,
                    )),
                }
            }
            ChiExprKind::ArrayLiteral {
                element_type,
                elements,
            } => {
                let elem_canon = self.canon_of_chi_type(element_type, origin, subject)?;
                let elems = elements
                    .checked_slice(self.view.expr_args)
                    .expect("validated array elements");
                for &elem_id in elems {
                    let actual_ty = self.check_expr(
                        elem_id,
                        machine_index,
                        machine,
                        params,
                        param_moved,
                        locals,
                        true,
                    )?;
                    self.require_same_type(elem_canon, actual_ty, origin, subject)?;
                }
                Ok(self.arena.intern(CanonicalType::FixedArray {
                    element: elem_canon,
                    length: elems.len() as u64,
                }))
            }
            ChiExprKind::Call { target, args } => {
                let arg_slice = args
                    .checked_slice(self.view.expr_args)
                    .expect("validated call args");
                self.check_call_like(
                    target,
                    arg_slice,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    origin,
                    subject,
                )
            }
            ChiExprKind::SimdOp {
                op,
                args,
                lane_mask,
            } => {
                let arg_slice = args
                    .checked_slice(self.view.expr_args)
                    .expect("validated simd args");
                self.check_simd_op(
                    op,
                    arg_slice,
                    lane_mask,
                    machine_index,
                    machine,
                    params,
                    param_moved,
                    locals,
                    origin,
                    subject,
                )
            }
            ChiExprKind::Move(inner) => {
                let inner_slot = inner.index().expect("validated move operand");
                match self.view.exprs[inner_slot] {
                    ChiExprKind::Param(param_index) => {
                        let param = params.get(param_index as usize).ok_or_else(|| {
                            ChiAdmissionError::new(
                                ChiAdmissionRule::InvalidParameterIndex,
                                origin,
                                param_index,
                            )
                        })?;
                        if param.borrow_mode != ChiBorrowMode::Owned {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::MutabilityViolation,
                                origin,
                                subject,
                            ));
                        }
                        if param_moved[param_index as usize] {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::UseAfterMove,
                                origin,
                                param_index,
                            ));
                        }
                        let ty = self.canon_of_chi_type(param.param_type, origin, subject)?;
                        if self.type_is_linear(ty) {
                            param_moved[param_index as usize] = true;
                        }
                        Ok(ty)
                    }
                    ChiExprKind::Local(local_index) => {
                        let local_slot = local_index as usize;
                        let Some(entry) = locals.get(local_slot).copied() else {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::UndeclaredLocal,
                                origin,
                                local_index,
                            ));
                        };
                        if !entry.declared {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::UndeclaredLocal,
                                origin,
                                local_index,
                            ));
                        }
                        if entry.moved {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::UseAfterMove,
                                origin,
                                local_index,
                            ));
                        }
                        if self.type_is_linear(entry.slot_type) {
                            locals[local_slot].moved = true;
                        }
                        Ok(entry.slot_type)
                    }
                    ChiExprKind::ConstBool(_)
                    | ChiExprKind::ConstInt { .. }
                    | ChiExprKind::ConstFloat { .. }
                    | ChiExprKind::Binary { .. }
                    | ChiExprKind::Unary { .. }
                    | ChiExprKind::Cast { .. }
                    | ChiExprKind::Classify { .. }
                    | ChiExprKind::Declassify { .. }
                    | ChiExprKind::Select { .. }
                    | ChiExprKind::SliceLength { .. }
                    | ChiExprKind::IndexLoad { .. }
                    | ChiExprKind::Subslice { .. }
                    | ChiExprKind::FieldRead { .. }
                    | ChiExprKind::BorrowPlace { .. }
                    | ChiExprKind::RecordLiteral { .. }
                    | ChiExprKind::SumLiteral { .. }
                    | ChiExprKind::ArrayLiteral { .. }
                    | ChiExprKind::Call { .. }
                    | ChiExprKind::SimdOp { .. }
                    | ChiExprKind::Move(_) => Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidPlaceExpression,
                        origin,
                        subject,
                    )),
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_call_like(
        &mut self,
        target: ChiCallTarget,
        args: &[ChiExprId],
        caller_index: u32,
        caller: &ChiMachine,
        caller_params: &[ChiParameter],
        param_moved: &mut [bool],
        locals: &mut [LocalSlotState],
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<CanonTypeId, ChiAdmissionError> {
        match target {
            ChiCallTarget::LocalMachine(callee_index) => {
                let callee = self
                    .view
                    .machines
                    .get(callee_index as usize)
                    .ok_or_else(|| {
                        ChiAdmissionError::new(
                            ChiAdmissionRule::InvalidMachineIndex,
                            origin,
                            callee_index,
                        )
                    })?;
                if callee.parent_machine.is_some() {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::NestedMachineScopeViolation,
                        origin,
                        callee_index,
                    ));
                }
                self.call_edges.push((caller_index, callee_index));
                self.check_local_machine_call(
                    callee,
                    args,
                    caller_index,
                    caller,
                    caller_params,
                    param_moved,
                    locals,
                    origin,
                    subject,
                )
            }
            ChiCallTarget::NestedMachine(callee_index) => {
                let callee = self
                    .view
                    .machines
                    .get(callee_index as usize)
                    .ok_or_else(|| {
                        ChiAdmissionError::new(
                            ChiAdmissionRule::InvalidMachineIndex,
                            origin,
                            callee_index,
                        )
                    })?;
                if !self.nested_machine_visible_from(caller_index, callee_index) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::NestedMachineScopeViolation,
                        origin,
                        callee_index,
                    ));
                }
                self.call_edges.push((caller_index, callee_index));
                self.check_local_machine_call(
                    callee,
                    args,
                    caller_index,
                    caller,
                    caller_params,
                    param_moved,
                    locals,
                    origin,
                    subject,
                )
            }
            ChiCallTarget::ImportedMachine(import_index) => {
                let imported = self
                    .view
                    .imported_machines
                    .get(import_index as usize)
                    .ok_or_else(|| {
                        ChiAdmissionError::new(
                            ChiAdmissionRule::InvalidImportedMachineIndex,
                            origin,
                            import_index,
                        )
                    })?;
                let host_id = self.resolved_machines[import_index as usize];
                let host = self
                    .environment
                    .machine(host_id)
                    .expect("validated host machine");
                let callee_params = imported
                    .parameters
                    .checked_slice(self.view.parameters)
                    .expect("validated imported params");
                if args.len() != callee_params.len() {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::CallArityMismatch,
                        origin,
                        subject,
                    ));
                }
                for (&arg_id, callee_param) in args.iter().zip(callee_params.iter()) {
                    let consume = callee_param.borrow_mode == ChiBorrowMode::Owned;
                    let arg_ty = self.check_expr(
                        arg_id,
                        caller_index,
                        caller,
                        caller_params,
                        param_moved,
                        locals,
                        consume,
                    )?;
                    let expected =
                        self.canon_of_chi_type(callee_param.param_type, origin, subject)?;
                    self.require_same_type(expected, arg_ty, origin, subject)?;
                    if callee_param.borrow_mode == ChiBorrowMode::MutableBorrow
                        && !self.has_mutable_call_arg_authority(
                            arg_id,
                            arg_ty,
                            caller_params,
                            locals,
                        )
                    {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::MutabilityViolation,
                            origin,
                            subject,
                        ));
                    }
                }
                // Caller reaches must cover all host reaches, and caller crashes must cover host crashes.
                self.require_machine_reaches_cover_host(caller, host, origin, subject)?;
                let host_crashes = host
                    .crashes
                    .checked_slice(&self.environment.crash_causes)
                    .ok_or_else(|| {
                        ChiAdmissionError::new(
                            ChiAdmissionRule::MalformedReceivingEnvironment,
                            origin,
                            subject,
                        )
                    })?;
                let caller_crashes = caller
                    .crashes
                    .checked_slice(self.view.crash_causes)
                    .expect("validated caller crashes");
                for &cause in host_crashes {
                    if !caller_crashes.contains(&cause) {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::UncoveredCrashRoute,
                            origin,
                            subject,
                        ));
                    }
                }
                self.canon_of_chi_type(imported.return_type, origin, subject)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_local_machine_call(
        &mut self,
        callee: &ChiMachine,
        args: &[ChiExprId],
        caller_index: u32,
        caller: &ChiMachine,
        caller_params: &[ChiParameter],
        param_moved: &mut [bool],
        locals: &mut [LocalSlotState],
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<CanonTypeId, ChiAdmissionError> {
        let callee_params = callee
            .parameters
            .checked_slice(self.view.parameters)
            .expect("validated callee params");
        if args.len() != callee_params.len() {
            return Err(ChiAdmissionError::new(
                ChiAdmissionRule::CallArityMismatch,
                origin,
                subject,
            ));
        }
        for (&arg_id, callee_param) in args.iter().zip(callee_params.iter()) {
            let consume = callee_param.borrow_mode == ChiBorrowMode::Owned;
            let arg_ty = self.check_expr(
                arg_id,
                caller_index,
                caller,
                caller_params,
                param_moved,
                locals,
                consume,
            )?;
            let expected = self.canon_of_chi_type(callee_param.param_type, origin, subject)?;
            self.require_same_type(expected, arg_ty, origin, subject)?;
            if callee_param.borrow_mode == ChiBorrowMode::MutableBorrow
                && !self.has_mutable_call_arg_authority(arg_id, arg_ty, caller_params, locals)
            {
                return Err(ChiAdmissionError::new(
                    ChiAdmissionRule::MutabilityViolation,
                    origin,
                    subject,
                ));
            }
        }
        // Reach containment.
        let caller_reaches = caller
            .reaches
            .checked_slice(self.view.reach_names)
            .expect("validated caller reaches");
        let callee_reaches = callee
            .reaches
            .checked_slice(self.view.reach_names)
            .expect("validated callee reaches");
        for &callee_reach in callee_reaches {
            let reach_text = self.view.str_text(callee_reach).expect("validated reach");
            let covered = caller_reaches
                .iter()
                .any(|&caller_reach| self.view.str_text(caller_reach) == Some(reach_text));
            if !covered {
                return Err(ChiAdmissionError::new(
                    ChiAdmissionRule::UnapprovedReach,
                    origin,
                    subject,
                ));
            }
        }
        // Crash coverage.
        let caller_crashes = caller
            .crashes
            .checked_slice(self.view.crash_causes)
            .expect("validated caller crashes");
        let callee_crashes = callee
            .crashes
            .checked_slice(self.view.crash_causes)
            .expect("validated callee crashes");
        for &cause in callee_crashes {
            if !caller_crashes.contains(&cause) {
                return Err(ChiAdmissionError::new(
                    ChiAdmissionRule::UncoveredCrashRoute,
                    origin,
                    subject,
                ));
            }
        }
        self.canon_of_chi_type(callee.return_type, origin, subject)
    }

    fn nested_machine_visible_from(&self, caller_index: u32, callee_index: u32) -> bool {
        let Some(callee_parent) = self.view.machines[callee_index as usize].parent_machine else {
            return false;
        };
        // A nested machine is visible to its parent, itself, and any descendant of its parent.
        let mut cursor = Some(caller_index);
        let mut steps = 0usize;
        while let Some(node) = cursor {
            if node == callee_parent {
                return true;
            }
            if steps > self.view.machines.len() {
                break;
            }
            cursor = self.view.machines[node as usize].parent_machine;
            steps += 1;
        }
        false
    }

    fn require_machine_reaches_cover_host(
        &self,
        caller: &ChiMachine,
        host: &HostMachineDecl,
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<(), ChiAdmissionError> {
        let caller_reaches = caller
            .reaches
            .checked_slice(self.view.reach_names)
            .expect("validated caller reaches");
        let host_reaches = host
            .reaches
            .checked_slice(&self.environment.reach_names)
            .ok_or_else(|| {
                ChiAdmissionError::new(
                    ChiAdmissionRule::MalformedReceivingEnvironment,
                    origin,
                    subject,
                )
            })?;
        for &host_reach_id in host_reaches {
            let reach_text = self.environment.str_text(host_reach_id).ok_or_else(|| {
                ChiAdmissionError::new(
                    ChiAdmissionRule::MalformedReceivingEnvironment,
                    origin,
                    subject,
                )
            })?;
            let covered = caller_reaches
                .iter()
                .any(|&caller_reach| self.view.str_text(caller_reach) == Some(reach_text));
            if !covered {
                return Err(ChiAdmissionError::new(
                    ChiAdmissionRule::UnapprovedReach,
                    origin,
                    subject,
                ));
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn check_simd_op(
        &mut self,
        op: ChiSimdOp,
        args: &[ChiExprId],
        lane_mask: u32,
        machine_index: u32,
        machine: &ChiMachine,
        params: &[ChiParameter],
        param_moved: &mut [bool],
        locals: &mut [LocalSlotState],
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<CanonTypeId, ChiAdmissionError> {
        let mut arg_types = Vec::with_capacity(args.len());
        for &arg_id in args {
            arg_types.push(self.check_expr(
                arg_id,
                machine_index,
                machine,
                params,
                param_moved,
                locals,
                true,
            )?);
        }
        match op {
            ChiSimdOp::Add | ChiSimdOp::Sub | ChiSimdOp::Mul | ChiSimdOp::Min | ChiSimdOp::Max => {
                if arg_types.len() != 2 || lane_mask != 0 {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                }
                let (
                    CanonicalType::PackedVector {
                        element: el_a,
                        lanes: ln_a,
                        secrecy: sec_a,
                    },
                    CanonicalType::PackedVector {
                        element: el_b,
                        lanes: ln_b,
                        secrecy: sec_b,
                    },
                ) = (self.arena.get(arg_types[0]), self.arena.get(arg_types[1]))
                else {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                };
                if el_a != el_b || ln_a != ln_b {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                }
                Ok(self.arena.intern(CanonicalType::PackedVector {
                    element: el_a,
                    lanes: ln_a,
                    secrecy: sec_a.join(sec_b),
                }))
            }
            ChiSimdOp::BitAnd | ChiSimdOp::BitOr | ChiSimdOp::BitXor => {
                if arg_types.len() != 2 || lane_mask != 0 {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                }
                let (
                    CanonicalType::PackedVector {
                        element: el_a,
                        lanes: ln_a,
                        secrecy: sec_a,
                    },
                    CanonicalType::PackedVector {
                        element: el_b,
                        lanes: ln_b,
                        secrecy: sec_b,
                    },
                ) = (self.arena.get(arg_types[0]), self.arena.get(arg_types[1]))
                else {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                };
                if el_a != el_b || ln_a != ln_b || !el_a.is_integer() {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                }
                Ok(self.arena.intern(CanonicalType::PackedVector {
                    element: el_a,
                    lanes: ln_a,
                    secrecy: sec_a.join(sec_b),
                }))
            }
            ChiSimdOp::Fma => {
                if arg_types.len() != 3 || lane_mask != 0 {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                }
                let (
                    CanonicalType::PackedVector {
                        element: el_a,
                        lanes: ln_a,
                        secrecy: sec_a,
                    },
                    CanonicalType::PackedVector {
                        element: el_b,
                        lanes: ln_b,
                        secrecy: sec_b,
                    },
                    CanonicalType::PackedVector {
                        element: el_c,
                        lanes: ln_c,
                        secrecy: sec_c,
                    },
                ) = (
                    self.arena.get(arg_types[0]),
                    self.arena.get(arg_types[1]),
                    self.arena.get(arg_types[2]),
                )
                else {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                };
                if el_a != el_b || el_a != el_c || ln_a != ln_b || ln_a != ln_c {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                }
                Ok(self.arena.intern(CanonicalType::PackedVector {
                    element: el_a,
                    lanes: ln_a,
                    secrecy: sec_a.join(sec_b.join(sec_c)),
                }))
            }
            ChiSimdOp::PairedSingleMulAdd => {
                if arg_types.len() != 3 || lane_mask != 0 {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                }
                let (
                    CanonicalType::PackedVector {
                        element: ChiScalarType::F32,
                        lanes: 2,
                        secrecy: sec_a,
                    },
                    CanonicalType::PackedVector {
                        element: ChiScalarType::F32,
                        lanes: 2,
                        secrecy: sec_b,
                    },
                    CanonicalType::PackedVector {
                        element: ChiScalarType::F32,
                        lanes: 2,
                        secrecy: sec_c,
                    },
                ) = (
                    self.arena.get(arg_types[0]),
                    self.arena.get(arg_types[1]),
                    self.arena.get(arg_types[2]),
                )
                else {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                };
                Ok(self.arena.intern(CanonicalType::PackedVector {
                    element: ChiScalarType::F32,
                    lanes: 2,
                    secrecy: sec_a.join(sec_b.join(sec_c)),
                }))
            }
            ChiSimdOp::Splat => {
                if arg_types.len() != 1 || lane_mask > u16::MAX as u32 {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                }
                let CanonicalType::Scalar {
                    scalar, secrecy, ..
                } = self.arena.get(arg_types[0])
                else {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                };
                let lanes = lane_mask as u16;
                if !is_valid_simd_vector(scalar, lanes) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                }
                Ok(self.arena.intern(CanonicalType::PackedVector {
                    element: scalar,
                    lanes,
                    secrecy,
                }))
            }
            ChiSimdOp::ExtractLane => {
                if arg_types.len() != 1 {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                }
                let CanonicalType::PackedVector {
                    element,
                    lanes,
                    secrecy,
                } = self.arena.get(arg_types[0])
                else {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                };
                if lane_mask >= u32::from(lanes) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                }
                Ok(self.arena.intern(CanonicalType::Scalar {
                    scalar: element,
                    secrecy,
                    policy: ChiOverflowPolicy::Exact,
                }))
            }
            ChiSimdOp::InsertLane => {
                if arg_types.len() != 2 {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                }
                let (
                    CanonicalType::PackedVector {
                        element,
                        lanes,
                        secrecy: vec_sec,
                    },
                    CanonicalType::Scalar {
                        scalar,
                        secrecy: val_sec,
                        ..
                    },
                ) = (self.arena.get(arg_types[0]), self.arena.get(arg_types[1]))
                else {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                };
                if element != scalar || lane_mask >= u32::from(lanes) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                }
                Ok(self.arena.intern(CanonicalType::PackedVector {
                    element,
                    lanes,
                    secrecy: vec_sec.join(val_sec),
                }))
            }
            ChiSimdOp::Shuffle => {
                if arg_types.len() != 2 {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                }
                let (
                    CanonicalType::PackedVector {
                        element: el_a,
                        lanes: ln_a,
                        secrecy: sec_a,
                    },
                    CanonicalType::PackedVector {
                        element: el_b,
                        lanes: ln_b,
                        secrecy: sec_b,
                    },
                ) = (self.arena.get(arg_types[0]), self.arena.get(arg_types[1]))
                else {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                };
                if el_a != el_b || ln_a != ln_b || !(2..=8).contains(&ln_a) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                }
                let max_selector = u32::from(ln_a) * 2;
                for lane in 0..u32::from(ln_a) {
                    let selector = (lane_mask >> (lane * 4)) & 0xF;
                    if selector >= max_selector {
                        return Err(ChiAdmissionError::new(
                            ChiAdmissionRule::InvalidSimdOperation,
                            origin,
                            subject,
                        ));
                    }
                }
                let used_bits = u32::from(ln_a) * 4;
                if used_bits < 32 && (lane_mask >> used_bits) != 0 {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::InvalidSimdOperation,
                        origin,
                        subject,
                    ));
                }
                Ok(self.arena.intern(CanonicalType::PackedVector {
                    element: el_a,
                    lanes: ln_a,
                    secrecy: sec_a.join(sec_b),
                }))
            }
        }
    }

    // -------------------------------------------------------------------------
    // 9. Recursion & termination ranking verification
    // -------------------------------------------------------------------------

    fn validate_recursion_rankings(&self) -> Result<(), ChiAdmissionError> {
        let count = self.view.machines.len();
        for start in 0..count {
            let start_u32 = start as u32;
            if self.is_in_call_cycle(start_u32, count) {
                let machine = self.view.machines[start];
                if matches!(machine.ranking, ChiRanking::None) {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::UnrankedRecursion,
                        machine.origin,
                        start_u32,
                    ));
                }
            }
        }
        Ok(())
    }

    fn is_in_call_cycle(&self, target: u32, machine_count: usize) -> bool {
        let mut visited = vec![false; machine_count];
        let mut stack = Vec::new();
        for &(caller, callee) in &self.call_edges {
            if caller == target {
                if callee == target {
                    return true;
                }
                if !visited[callee as usize] {
                    visited[callee as usize] = true;
                    stack.push(callee);
                }
            }
        }
        while let Some(node) = stack.pop() {
            for &(caller, callee) in &self.call_edges {
                if caller == node {
                    if callee == target {
                        return true;
                    }
                    if !visited[callee as usize] {
                        visited[callee as usize] = true;
                        stack.push(callee);
                    }
                }
            }
        }
        false
    }

    // -------------------------------------------------------------------------
    // Type, place, mutability, nominal, and secrecy helpers
    // -------------------------------------------------------------------------

    fn require_same_type(
        &self,
        expected: CanonTypeId,
        actual: CanonTypeId,
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<(), ChiAdmissionError> {
        if expected == actual {
            return Ok(());
        }
        // Provide a specific `SecrecyMismatch` when only secrecy differs.
        match (self.arena.get(expected), self.arena.get(actual)) {
            (
                CanonicalType::Scalar {
                    scalar: s_e,
                    policy: p_e,
                    ..
                },
                CanonicalType::Scalar {
                    scalar: s_a,
                    policy: p_a,
                    ..
                },
            ) if s_e == s_a && p_e == p_a => Err(ChiAdmissionError::new(
                ChiAdmissionRule::SecrecyMismatch,
                origin,
                subject,
            )),
            (
                CanonicalType::PackedVector {
                    element: e_e,
                    lanes: l_e,
                    ..
                },
                CanonicalType::PackedVector {
                    element: e_a,
                    lanes: l_a,
                    ..
                },
            ) if e_e == e_a && l_e == l_a => Err(ChiAdmissionError::new(
                ChiAdmissionRule::SecrecyMismatch,
                origin,
                subject,
            )),
            (CanonicalType::Unit, _)
            | (CanonicalType::Scalar { .. }, _)
            | (CanonicalType::FixedArray { .. }, _)
            | (CanonicalType::SharedSlice { .. }, _)
            | (CanonicalType::MutableSlice { .. }, _)
            | (CanonicalType::SharedRef { .. }, _)
            | (CanonicalType::MutableRef { .. }, _)
            | (CanonicalType::LocalNominal { .. }, _)
            | (CanonicalType::HostNominal { .. }, _)
            | (CanonicalType::PackedVector { .. }, _) => Err(ChiAdmissionError::new(
                ChiAdmissionRule::TypeMismatch,
                origin,
                subject,
            )),
        }
    }

    fn require_public_index(
        &self,
        index_ty: CanonTypeId,
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<(), ChiAdmissionError> {
        match self.arena.get(index_ty) {
            CanonicalType::Scalar {
                scalar,
                secrecy: ChiSecrecy::Public,
                ..
            } if scalar.is_unsigned_integer() => Ok(()),
            CanonicalType::Scalar {
                scalar,
                secrecy: ChiSecrecy::Secret,
                ..
            } if scalar.is_unsigned_integer() => Err(ChiAdmissionError::new(
                ChiAdmissionRule::SecretIndexViolation,
                origin,
                subject,
            )),
            CanonicalType::Unit
            | CanonicalType::Scalar { .. }
            | CanonicalType::FixedArray { .. }
            | CanonicalType::SharedSlice { .. }
            | CanonicalType::MutableSlice { .. }
            | CanonicalType::SharedRef { .. }
            | CanonicalType::MutableRef { .. }
            | CanonicalType::LocalNominal { .. }
            | CanonicalType::HostNominal { .. }
            | CanonicalType::PackedVector { .. } => Err(ChiAdmissionError::new(
                ChiAdmissionRule::TypeMismatch,
                origin,
                subject,
            )),
        }
    }

    fn type_is_secret(&self, ty: CanonTypeId) -> bool {
        match self.arena.get(ty) {
            CanonicalType::Scalar { secrecy, .. } | CanonicalType::PackedVector { secrecy, .. } => {
                secrecy == ChiSecrecy::Secret
            }
            CanonicalType::Unit
            | CanonicalType::FixedArray { .. }
            | CanonicalType::SharedSlice { .. }
            | CanonicalType::MutableSlice { .. }
            | CanonicalType::SharedRef { .. }
            | CanonicalType::MutableRef { .. }
            | CanonicalType::LocalNominal { .. }
            | CanonicalType::HostNominal { .. } => false,
        }
    }

    fn type_is_linear(&self, ty: CanonTypeId) -> bool {
        match self.arena.get(ty) {
            CanonicalType::LocalNominal { decl_index } => {
                self.view.local_nominals[decl_index as usize].multiplicity
                    == ChiMultiplicity::Linear
            }
            CanonicalType::HostNominal { host_id } => self
                .environment
                .nominal(host_id)
                .is_some_and(|decl| decl.multiplicity == ChiMultiplicity::Linear),
            CanonicalType::FixedArray { element, .. } => self.type_is_linear(element),
            CanonicalType::Unit
            | CanonicalType::Scalar { .. }
            | CanonicalType::SharedSlice { .. }
            | CanonicalType::MutableSlice { .. }
            | CanonicalType::SharedRef { .. }
            | CanonicalType::MutableRef { .. }
            | CanonicalType::PackedVector { .. } => false,
        }
    }

    fn is_slice_or_ref_to_slice(&self, ty: CanonTypeId) -> bool {
        match self.arena.get(ty) {
            CanonicalType::SharedSlice { .. } | CanonicalType::MutableSlice { .. } => true,
            CanonicalType::SharedRef { target } | CanonicalType::MutableRef { target } => matches!(
                self.arena.get(target),
                CanonicalType::SharedSlice { .. } | CanonicalType::MutableSlice { .. }
            ),
            CanonicalType::Unit
            | CanonicalType::Scalar { .. }
            | CanonicalType::FixedArray { .. }
            | CanonicalType::LocalNominal { .. }
            | CanonicalType::HostNominal { .. }
            | CanonicalType::PackedVector { .. } => false,
        }
    }

    fn readable_index_element(
        &self,
        base_ty: CanonTypeId,
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<CanonTypeId, ChiAdmissionError> {
        match self.arena.get(base_ty) {
            CanonicalType::FixedArray { element, .. }
            | CanonicalType::SharedSlice { element }
            | CanonicalType::MutableSlice { element } => Ok(element),
            CanonicalType::SharedRef { target } | CanonicalType::MutableRef { target } => {
                match self.arena.get(target) {
                    CanonicalType::FixedArray { element, .. }
                    | CanonicalType::SharedSlice { element }
                    | CanonicalType::MutableSlice { element } => Ok(element),
                    CanonicalType::Unit
                    | CanonicalType::Scalar { .. }
                    | CanonicalType::SharedRef { .. }
                    | CanonicalType::MutableRef { .. }
                    | CanonicalType::LocalNominal { .. }
                    | CanonicalType::HostNominal { .. }
                    | CanonicalType::PackedVector { .. } => Err(ChiAdmissionError::new(
                        ChiAdmissionRule::TypeMismatch,
                        origin,
                        subject,
                    )),
                }
            }
            CanonicalType::Unit
            | CanonicalType::Scalar { .. }
            | CanonicalType::LocalNominal { .. }
            | CanonicalType::HostNominal { .. }
            | CanonicalType::PackedVector { .. } => Err(ChiAdmissionError::new(
                ChiAdmissionRule::TypeMismatch,
                origin,
                subject,
            )),
        }
    }

    fn check_mutable_index_target(
        &self,
        base_expr: ChiExprId,
        base_ty: CanonTypeId,
        params: &[ChiParameter],
        locals: &[LocalSlotState],
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<CanonTypeId, ChiAdmissionError> {
        match self.arena.get(base_ty) {
            CanonicalType::MutableSlice { element } => Ok(element),
            CanonicalType::SharedSlice { .. } => Err(ChiAdmissionError::new(
                ChiAdmissionRule::MutabilityViolation,
                origin,
                subject,
            )),
            CanonicalType::MutableRef { target } => match self.arena.get(target) {
                CanonicalType::FixedArray { element, .. }
                | CanonicalType::MutableSlice { element } => Ok(element),
                CanonicalType::SharedSlice { .. } => Err(ChiAdmissionError::new(
                    ChiAdmissionRule::MutabilityViolation,
                    origin,
                    subject,
                )),
                CanonicalType::Unit
                | CanonicalType::Scalar { .. }
                | CanonicalType::SharedRef { .. }
                | CanonicalType::MutableRef { .. }
                | CanonicalType::LocalNominal { .. }
                | CanonicalType::HostNominal { .. }
                | CanonicalType::PackedVector { .. } => Err(ChiAdmissionError::new(
                    ChiAdmissionRule::TypeMismatch,
                    origin,
                    subject,
                )),
            },
            CanonicalType::SharedRef { target } => match self.arena.get(target) {
                CanonicalType::FixedArray { .. }
                | CanonicalType::SharedSlice { .. }
                | CanonicalType::MutableSlice { .. } => Err(ChiAdmissionError::new(
                    ChiAdmissionRule::MutabilityViolation,
                    origin,
                    subject,
                )),
                CanonicalType::Unit
                | CanonicalType::Scalar { .. }
                | CanonicalType::SharedRef { .. }
                | CanonicalType::MutableRef { .. }
                | CanonicalType::LocalNominal { .. }
                | CanonicalType::HostNominal { .. }
                | CanonicalType::PackedVector { .. } => Err(ChiAdmissionError::new(
                    ChiAdmissionRule::TypeMismatch,
                    origin,
                    subject,
                )),
            },
            CanonicalType::FixedArray { element, .. } => {
                if self.has_mutable_field_authority(base_expr, base_ty, params, locals) {
                    Ok(element)
                } else {
                    Err(ChiAdmissionError::new(
                        ChiAdmissionRule::MutabilityViolation,
                        origin,
                        subject,
                    ))
                }
            }
            CanonicalType::Unit
            | CanonicalType::Scalar { .. }
            | CanonicalType::LocalNominal { .. }
            | CanonicalType::HostNominal { .. }
            | CanonicalType::PackedVector { .. } => Err(ChiAdmissionError::new(
                ChiAdmissionRule::TypeMismatch,
                origin,
                subject,
            )),
        }
    }

    fn is_place_expr(&self, expr_id: ChiExprId) -> bool {
        let Some(slot) = expr_id.index() else {
            return false;
        };
        match self.view.exprs[slot] {
            ChiExprKind::Param(_) | ChiExprKind::Local(_) => true,
            ChiExprKind::FieldRead { base, .. } | ChiExprKind::IndexLoad { base, .. } => {
                self.is_place_expr(base)
            }
            ChiExprKind::ConstBool(_)
            | ChiExprKind::ConstInt { .. }
            | ChiExprKind::ConstFloat { .. }
            | ChiExprKind::Binary { .. }
            | ChiExprKind::Unary { .. }
            | ChiExprKind::Cast { .. }
            | ChiExprKind::Classify { .. }
            | ChiExprKind::Declassify { .. }
            | ChiExprKind::Select { .. }
            | ChiExprKind::SliceLength { .. }
            | ChiExprKind::Subslice { .. }
            | ChiExprKind::BorrowPlace { .. }
            | ChiExprKind::RecordLiteral { .. }
            | ChiExprKind::SumLiteral { .. }
            | ChiExprKind::ArrayLiteral { .. }
            | ChiExprKind::Call { .. }
            | ChiExprKind::SimdOp { .. }
            | ChiExprKind::Move(_) => false,
        }
    }

    fn has_mutable_field_authority(
        &self,
        expr_id: ChiExprId,
        expr_ty: CanonTypeId,
        params: &[ChiParameter],
        locals: &[LocalSlotState],
    ) -> bool {
        match self.arena.get(expr_ty) {
            CanonicalType::MutableRef { .. } | CanonicalType::MutableSlice { .. } => return true,
            CanonicalType::SharedRef { .. } | CanonicalType::SharedSlice { .. } => return false,
            CanonicalType::Unit
            | CanonicalType::Scalar { .. }
            | CanonicalType::FixedArray { .. }
            | CanonicalType::LocalNominal { .. }
            | CanonicalType::HostNominal { .. }
            | CanonicalType::PackedVector { .. } => {}
        }
        self.place_root_is_mutable(expr_id, params, locals)
    }

    fn has_mutable_call_arg_authority(
        &self,
        expr_id: ChiExprId,
        expr_ty: CanonTypeId,
        params: &[ChiParameter],
        locals: &[LocalSlotState],
    ) -> bool {
        match self.arena.get(expr_ty) {
            CanonicalType::MutableRef { .. } | CanonicalType::MutableSlice { .. } => true,
            CanonicalType::SharedRef { .. } | CanonicalType::SharedSlice { .. } => false,
            CanonicalType::Unit
            | CanonicalType::Scalar { .. }
            | CanonicalType::FixedArray { .. }
            | CanonicalType::LocalNominal { .. }
            | CanonicalType::HostNominal { .. }
            | CanonicalType::PackedVector { .. } => {
                self.place_root_is_mutable(expr_id, params, locals)
            }
        }
    }

    fn place_root_is_mutable(
        &self,
        expr_id: ChiExprId,
        params: &[ChiParameter],
        locals: &[LocalSlotState],
    ) -> bool {
        let Some(slot) = expr_id.index() else {
            return false;
        };
        match self.view.exprs[slot] {
            ChiExprKind::Param(param_index) => {
                params.get(param_index as usize).is_some_and(|param| {
                    let param_canon = self.chi_type_to_canon[param.param_type.index().unwrap_or(0)];
                    match param_canon.map(|id| self.arena.get(id)) {
                        Some(CanonicalType::MutableRef { .. })
                        | Some(CanonicalType::MutableSlice { .. }) => true,
                        Some(CanonicalType::SharedRef { .. })
                        | Some(CanonicalType::SharedSlice { .. }) => false,
                        Some(CanonicalType::Unit)
                        | Some(CanonicalType::Scalar { .. })
                        | Some(CanonicalType::FixedArray { .. })
                        | Some(CanonicalType::LocalNominal { .. })
                        | Some(CanonicalType::HostNominal { .. })
                        | Some(CanonicalType::PackedVector { .. })
                        | None => param.borrow_mode == ChiBorrowMode::MutableBorrow,
                    }
                })
            }
            ChiExprKind::Local(local_index) => locals
                .get(local_index as usize)
                .is_some_and(|entry| entry.declared && entry.mutable),
            ChiExprKind::FieldRead { base, .. } | ChiExprKind::IndexLoad { base, .. } => {
                self.place_root_is_mutable(base, params, locals)
            }
            ChiExprKind::BorrowPlace { mutable, .. } | ChiExprKind::Subslice { mutable, .. } => {
                mutable
            }
            ChiExprKind::ConstBool(_)
            | ChiExprKind::ConstInt { .. }
            | ChiExprKind::ConstFloat { .. }
            | ChiExprKind::Binary { .. }
            | ChiExprKind::Unary { .. }
            | ChiExprKind::Cast { .. }
            | ChiExprKind::Classify { .. }
            | ChiExprKind::Declassify { .. }
            | ChiExprKind::Select { .. }
            | ChiExprKind::SliceLength { .. }
            | ChiExprKind::RecordLiteral { .. }
            | ChiExprKind::SumLiteral { .. }
            | ChiExprKind::ArrayLiteral { .. }
            | ChiExprKind::Call { .. }
            | ChiExprKind::SimdOp { .. }
            | ChiExprKind::Move(_) => false,
        }
    }

    fn resolve_record_field(
        &self,
        base_ty: CanonTypeId,
        field_name: &str,
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<CanonTypeId, ChiAdmissionError> {
        let derefed = match self.arena.get(base_ty) {
            CanonicalType::SharedRef { target } | CanonicalType::MutableRef { target } => target,
            CanonicalType::Unit
            | CanonicalType::Scalar { .. }
            | CanonicalType::FixedArray { .. }
            | CanonicalType::SharedSlice { .. }
            | CanonicalType::MutableSlice { .. }
            | CanonicalType::LocalNominal { .. }
            | CanonicalType::HostNominal { .. }
            | CanonicalType::PackedVector { .. } => base_ty,
        };
        match self.arena.get(derefed) {
            CanonicalType::LocalNominal { decl_index } => {
                let decl = self.view.local_nominals[decl_index as usize];
                if decl.kind != ChiNominalKind::Record {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::TypeMismatch,
                        origin,
                        subject,
                    ));
                }
                let fields = decl
                    .fields
                    .checked_slice(self.view.record_fields)
                    .expect("validated local record fields");
                for field in fields {
                    if self.view.str_text(field.name) == Some(field_name) {
                        return self.canon_of_chi_type(field.field_type, origin, subject);
                    }
                }
                Err(ChiAdmissionError::new(
                    ChiAdmissionRule::UnknownField,
                    origin,
                    subject,
                ))
            }
            CanonicalType::HostNominal { host_id } => {
                let host = self
                    .environment
                    .nominal(host_id)
                    .expect("validated host nominal");
                if host.kind != ChiNominalKind::Record {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::TypeMismatch,
                        origin,
                        subject,
                    ));
                }
                let fields = host
                    .fields
                    .checked_slice(&self.environment.nominal_fields)
                    .ok_or_else(|| {
                        ChiAdmissionError::new(
                            ChiAdmissionRule::MalformedReceivingEnvironment,
                            origin,
                            subject,
                        )
                    })?;
                for field in fields {
                    if self.environment.str_text(field.name) == Some(field_name) {
                        if !field.is_public {
                            return Err(ChiAdmissionError::new(
                                ChiAdmissionRule::InaccessibleHostField,
                                origin,
                                subject,
                            ));
                        }
                        return self.canon_of_host_type(field.field_type);
                    }
                }
                Err(ChiAdmissionError::new(
                    ChiAdmissionRule::UnknownField,
                    origin,
                    subject,
                ))
            }
            CanonicalType::Unit
            | CanonicalType::Scalar { .. }
            | CanonicalType::FixedArray { .. }
            | CanonicalType::SharedSlice { .. }
            | CanonicalType::MutableSlice { .. }
            | CanonicalType::SharedRef { .. }
            | CanonicalType::MutableRef { .. }
            | CanonicalType::PackedVector { .. } => Err(ChiAdmissionError::new(
                ChiAdmissionRule::TypeMismatch,
                origin,
                subject,
            )),
        }
    }

    fn resolve_sum_case(
        &self,
        sum_ty: CanonTypeId,
        case_name: &str,
        origin: ChiOrigin,
        subject: u32,
    ) -> Result<Option<CanonTypeId>, ChiAdmissionError> {
        match self.arena.get(sum_ty) {
            CanonicalType::LocalNominal { decl_index } => {
                let decl = self.view.local_nominals[decl_index as usize];
                if decl.kind != ChiNominalKind::Sum {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::TypeMismatch,
                        origin,
                        subject,
                    ));
                }
                let cases = decl
                    .cases
                    .checked_slice(self.view.sum_cases)
                    .expect("validated local sum cases");
                for sum_case in cases {
                    if self.view.str_text(sum_case.name) == Some(case_name) {
                        return match sum_case.payload_type {
                            None => Ok(None),
                            Some(ty_id) => {
                                Ok(Some(self.canon_of_chi_type(ty_id, origin, subject)?))
                            }
                        };
                    }
                }
                Err(ChiAdmissionError::new(
                    ChiAdmissionRule::UnknownSumCase,
                    origin,
                    subject,
                ))
            }
            CanonicalType::HostNominal { host_id } => {
                let host = self
                    .environment
                    .nominal(host_id)
                    .expect("validated host nominal");
                if host.kind != ChiNominalKind::Sum {
                    return Err(ChiAdmissionError::new(
                        ChiAdmissionRule::TypeMismatch,
                        origin,
                        subject,
                    ));
                }
                let cases = host
                    .cases
                    .checked_slice(&self.environment.nominal_cases)
                    .ok_or_else(|| {
                        ChiAdmissionError::new(
                            ChiAdmissionRule::MalformedReceivingEnvironment,
                            origin,
                            subject,
                        )
                    })?;
                for sum_case in cases {
                    if self.environment.str_text(sum_case.name) == Some(case_name) {
                        return match sum_case.payload_type {
                            None => Ok(None),
                            Some(ty_id) => Ok(Some(self.canon_of_host_type(ty_id)?)),
                        };
                    }
                }
                Err(ChiAdmissionError::new(
                    ChiAdmissionRule::UnknownSumCase,
                    origin,
                    subject,
                ))
            }
            CanonicalType::Unit
            | CanonicalType::Scalar { .. }
            | CanonicalType::FixedArray { .. }
            | CanonicalType::SharedSlice { .. }
            | CanonicalType::MutableSlice { .. }
            | CanonicalType::SharedRef { .. }
            | CanonicalType::MutableRef { .. }
            | CanonicalType::PackedVector { .. } => Err(ChiAdmissionError::new(
                ChiAdmissionRule::TypeMismatch,
                origin,
                subject,
            )),
        }
    }
}

#[inline]
fn is_valid_simd_vector(element: ChiScalarType, lanes: u16) -> bool {
    element.is_simd_element() && (2..=64).contains(&lanes) && lanes.is_power_of_two()
}
