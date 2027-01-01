//! Receiving compilation environment against which external Chi imports,
//! host fields, services, and requirement slots are resolved.

use chi::{
    ChiBorrowMode, ChiCrashCause, ChiMultiplicity, ChiNominalKind, ChiOverflowPolicy, ChiRange,
    ChiScalarType, ChiSecrecy, ChiStrId, ResolvedHostMachineId, ResolvedHostNominalId, StringPool,
};

/// 1-based dense handle into [`ReceivingEnvironment::types`] (`0 = NONE`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(transparent)]
pub struct HostTypeId(pub u32);

impl HostTypeId {
    pub const NONE: Self = Self(0);

    #[inline]
    pub const fn index(self) -> Option<usize> {
        if self.0 == 0 {
            None
        } else {
            Some((self.0 - 1) as usize)
        }
    }
}

/// Host value type registered in a [`ReceivingEnvironment`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HostType {
    Unit,
    Scalar {
        scalar: ChiScalarType,
        secrecy: ChiSecrecy,
        policy: ChiOverflowPolicy,
    },
    FixedArray {
        element: HostTypeId,
        length: u64,
    },
    SharedSlice {
        element: HostTypeId,
    },
    MutableSlice {
        element: HostTypeId,
    },
    SharedRef {
        target: HostTypeId,
    },
    MutableRef {
        target: HostTypeId,
    },
    HostNominal {
        nominal_id: ResolvedHostNominalId,
    },
    PackedVector {
        element: ChiScalarType,
        lanes: u16,
        secrecy: ChiSecrecy,
    },
}

/// One field on a host nominal record declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct HostRecordField {
    pub name: ChiStrId,
    pub field_type: HostTypeId,
    pub is_public: bool,
}

/// One case on a host nominal sum declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct HostSumCase {
    pub name: ChiStrId,
    pub payload_type: Option<HostTypeId>,
}

/// Host nominal declaration owned by the receiving compilation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct HostNominalDecl {
    pub id: ResolvedHostNominalId,
    pub package_name: ChiStrId,
    pub module_path: ChiStrId,
    pub declaration_name: ChiStrId,
    /// Slice into `ReceivingEnvironment::type_arg_ids`.
    pub type_args: ChiRange,
    pub kind: ChiNominalKind,
    pub multiplicity: ChiMultiplicity,
    pub is_visible: bool,
    pub is_stale: bool,
    /// Slice into `ReceivingEnvironment::nominal_fields`.
    pub fields: ChiRange,
    /// Slice into `ReceivingEnvironment::nominal_cases`.
    pub cases: ChiRange,
}

/// One parameter on a visible host machine or requirement slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct HostParameter {
    pub name: ChiStrId,
    pub param_type: HostTypeId,
    pub borrow_mode: ChiBorrowMode,
}

/// Visible host helper machine or Build-admitted requirement slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct HostMachineDecl {
    pub id: ResolvedHostMachineId,
    pub package_name: ChiStrId,
    pub module_path: ChiStrId,
    pub declaration_name: ChiStrId,
    pub is_requirement_slot: bool,
    pub is_visible: bool,
    pub is_build_admitted: bool,
    pub grants_declassification: bool,
    /// Slice into `ReceivingEnvironment::parameters`.
    pub parameters: ChiRange,
    pub return_type: HostTypeId,
    /// Slice into `ReceivingEnvironment::reach_names`.
    pub reaches: ChiRange,
    /// Slice into `ReceivingEnvironment::crash_causes`.
    pub crashes: ChiRange,
}

/// Descriptor for registering a host nominal record in [`ReceivingEnvironment`].
#[derive(Debug, Clone, Copy)]
pub struct HostRecordSpec<'a> {
    pub package_name: &'a str,
    pub module_path: &'a str,
    pub declaration_name: &'a str,
    pub type_args: &'a [HostTypeId],
    pub multiplicity: ChiMultiplicity,
    pub is_visible: bool,
    pub is_stale: bool,
    pub fields: &'a [(&'a str, HostTypeId, bool)],
}

/// Descriptor for registering a host nominal sum in [`ReceivingEnvironment`].
#[derive(Debug, Clone, Copy)]
pub struct HostSumSpec<'a> {
    pub package_name: &'a str,
    pub module_path: &'a str,
    pub declaration_name: &'a str,
    pub type_args: &'a [HostTypeId],
    pub multiplicity: ChiMultiplicity,
    pub is_visible: bool,
    pub is_stale: bool,
    pub cases: &'a [(&'a str, Option<HostTypeId>)],
}

/// Descriptor for registering a host helper machine or requirement slot.
#[derive(Debug, Clone, Copy)]
pub struct HostMachineSpec<'a> {
    pub package_name: &'a str,
    pub module_path: &'a str,
    pub declaration_name: &'a str,
    pub is_requirement_slot: bool,
    pub is_visible: bool,
    pub is_build_admitted: bool,
    pub grants_declassification: bool,
    pub parameters: &'a [(&'a str, HostTypeId, ChiBorrowMode)],
    pub return_type: HostTypeId,
    pub reaches: &'a [&'a str],
    pub crashes: &'a [ChiCrashCause],
}

/// Receiving compilation's visible host declarations, helper signatures, and
/// Build-admitted requirement slots/services.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReceivingEnvironment {
    fingerprint: u64,
    pub(crate) strings: StringPool,
    pub(crate) types: Vec<HostType>,
    pub(crate) nominals: Vec<HostNominalDecl>,
    pub(crate) type_arg_ids: Vec<HostTypeId>,
    pub(crate) nominal_fields: Vec<HostRecordField>,
    pub(crate) nominal_cases: Vec<HostSumCase>,
    pub(crate) machines: Vec<HostMachineDecl>,
    pub(crate) parameters: Vec<HostParameter>,
    pub(crate) reach_names: Vec<ChiStrId>,
    pub(crate) crash_causes: Vec<ChiCrashCause>,
    pub(crate) admitted_services: Vec<ChiStrId>,
}

impl Default for ReceivingEnvironment {
    fn default() -> Self {
        Self::new()
    }
}

impl ReceivingEnvironment {
    pub fn new() -> Self {
        Self {
            fingerprint: 0xcbf2_9ce4_8422_2325,
            strings: StringPool::new(),
            types: Vec::new(),
            nominals: Vec::new(),
            type_arg_ids: Vec::new(),
            nominal_fields: Vec::new(),
            nominal_cases: Vec::new(),
            machines: Vec::new(),
            parameters: Vec::new(),
            reach_names: Vec::new(),
            crash_causes: Vec::new(),
            admitted_services: Vec::new(),
        }
    }

    #[inline]
    pub fn fingerprint(&self) -> u64 {
        self.fingerprint
    }

    #[inline]
    pub fn str_text(&self, id: ChiStrId) -> Option<&str> {
        self.strings.get(id)
    }

    #[inline]
    pub fn nominal(&self, id: ResolvedHostNominalId) -> Option<&HostNominalDecl> {
        self.nominals.get(id.0 as usize)
    }

    #[inline]
    pub fn machine(&self, id: ResolvedHostMachineId) -> Option<&HostMachineDecl> {
        self.machines.get(id.0 as usize)
    }

    #[inline]
    pub fn host_type(&self, id: HostTypeId) -> Option<HostType> {
        self.types.get(id.index()?).copied()
    }

    #[inline]
    pub fn nominal_fields(&self, decl: &HostNominalDecl) -> Option<&[HostRecordField]> {
        decl.fields.checked_slice(&self.nominal_fields)
    }

    #[inline]
    pub fn nominal_cases(&self, decl: &HostNominalDecl) -> Option<&[HostSumCase]> {
        decl.cases.checked_slice(&self.nominal_cases)
    }

    #[inline]
    pub fn machine_parameters(&self, decl: &HostMachineDecl) -> Option<&[HostParameter]> {
        decl.parameters.checked_slice(&self.parameters)
    }

    #[inline]
    pub fn machine_reaches(&self, decl: &HostMachineDecl) -> Option<&[ChiStrId]> {
        decl.reaches.checked_slice(&self.reach_names)
    }

    #[inline]
    pub fn machine_crashes(&self, decl: &HostMachineDecl) -> Option<&[ChiCrashCause]> {
        decl.crashes.checked_slice(&self.crash_causes)
    }

    #[inline]
    pub fn is_service_admitted(&self, service_name: &str) -> bool {
        self.admitted_services
            .iter()
            .any(|&id| self.strings.get(id) == Some(service_name))
    }

    pub fn admit_service(&mut self, service_name: &str) {
        let name_id = self.strings.intern(service_name);
        if !self.admitted_services.contains(&name_id) {
            self.admitted_services.push(name_id);
        }
        self.mix_bytes(b"service");
        self.mix_bytes(service_name.as_bytes());
    }

    pub fn add_type(&mut self, host_type: HostType) -> HostTypeId {
        self.types.push(host_type);
        let id = HostTypeId(
            u32::try_from(self.types.len()).expect("ReceivingEnvironment types exceeded u32"),
        );
        self.mix_u64(u64::from(id.0));
        id
    }

    pub fn ty_unit(&mut self) -> HostTypeId {
        self.add_type(HostType::Unit)
    }

    pub fn ty_scalar(
        &mut self,
        scalar: ChiScalarType,
        secrecy: ChiSecrecy,
        policy: ChiOverflowPolicy,
    ) -> HostTypeId {
        self.add_type(HostType::Scalar {
            scalar,
            secrecy,
            policy,
        })
    }

    pub fn ty_public_scalar(&mut self, scalar: ChiScalarType) -> HostTypeId {
        self.ty_scalar(scalar, ChiSecrecy::Public, ChiOverflowPolicy::Exact)
    }

    pub fn ty_fixed_array(&mut self, element: HostTypeId, length: u64) -> HostTypeId {
        self.add_type(HostType::FixedArray { element, length })
    }

    pub fn ty_shared_slice(&mut self, element: HostTypeId) -> HostTypeId {
        self.add_type(HostType::SharedSlice { element })
    }

    pub fn ty_mutable_slice(&mut self, element: HostTypeId) -> HostTypeId {
        self.add_type(HostType::MutableSlice { element })
    }

    pub fn ty_shared_ref(&mut self, target: HostTypeId) -> HostTypeId {
        self.add_type(HostType::SharedRef { target })
    }

    pub fn ty_mutable_ref(&mut self, target: HostTypeId) -> HostTypeId {
        self.add_type(HostType::MutableRef { target })
    }

    pub fn ty_host_nominal(&mut self, nominal_id: ResolvedHostNominalId) -> HostTypeId {
        self.add_type(HostType::HostNominal { nominal_id })
    }

    pub fn ty_packed_vector(
        &mut self,
        element: ChiScalarType,
        lanes: u16,
        secrecy: ChiSecrecy,
    ) -> HostTypeId {
        self.add_type(HostType::PackedVector {
            element,
            lanes,
            secrecy,
        })
    }

    pub fn register_record(&mut self, spec: HostRecordSpec<'_>) -> ResolvedHostNominalId {
        let package_id = self.strings.intern(spec.package_name);
        let module_id = self.strings.intern(spec.module_path);
        let decl_id = self.strings.intern(spec.declaration_name);
        let type_args_start = u32::try_from(self.type_arg_ids.len())
            .expect("ReceivingEnvironment type_arg_ids exceeded u32");
        self.type_arg_ids.extend_from_slice(spec.type_args);
        let type_args = ChiRange::new(
            type_args_start,
            u32::try_from(spec.type_args.len()).expect("Host nominal type_args exceeded u32"),
        );
        let fields_start = u32::try_from(self.nominal_fields.len())
            .expect("ReceivingEnvironment nominal_fields exceeded u32");
        for &(field_name, field_type, is_public) in spec.fields {
            let field_name_id = self.strings.intern(field_name);
            self.nominal_fields.push(HostRecordField {
                name: field_name_id,
                field_type,
                is_public,
            });
        }
        let fields = ChiRange::new(
            fields_start,
            u32::try_from(spec.fields.len()).expect("Host record field count exceeded u32"),
        );
        let id = ResolvedHostNominalId(
            u32::try_from(self.nominals.len()).expect("ReceivingEnvironment nominals exceeded u32"),
        );
        self.nominals.push(HostNominalDecl {
            id,
            package_name: package_id,
            module_path: module_id,
            declaration_name: decl_id,
            type_args,
            kind: ChiNominalKind::Record,
            multiplicity: spec.multiplicity,
            is_visible: spec.is_visible,
            is_stale: spec.is_stale,
            fields,
            cases: ChiRange::EMPTY,
        });
        self.mix_bytes(b"record");
        self.mix_bytes(spec.package_name.as_bytes());
        self.mix_bytes(spec.module_path.as_bytes());
        self.mix_bytes(spec.declaration_name.as_bytes());
        self.mix_u64(u64::from(id.0));
        id
    }

    pub fn register_sum(&mut self, spec: HostSumSpec<'_>) -> ResolvedHostNominalId {
        let package_id = self.strings.intern(spec.package_name);
        let module_id = self.strings.intern(spec.module_path);
        let decl_id = self.strings.intern(spec.declaration_name);
        let type_args_start = u32::try_from(self.type_arg_ids.len())
            .expect("ReceivingEnvironment type_arg_ids exceeded u32");
        self.type_arg_ids.extend_from_slice(spec.type_args);
        let type_args = ChiRange::new(
            type_args_start,
            u32::try_from(spec.type_args.len()).expect("Host nominal type_args exceeded u32"),
        );
        let cases_start = u32::try_from(self.nominal_cases.len())
            .expect("ReceivingEnvironment nominal_cases exceeded u32");
        for &(case_name, payload_type) in spec.cases {
            let case_name_id = self.strings.intern(case_name);
            self.nominal_cases.push(HostSumCase {
                name: case_name_id,
                payload_type,
            });
        }
        let cases = ChiRange::new(
            cases_start,
            u32::try_from(spec.cases.len()).expect("Host sum case count exceeded u32"),
        );
        let id = ResolvedHostNominalId(
            u32::try_from(self.nominals.len()).expect("ReceivingEnvironment nominals exceeded u32"),
        );
        self.nominals.push(HostNominalDecl {
            id,
            package_name: package_id,
            module_path: module_id,
            declaration_name: decl_id,
            type_args,
            kind: ChiNominalKind::Sum,
            multiplicity: spec.multiplicity,
            is_visible: spec.is_visible,
            is_stale: spec.is_stale,
            fields: ChiRange::EMPTY,
            cases,
        });
        self.mix_bytes(b"sum");
        self.mix_bytes(spec.package_name.as_bytes());
        self.mix_bytes(spec.module_path.as_bytes());
        self.mix_bytes(spec.declaration_name.as_bytes());
        self.mix_u64(u64::from(id.0));
        id
    }

    pub fn register_machine(&mut self, spec: HostMachineSpec<'_>) -> ResolvedHostMachineId {
        let package_id = self.strings.intern(spec.package_name);
        let module_id = self.strings.intern(spec.module_path);
        let decl_id = self.strings.intern(spec.declaration_name);
        let params_start = u32::try_from(self.parameters.len())
            .expect("ReceivingEnvironment parameters exceeded u32");
        for &(param_name, param_type, borrow_mode) in spec.parameters {
            let param_name_id = self.strings.intern(param_name);
            self.parameters.push(HostParameter {
                name: param_name_id,
                param_type,
                borrow_mode,
            });
        }
        let parameters = ChiRange::new(
            params_start,
            u32::try_from(spec.parameters.len()).expect("Host machine params exceeded u32"),
        );
        let reaches_start = u32::try_from(self.reach_names.len())
            .expect("ReceivingEnvironment reach_names exceeded u32");
        for &reach_name in spec.reaches {
            let reach_id = self.strings.intern(reach_name);
            self.reach_names.push(reach_id);
        }
        let reaches = ChiRange::new(
            reaches_start,
            u32::try_from(spec.reaches.len()).expect("Host machine reaches exceeded u32"),
        );
        let crashes_start = u32::try_from(self.crash_causes.len())
            .expect("ReceivingEnvironment crash_causes exceeded u32");
        self.crash_causes.extend_from_slice(spec.crashes);
        let crashes = ChiRange::new(
            crashes_start,
            u32::try_from(spec.crashes.len()).expect("Host machine crashes exceeded u32"),
        );
        let id = ResolvedHostMachineId(
            u32::try_from(self.machines.len()).expect("ReceivingEnvironment machines exceeded u32"),
        );
        self.machines.push(HostMachineDecl {
            id,
            package_name: package_id,
            module_path: module_id,
            declaration_name: decl_id,
            is_requirement_slot: spec.is_requirement_slot,
            is_visible: spec.is_visible,
            is_build_admitted: spec.is_build_admitted,
            grants_declassification: spec.grants_declassification,
            parameters,
            return_type: spec.return_type,
            reaches,
            crashes,
        });
        self.mix_bytes(b"machine");
        self.mix_bytes(spec.package_name.as_bytes());
        self.mix_bytes(spec.module_path.as_bytes());
        self.mix_bytes(spec.declaration_name.as_bytes());
        self.mix_u64(u64::from(id.0));
        id
    }

    fn mix_bytes(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.fingerprint ^= u64::from(byte);
            self.fingerprint = self.fingerprint.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }

    fn mix_u64(&mut self, value: u64) {
        self.mix_bytes(&value.to_le_bytes());
    }
}
