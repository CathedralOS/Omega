//! Write the same canonical plan and service-schema bytes for hashing and retention.

use crate::plans::{ProviderBinding, ProviderIdentityTable};

pub(super) const PROVIDER_PLAN_DOMAIN: &[u8] = b"omega.provider-plan.blake3.v8\0";

pub(crate) struct ProviderPlanDigestEncoder(wire::crypto::blake3::Hasher, Option<Vec<u8>>);

impl ProviderPlanDigestEncoder {
    pub(super) fn byte(&mut self, value: u8) {
        self.raw(&[value]);
    }

    fn bool(&mut self, value: bool) {
        self.byte(u8::from(value));
    }

    pub(super) fn len(&mut self, value: usize) {
        self.raw(&(value as u64).to_le_bytes());
    }

    pub(super) fn u64(&mut self, value: u64) {
        self.raw(&value.to_le_bytes());
    }

    fn i64(&mut self, value: i64) {
        self.raw(&value.to_le_bytes());
    }

    fn bytes(&mut self, bytes: &[u8]) {
        self.len(bytes.len());
        self.raw(bytes);
    }

    pub(super) fn string(&mut self, value: &str) {
        self.bytes(value.as_bytes());
    }

    fn raw(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
        if let Some(preimage) = &mut self.1 {
            preimage.extend_from_slice(bytes);
        }
    }
}

impl service_surface::ServiceContractSink for ProviderPlanDigestEncoder {
    fn service_contract_bytes(&mut self, bytes: &[u8]) {
        self.raw(bytes);
    }
}

impl ProviderPlanDigestEncoder {
    pub(crate) fn for_provider_plan() -> Self {
        let mut digest = wire::crypto::blake3::Hasher::new();
        digest.update(PROVIDER_PLAN_DOMAIN);
        Self(digest, None)
    }

    pub(crate) fn for_provider_plan_preimage() -> Self {
        let mut encoder = Self(
            wire::crypto::blake3::Hasher::new(),
            Some(Vec::with_capacity(256)),
        );
        encoder.raw(PROVIDER_PLAN_DOMAIN);
        encoder
    }

    pub(crate) fn finish_preimage(self) -> Vec<u8> {
        self.1.expect("preimage encoder")
    }

    pub(crate) fn for_service_schema() -> Self {
        let mut digest = wire::crypto::blake3::Hasher::new();
        digest.update(b"omega.service-schema.blake3.v10\0");
        Self(digest, None)
    }

    #[cfg(test)]
    pub(crate) fn for_service_schema_preimage() -> Self {
        let mut encoder = Self::for_service_schema();
        encoder.1 = Some(b"omega.service-schema.blake3.v10\0".to_vec());
        encoder
    }

    pub(crate) fn finish(self) -> [u8; 32] {
        self.0.finalize().into()
    }

    pub(crate) fn package_identity(
        &mut self,
        identity: Option<semantic_vocabulary::PackageKeyIdentity>,
    ) {
        match identity {
            Some(identity) => {
                self.byte(1);
                self.raw(&identity.digest());
            }
            None => self.byte(0),
        }
    }

    pub(crate) fn calling_applications(&mut self, calling: &[&super::ServiceCallingApplication]) {
        self.len(calling.len());
        for application in calling {
            self.string(&application.abi.requirement_identity);
            self.string(&application.abi.declaring_application);
            self.len(application.abi.operands.len());
            for operand in &application.abi.operands {
                self.u64(u64::from(operand.ordinal));
                self.byte(operand.kind as u8);
                self.string(&operand.identity);
            }
            self.u64(application.plan.report_fingerprint);
            self.bytes(&application.plan.commitment.as_bytes());
        }
    }

    pub(crate) fn provider_binding(
        &mut self,
        binding: &ProviderBinding,
        identities: &ProviderIdentityTable,
    ) {
        match binding {
            ProviderBinding::Import { evaluated } => {
                let locator = evaluated.locator();
                self.byte(0);
                self.string(locator.target().target_name());
                match locator.locator() {
                    target::ForeignLocatorCandidate::PeByName { library, export } => {
                        self.byte(0);
                        self.bytes(library);
                        self.bytes(export);
                    }
                    target::ForeignLocatorCandidate::PeByOrdinal { library, ordinal } => {
                        self.byte(1);
                        self.bytes(library);
                        self.raw(&ordinal.to_le_bytes());
                    }
                    target::ForeignLocatorCandidate::ElfVersioned {
                        object,
                        symbol,
                        version,
                    } => {
                        self.byte(2);
                        self.bytes(object);
                        self.bytes(symbol);
                        self.bytes(version);
                    }
                    target::ForeignLocatorCandidate::MachODylibSymbol {
                        install_name,
                        symbol,
                    } => {
                        self.byte(3);
                        self.bytes(install_name);
                        self.bytes(symbol);
                    }
                    target::ForeignLocatorCandidate::WasmImport { module, name } => {
                        self.byte(4);
                        self.bytes(module);
                        self.bytes(name);
                    }
                }
                self.bytes(&evaluated.receipt().identity_digest());
            }
            ProviderBinding::FunctionField { evaluated } => {
                self.byte(8);
                self.string(evaluated.target().target_name());
                self.bytes(&evaluated.selector().identity_digest());
                self.bytes(&evaluated.receipt().identity_digest());
            }
            ProviderBinding::Syscall { number } => {
                self.byte(2);
                self.i64(*number);
            }
            ProviderBinding::CompilerIntrinsic { machine } => {
                self.byte(3);
                self.string(machine);
            }
            ProviderBinding::VtableSlot { index } => {
                self.byte(4);
                self.i64(*index);
            }
            ProviderBinding::VtableField {
                table,
                field,
                storage,
            } => {
                self.byte(5);
                self.string(table);
                self.string(field);
                self.table_field_storage(storage);
            }
            ProviderBinding::TableFunction {
                table,
                field,
                storage,
            } => {
                self.byte(6);
                self.string(table);
                self.string(field);
                self.table_field_storage(storage);
            }
            ProviderBinding::CheckedAdapter {
                machine_identity,
                machine_package_identity,
            } => {
                self.byte(7);
                self.string(identities.text(*machine_identity));
                self.package_identity(*machine_package_identity);
            }
        }
    }

    fn table_field_storage(&mut self, storage: &Result<super::TableFieldStorage, String>) {
        self.bool(storage.is_ok());
        match storage {
            Ok(storage) => {
                self.string(&storage.table_application);
                self.string(&storage.field_declaration);
            }
            Err(reason) => self.string(reason),
        }
    }
}
