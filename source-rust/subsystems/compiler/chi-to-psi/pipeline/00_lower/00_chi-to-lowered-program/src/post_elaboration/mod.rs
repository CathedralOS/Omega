// Frontend-free post-elaboration passes: layouts/theorems, envelopes/reach,
// services/primitives, provider contracts/selections, post-storage, proof scope,
// and declaration-form lowering.

pub(crate) mod activation_publish;
pub(crate) mod callbacks_publish;
pub(crate) mod conformers_publish;
pub(crate) mod delegated_boundaries;
pub(crate) mod entry_contracts;
pub(crate) mod envelopes_and_reach;
mod interrupt_helpers;
pub(crate) mod layouts_and_theorems;
pub(crate) mod machine_declarations;
pub(crate) mod native_services_attach;
pub(crate) mod post_storage;
mod private_destinations;
pub(crate) mod proof_scope;
pub(crate) mod provider_contracts;
pub(crate) mod provider_roots;
pub(crate) mod provider_selections;
pub(crate) mod services_and_primitives;
pub(crate) mod views_publish;
pub(crate) mod wasm_attach;

use crate::{Elaboration, Unserved};
use callbacks_publish::{attach_side_table_hosted_process_exit_primitive, prepare_callback_plans};
use chi_internal::handoff::*;
pub use entry_contracts::{
    arrival_integer, attach_side_table_program_entry_contracts,
    build_side_table_entry_arrival_witnesses,
};
pub(crate) use machine_declarations::publish_machine_declarations;
use machine_declarations::{
    attach_single_form_declaration_and_envelope, publish_layout_observation_scalar_applications,
    resolve_side_table_numeric_intrinsic,
};
pub use machine_declarations::{complete_receiver, declared_service_signature};
pub use native_services_attach::attach_native_services;
use post_storage::{apply_post_storage, assemble_post_storage};
use proof_scope::publish_boundary_declaration_contracts;
pub use proof_scope::{ensure_side_table_structural_scalar, populate_side_table_proof_scope};
use provider_contracts::{attach_provider_contracts, attach_provider_policies, provider_contract};
pub use provider_roots::{
    SideTableFinishExtractedOptions, SideTableFinishRequest, finish_extracted_side_table_bodies,
    finish_lowered_side_table_compilation, lower_extracted_declaration_forms,
};
pub use provider_selections::attach_side_table_provider_selections;
use provider_selections::{
    PreparedProviderInputs, prepare_provider_contracts, queue_checked_numeric,
};
use semantic_vocabulary::MachineId;
use services_and_primitives::propagate_boundary_services;
use terminal_check_tables::Checked;

pub(crate) fn indexed_machine_symbol(id: MachineId) -> symbols::SymbolHandle {
    symbols::SymbolHandle::from_parts(id.get() as u32, 1)
}
