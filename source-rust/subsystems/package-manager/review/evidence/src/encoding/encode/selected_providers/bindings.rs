// Encodes selected-provider binding mechanisms (function fields, syscalls,
// compiler intrinsics, checked adapters, and imports) for `selected_providers`.

use super::{Encoder, PackageReviewEncodingError};
use crate::encoding::encode::values::external_policy::{encode_locator, encode_producer};
use crate::record::PackagePolicyProviderBinding;

// @Volatile: binding variant tags (`0, 1, 5, 6, 7`) have gaps from retired
// variants and must stay in sync with existing baselines and `decode`.
pub(in crate::encoding) fn binding(
    encoder: &mut Encoder,
    binding: &PackagePolicyProviderBinding,
) -> Result<(), PackageReviewEncodingError> {
    match binding {
        PackagePolicyProviderBinding::FunctionField {
            target,
            selector,
            producer,
        } => {
            encoder.tag("function_field", 7);
            encoder.string_field("target", target)?;
            encoder.field("table", |encoder| {
                let table = &selector.table;
                encoder.field("requirement_identity", |encoder| {
                    encoder.bytes(&table.requirement_identity)
                })?;
                encoder.field("requirement_application", |encoder| {
                    encoder.bytes(&table.requirement_application)
                })?;
                encoder.field("parameter_identity", |encoder| {
                    encoder.bytes(&table.parameter_identity)
                })?;
                encoder.field("qualified_type", |encoder| {
                    encoder.bytes(&table.qualified_type)
                })?;
                encoder.u64_field("declaration_position", table.declaration_position)?;
                encoder.field("source_revision", |encoder| {
                    encoder.bytes(&table.source_revision)
                })?;
                Ok(())
            })?;
            encoder.field("field", |encoder| {
                let field = &selector.field;
                encoder.field("member_identity", |encoder| {
                    encoder.bytes(&field.member_identity)
                })?;
                encoder.field("case_identity", |encoder| {
                    encoder.bytes(&field.case_identity)
                })?;
                encoder.field("owner_identity", |encoder| {
                    encoder.bytes(&field.owner_identity)
                })?;
                encoder.field("owner_application", |encoder| {
                    encoder.bytes(&field.owner_application)
                })?;
                encoder.field("name", |encoder| encoder.bytes(&field.name))?;
                encoder.field("qualified_type", |encoder| {
                    encoder.bytes(&field.qualified_type)
                })?;
                encoder.u64_field("declaration_position", field.declaration_position)?;
                encoder.boolean_field("has_stable_number", field.has_stable_number)?;
                encoder.boolean_field("is_erased", field.is_erased)?;
                encoder.u64_field("stable_number", field.stable_number)?;
                encoder.field("source_revision", |encoder| {
                    encoder.bytes(&field.source_revision)
                })?;
                Ok(())
            })?;
            encoder.field_by("producer", producer, encode_producer)?;
        }
        PackagePolicyProviderBinding::Syscall { number, evaluated } => {
            encoder.tag("syscall", 0);
            encoder.i64_field("number", *number)?;
            encoder.field("evaluated", |encoder| {
                encoder.option(evaluated.as_ref(), |encoder, evaluated| {
                    encoder.field("target", |encoder| encoder.string(&evaluated.target))?;
                    encoder.field_by("producer", &evaluated.producer, encode_producer)
                })
            })?;
        }
        PackagePolicyProviderBinding::CompilerIntrinsic { machine } => {
            encoder.tag("compiler_intrinsic", 1);
            encoder.field("machine", |encoder| encoder.string(machine))?;
        }
        PackagePolicyProviderBinding::CheckedAdapter {
            machine_identity,
            machine_package_identity,
        } => {
            encoder.tag("checked_adapter", 5);
            encoder.string_field("machine_identity", machine_identity)?;
            encoder.optional_package_identity_field(
                "machine_package_identity",
                *machine_package_identity,
            )?;
        }
        PackagePolicyProviderBinding::Import {
            target,
            locator,
            producer,
        } => {
            encoder.tag("import", 6);
            encoder.field("target", |encoder| encoder.string(target))?;
            encoder.field("locator", |encoder| encode_locator(encoder, locator))?;
            encoder.field("producer", |encoder| encode_producer(encoder, producer))?;
        }
    }
    Ok(())
}
