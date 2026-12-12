// Bounded recovery for selected-provider bindings and table-field storage.

use super::{Error, Reader, nominal, package};
use crate::encoding::recovery::policy::external::{locator, producer};
use crate::record::{PackagePolicyProviderBinding, PackagePolicyProviderEvaluatedSyscall};

fn table_field_storage(
    reader: &mut Reader<'_>,
) -> Result<Result<build_providers::plans::TableFieldStorage, String>, Error> {
    Ok(super::super::tag!(reader => {
        0 => Ok(build_providers::plans::TableFieldStorage {
            table_application: reader.string()?,
            field_declaration: reader.string()?,
        }),
        1 => Err(reader.string()?),
    }))
}

pub(in crate::encoding::recovery) fn binding(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyProviderBinding, Error> {
    use PackagePolicyProviderBinding as Binding;
    Ok(super::super::tag!(reader => {
        0 => Binding::Syscall {
            number: reader.i64()?,
            evaluated: reader.option(|reader| {
                Ok(PackagePolicyProviderEvaluatedSyscall {
                    target: reader.string()?,
                    producer: producer(reader)?,
                })
            })?,
        },
        1 => Binding::CompilerIntrinsic {
            machine: reader.string()?,
        },
        2 => Binding::VtableSlot {
            index: reader.i64()?,
        },
        3 => Binding::VtableField {
            table: reader.string()?,
            field: reader.string()?,
            table_declaration: nominal(reader)?,
            storage: table_field_storage(reader)?,
        },
        4 => Binding::TableFunction {
            table: reader.string()?,
            field: reader.string()?,
            table_declaration: nominal(reader)?,
            storage: table_field_storage(reader)?,
        },
        5 => Binding::CheckedAdapter {
            machine_identity: reader.string()?,
            machine_package_identity: reader.option(package)?,
        },
        6 => Binding::Import {
            target: reader.string()?,
            locator: locator(reader)?,
            producer: producer(reader)?,
        },
        7 => Binding::FunctionField {
            target: reader.string()?,
            selector: Box::new(semantic_vocabulary::FunctionFieldBinding {
                table: semantic_vocabulary::ParameterDescription {
                    requirement_identity: reader.bytes()?,
                    requirement_application: reader.bytes()?,
                    parameter_identity: reader.bytes()?,
                    qualified_type: reader.bytes()?,
                    declaration_position: reader.u64()?,
                    source_revision: reader.bytes()?,
                },
                field: semantic_vocabulary::FieldInfoDescription {
                    member_identity: reader.bytes()?,
                    case_identity: reader.bytes()?,
                    owner_identity: reader.bytes()?,
                    owner_application: reader.bytes()?,
                    name: reader.bytes()?,
                    qualified_type: reader.bytes()?,
                    declaration_position: reader.u64()?,
                    has_stable_number: reader.boolean()?,
                    is_erased: reader.boolean()?,
                    stable_number: reader.u64()?,
                    source_revision: reader.bytes()?,
                },
            }),
            producer: producer(reader)?,
        },
    }))
}
