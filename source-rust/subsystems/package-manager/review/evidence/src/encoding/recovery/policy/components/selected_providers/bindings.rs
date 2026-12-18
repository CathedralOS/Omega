// Bounded recovery of selected-provider target bindings and function-field selectors.

use super::{Error, Reader, package};
use crate::encoding::recovery::policy::external::{locator, producer};
use crate::record::{PackagePolicyProviderBinding, PackagePolicyProviderEvaluatedSyscall};

// @Volatile: tags 2, 3, and 4 are retired provider binding encodings and must keep rejecting with `InvalidTag`.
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encoding::PackagePolicyRecoveryLimits;

    #[test]
    fn retired_provider_binding_tags_reject_with_invalid_tag() {
        for tag in [2u8, 3u8, 4u8, 8u8] {
            let bytes = [tag];
            let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
            assert_eq!(binding(&mut reader), Err(Error::InvalidTag));
        }
    }
}
