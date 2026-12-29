//! Translate admitted call backing into target storage coordinates.
use super::LoweringError;
use semantic_vocabulary::{MachineId, PlaceId};
use target_operations::TargetDescriptorOrigin;
use terminal_semantics::descriptor_results::DescriptorCallOrigin;

pub(super) fn project(
    machine: MachineId,
    result: PlaceId,
    origin: DescriptorCallOrigin,
) -> Result<TargetDescriptorOrigin, LoweringError> {
    Ok(match origin {
        DescriptorCallOrigin::Empty => TargetDescriptorOrigin::Empty,
        DescriptorCallOrigin::Literal { machine, place } => {
            TargetDescriptorOrigin::Literal { machine, place }
        }
        DescriptorCallOrigin::Argument { source, projection } => {
            let projection = projection.without_runtime_coordinates();
            TargetDescriptorOrigin::Argument {
                source: terminal_psi::StructuralArgument {
                    place: source,
                    path: (projection.path).into(),
                    access: terminal_psi::StructuralAccess::SharedBorrow,
                },
                exact: projection.exact,
                indirect: projection.indirect,
            }
        }
        DescriptorCallOrigin::NativeAddress { .. }
        | DescriptorCallOrigin::Invocation { .. }
        | DescriptorCallOrigin::AccessFormation { .. } => {
            return Err(LoweringError::DescriptorCallOrigins {
                machine,
                result,
                reason: "call result backing has no supported storage origin",
            });
        }
    })
}
