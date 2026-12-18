// Support for `origins::bodies`: resolves nested structural call arguments
// through whole-place borrows (including elided shared copies) to build the
// expected `Place` table for leaf-expansion checks.
use super::super::super::bindings::expansions::Place;
use super::super::super::retained::{check_copy_interval, whole_place};
use super::super::super::visits::{X86_ARGUMENTS, field, list};
use super::branches::call_site;
use terminal_psi::{
    ByteSequenceCarrier, OperationKind, StructuralAccess, StructuralTypeShape, TerminalMachine,
    TerminalModule,
};

pub(super) fn inputs(
    module: &TerminalModule,
    root: &TerminalMachine,
    outer: u64,
    helper: &TerminalMachine,
    inner: u64,
    leaf: &TerminalMachine,
    arguments: &str,
) -> Option<Vec<Place>> {
    let (caller, node) = call_site(root, outer)?;
    let call = caller.operations[node].module_invocation()?;
    let (body, index) = call_site(helper, inner)?;
    let nested = body.operations[index].module_invocation()?;
    let selected = list(arguments)
        .filter(|item| item.starts_with("Structural { "))
        .collect::<Vec<_>>();
    if call.callee != helper.id
        || nested.callee != leaf.id
        || call.structural_arguments.len() != helper.structural_parameters.len()
        || selected.len() != helper.structural_parameters.len()
        || nested.structural_arguments.len() != leaf.structural_parameters.len()
    {
        return None;
    }
    let mut places = Vec::new();
    for (slot, (actual, formal)) in nested
        .structural_arguments
        .iter()
        .zip(&leaf.structural_parameters)
        .enumerate()
    {
        if !actual.path.is_empty()
            || actual.access != formal.access
            || helper.structural_place_type(actual.place) != Some(formal.structural_type)
        {
            return None;
        }
        let mut parent = whole_place(module, helper, actual.place);
        if let Some((copy, _)) = helper.producing_operation(parent) {
            let OperationKind::StructuralLeafCopy { source, path } = &copy.kind else {
                return None;
            };
            if !path.is_empty() || actual.access != StructuralAccess::SharedBorrow {
                return None;
            }
            check_copy_interval(module, helper, &body.operations[..index], copy);
            parent = whole_place(module, helper, *source);
        }
        let position = helper
            .structural_parameters
            .iter()
            .position(|parameter| parameter.place == parent)?;
        let parameter = &helper.structural_parameters[position];
        let supplied = &call.structural_arguments[position];
        if parameter.structural_type != formal.structural_type
            || parameter.access != formal.access
            || !supplied.path.is_empty()
            || supplied.access != parameter.access
        {
            return None;
        }
        let home = whole_place(module, root, supplied.place);
        let (writer, kind) = root.producing_operation(home)?;
        if kind != parameter.structural_type || writer.result.as_structural()?.place != home {
            return None;
        }
        let target = field(selected[position], "target: ");
        if field(target, "access: ") != format!("{:?}", supplied.access)
            || field(target, "structural_type: ") != format!("{kind:?}")
            || field(target, "place: ") != format!("{home:?}")
            || field(target, "source: ")
                != format!("StructuralHome {{ psi_operation: {:?} }}", writer.id)
            || field(target, "source_byte_offset: ") != "0"
            || field(target, "path: ") != "[]"
            || field(target, "indices: ") != "[]"
        {
            return None;
        }
        let shape = field(target, "shape: ");
        let size = field(shape, "byte_size: ").parse().ok()?;
        let alignment = field(shape, "alignment: ").parse().ok()?;
        let view = matches!(
            module.structural_type(kind)?.shape,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
        );
        let image = matches!(writer.kind, OperationKind::EstablishScalarArray { .. })
            && supplied.access == StructuralAccess::SharedBorrow;
        let (_, register) = X86_ARGUMENTS.get(leaf.parameters.len() + slot)?;
        places.push(Place {
            slot,
            register: *register,
            formal: formal.place.get(),
            parent: parent.get(),
            home: home.get(),
            writer: writer.id.get(),
            size,
            alignment,
            view,
            image,
        });
    }
    Some(places)
}
