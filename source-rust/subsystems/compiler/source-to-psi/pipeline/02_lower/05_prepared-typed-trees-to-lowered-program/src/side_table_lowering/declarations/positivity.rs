// Check stored function domains before proof-only declarations lose their runtime layout.
use super::*;
use syntax_trees::item::{DataDefinition, DataMember};
use typed_trees::side_table::TypeKind;

pub(in super::super) fn check(
    context: &SideTableContext<'_>,
    machine: MachineId,
    owner: u32,
    definition: &DataDefinition,
) -> Checked<bool> {
    let mut recursive_result = false;
    let pool = &context.typed.type_pool;
    let mut pending = Vec::new();
    for member in context.syntax.items.data_members(definition.members) {
        let fields = match member {
            DataMember::Field(field) => std::slice::from_ref(field),
            DataMember::Variant(variant) => {
                context.syntax.items.data_payload_fields(variant.payload)
            }
            DataMember::Retired(_) => continue,
        };
        for field in fields {
            let Some(root) = context.type_reference_type(field.type_reference) else {
                continue;
            };
            pending.push((root.raw(), false));
            // Strict positivity forbids *any* occurrence below a function domain.
            // Crossing a second domain cannot restore positivity.
            while let Some((raw, in_domain)) = pending.pop() {
                let row = TypeId::new(raw)
                    .and_then(|id| pool.row(id))
                    .ok_or_else(|| {
                        refuse(
                            machine,
                            Construct::Machine,
                            Unserved::Type("missing inductive field type"),
                        )
                    })?;
                if in_domain
                    && matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    && row.data_first == owner
                {
                    let mut error = refuse(
                        machine,
                        Construct::Machine,
                        Unserved::Type(
                            "recursive occurrence in a stored function input is not strictly positive",
                        ),
                    );
                    error.source_span = Some(field.name.source_span());
                    return Err(error);
                }
                match row.kind {
                    TypeKind::Machine | TypeKind::Tuple => {
                        let callable = row.kind == TypeKind::Machine;
                        if callable && row.data_third != 0 {
                            if let Some(result) =
                                TypeId::new(row.data_third).and_then(|id| pool.row(id))
                                && result.kind == TypeKind::Data
                                && result.data_first == owner
                            {
                                recursive_result = true;
                            }
                            pending.push((row.data_third, in_domain));
                        }
                        for &argument in pool.arguments_slice(row.data_first, row.data_second) {
                            pending.push((argument, callable || in_domain));
                        }
                    }
                    TypeKind::GenericInstance => {
                        for &argument in pool.arguments_slice(row.data_second, row.data_third) {
                            pending.push((argument, in_domain));
                        }
                    }
                    TypeKind::Array | TypeKind::Reference | TypeKind::Slice => {
                        pending.push((row.data_first, in_domain));
                    }
                    TypeKind::Unit
                    | TypeKind::Bool
                    | TypeKind::Never
                    | TypeKind::Str
                    | TypeKind::Int
                    | TypeKind::Float
                    | TypeKind::UntypedInt
                    | TypeKind::UntypedFloat
                    | TypeKind::Data
                    | TypeKind::GenericParam
                    | TypeKind::MathematicalSort
                    | TypeKind::MathematicalInteger
                    | TypeKind::PolicyInteger
                    | TypeKind::ConstInteger => continue,
                }
            }
        }
    }
    Ok(recursive_result)
}
