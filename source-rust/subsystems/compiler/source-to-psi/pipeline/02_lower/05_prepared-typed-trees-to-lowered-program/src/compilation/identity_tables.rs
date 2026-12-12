/*
The Identity table of each generic check form with const record parameters
(`terminal_check_tables::mathematics::IdentityTable`).

Stage 06 proves an Identity goal of a generic machine in the kernel. Beyond
the machine's own inputs, what such a goal names is the same in every
obligation of the form: the abstract carriers, the trait operations of its
const record parameters and the laws those parameters' traits state. This
reader collects them once per form, so stage 06 declares and checks them once
and each obligation adds only what it names of its own inputs.

The operations are the ones the clause reader applied, which each record
parameter's binding keeps with the carriers they were read at
(`StaticRecordBinding::applied`). The laws are the `ensures` equalities of
the machines that stand for the records' law requirements in the form's
module. A law is written over its own formals, structural formals first and
then scalar ones, which is the order in which a citation supplies them. A law
that requires something, or whose equality names anything of a formal but
the whole value, stays out of the table, and stage 06 refuses a citation of
it.
*/

use semantic_vocabulary::{
    ClauseCarrier, ClauseIdentity, ClauseOperand, MachineId, Proposition, ScalarTerm,
};
use terminal_check_tables::compilation::GenericForms;
use terminal_check_tables::mathematics::{IdentityLaw, IdentityOperation, IdentityTable};
use terminal_check_tables::program::Elaboration;
use terminal_psi::MachineContract;

/// The Identity table of every check form in `forms` that has const record
/// parameters.
pub(crate) fn of_forms(forms: &[GenericForms]) -> Vec<IdentityTable> {
    let mut tables = Vec::new();
    for (declaration, generic) in forms.iter().enumerate() {
        let Ok(elaborations) = &generic.forms else {
            continue;
        };
        for (form, elaboration) in elaborations.iter().enumerate() {
            let (Ok(declaration), Ok(form)) = (u32::try_from(declaration), u32::try_from(form))
            else {
                continue;
            };
            tables.extend(of_form(elaboration, (declaration, form)));
        }
    }
    tables
}

fn of_form(elaboration: &Elaboration, form: (u32, u32)) -> Option<IdentityTable> {
    if !elaboration
        .static_schemas
        .iter()
        .any(|schema| !schema.bindings.is_empty())
    {
        return None;
    }
    let mut table = IdentityTable {
        form,
        suppliers: Vec::new(),
        carriers: Vec::new(),
        operations: Vec::new(),
        laws: Vec::new(),
    };
    let mut instances = Vec::new();
    for binding in elaboration
        .static_schemas
        .iter()
        .flat_map(|schema| &schema.bindings)
    {
        if !table.suppliers.contains(&binding.parameter) {
            table.suppliers.push(binding.parameter);
        }
        for applied in &binding.applied {
            operation(&mut table, applied.clone());
        }
        instances.extend(binding.members.iter().flat_map(|member| {
            member
                .instances
                .iter()
                .map(|instance| (instance.machine, binding.parameter))
        }));
    }
    // A call that forwards this form's binder to a callee's states the
    // callee's clauses over the forwarded binder, so the operations the
    // callee's clauses apply are this binder's operations too.
    if !table.operations.is_empty() {
        let mut renamed = Vec::new();
        for (_, _, from, to) in elaboration.forwarded_binders() {
            renamed.clear();
            for applied in &table.operations {
                if !matches!(
                    applied.declaration,
                    semantic_vocabulary::ClauseDeclaration::Source { supplier, .. }
                        if supplier == Some(from)
                ) {
                    continue;
                }
                let mut cloned = applied.clone();
                if let semantic_vocabulary::ClauseDeclaration::Source { supplier, .. } =
                    &mut cloned.declaration
                {
                    *supplier = Some(to);
                }
                renamed.push(cloned);
            }
            for applied in renamed.drain(..) {
                operation(&mut table, applied);
            }
        }
    }
    if instances.len() > 1 {
        let key = |(machine, supplier): &(MachineId, symbols::SymbolHandle)| {
            (*machine, supplier.arena_index(), supplier.generation())
        };
        if !instances.is_sorted_by_key(key) {
            instances.sort_unstable_by_key(key);
        }
        instances.dedup();
    }
    for (instance, supplier) in instances {
        let Some(contract) = elaboration
            .module
            .invocation_machine_contract(instance, None)
        else {
            continue;
        };
        if !contract.requires.is_empty() {
            continue;
        }
        for (clause, ensured) in contract.ensures.iter().enumerate() {
            let (Some(identity), Ok(clause)) =
                (identity(&ensured.proposition), u32::try_from(clause))
            else {
                continue;
            };
            let Some(law) = law(instance, clause, Some(supplier), contract, &identity) else {
                continue;
            };
            add_identity(&mut table, &identity);
            for &formal in &law.formals {
                carrier(&mut table, formal);
            }
            table.laws.push(law);
        }
    }
    Some(table)
}

fn identity(proposition: &Proposition) -> Option<ClauseIdentity> {
    match proposition {
        Proposition::DeclarationIdentity(identity) if !identity.is_float_meaning() => {
            flatten_identity(identity)
        }
        Proposition::Equal(left, right)
            if has_declaration_application(left) || has_declaration_application(right) =>
        {
            let mut values = Vec::new();
            let left = lower_scalar_identity_term(left, &mut values)?;
            let right = lower_scalar_identity_term(right, &mut values)?;
            Some(ClauseIdentity {
                values,
                left,
                right,
            })
        }
        _ => None,
    }
}

fn flatten_identity(identity: &ClauseIdentity) -> Option<ClauseIdentity> {
    let mut values = Vec::with_capacity(identity.values.len());
    let mut remap = vec![None; identity.values.len()];
    let left = copy_identity_value(identity, identity.left, &mut values, &mut remap)?;
    let right = copy_identity_value(identity, identity.right, &mut values, &mut remap)?;
    Some(ClauseIdentity {
        values,
        left,
        right,
    })
}

fn copy_identity_value(
    identity: &ClauseIdentity,
    index: u32,
    values: &mut Vec<semantic_vocabulary::ClauseValue>,
    remap: &mut [Option<u32>],
) -> Option<u32> {
    let slot = usize::try_from(index).ok()?;
    if let Some(mapped) = *remap.get(slot)? {
        return Some(mapped);
    }
    let value = identity.values.get(slot)?;
    let mapped = match &value.operand {
        ClauseOperand::Scalar(term @ ScalarTerm::DeclarationApplication { .. }) => {
            lower_scalar_identity_term(term, values)?
        }
        ClauseOperand::Application {
            declaration,
            arguments,
        } => {
            let mut mapped_args = Vec::with_capacity(arguments.len());
            for &argument in arguments {
                mapped_args.push(copy_identity_value(identity, argument, values, remap)?);
            }
            let position = u32::try_from(values.len()).ok()?;
            values.push(semantic_vocabulary::ClauseValue {
                carrier: value.carrier,
                operand: ClauseOperand::Application {
                    declaration: *declaration,
                    arguments: mapped_args,
                },
            });
            position
        }
        ClauseOperand::Construction { case, arguments } => {
            let mut mapped_args = Vec::with_capacity(arguments.len());
            for &argument in arguments {
                mapped_args.push(copy_identity_value(identity, argument, values, remap)?);
            }
            let position = u32::try_from(values.len()).ok()?;
            values.push(semantic_vocabulary::ClauseValue {
                carrier: value.carrier,
                operand: ClauseOperand::Construction {
                    case: *case,
                    arguments: mapped_args,
                },
            });
            position
        }
        ClauseOperand::CaseTest { case, subject } => {
            let subject = copy_identity_value(identity, *subject, values, remap)?;
            let position = u32::try_from(values.len()).ok()?;
            values.push(semantic_vocabulary::ClauseValue {
                carrier: value.carrier,
                operand: ClauseOperand::CaseTest {
                    case: *case,
                    subject,
                },
            });
            position
        }
        operand => {
            let position = u32::try_from(values.len()).ok()?;
            values.push(semantic_vocabulary::ClauseValue {
                carrier: value.carrier,
                operand: operand.clone(),
            });
            position
        }
    };
    remap[slot] = Some(mapped);
    Some(mapped)
}

fn has_declaration_application(term: &ScalarTerm) -> bool {
    matches!(term, ScalarTerm::DeclarationApplication { .. })
}

fn lower_scalar_identity_term(
    term: &ScalarTerm,
    values: &mut Vec<semantic_vocabulary::ClauseValue>,
) -> Option<u32> {
    match term {
        ScalarTerm::DeclarationApplication {
            declaration,
            arguments,
            scalar_type,
        } => {
            let mut lowered_args = Vec::with_capacity(arguments.len());
            for argument in arguments {
                lowered_args.push(lower_scalar_identity_term(argument, values)?);
            }
            let position = u32::try_from(values.len()).ok()?;
            values.push(semantic_vocabulary::ClauseValue {
                carrier: ClauseCarrier::Scalar(*scalar_type),
                operand: ClauseOperand::Application {
                    declaration: *declaration,
                    arguments: lowered_args,
                },
            });
            Some(position)
        }
        other => {
            let position = u32::try_from(values.len()).ok()?;
            values.push(semantic_vocabulary::ClauseValue {
                carrier: ClauseCarrier::Scalar(other.scalar_type()),
                operand: ClauseOperand::Scalar(other.clone()),
            });
            Some(position)
        }
    }
}

/// Adds the carriers and operations an Identity names.
fn add_identity(table: &mut IdentityTable, identity: &ClauseIdentity) {
    let mut domains = Vec::new();
    for value in &identity.values {
        carrier(table, value.carrier);
        match &value.operand {
            ClauseOperand::Application {
                declaration,
                arguments,
            } => {
                domains.clear();
                domains.extend(
                    arguments
                        .iter()
                        .filter_map(|&argument| identity.values.get(argument as usize))
                        .map(|argument| argument.carrier),
                );
                for &domain in &domains {
                    carrier(table, domain);
                }
                if !table.operations.iter().any(|existing| {
                    existing.declaration == *declaration
                        && existing.result == value.carrier
                        && existing.domains.as_slice() == domains.as_slice()
                }) {
                    table.operations.push(IdentityOperation {
                        declaration: *declaration,
                        domains: domains.clone(),
                        result: value.carrier,
                    });
                }
            }
            ClauseOperand::Scalar(term) => {
                carrier(table, ClauseCarrier::Scalar(term.scalar_type()))
            }
            ClauseOperand::Input(_)
            | ClauseOperand::ProjectedInput(_)
            | ClauseOperand::Formal(_)
            | ClauseOperand::MathematicalApplication { .. }
            | ClauseOperand::FloatMeaning(_) => {}
            // A construction's carrier is the value's own, already added; its
            // fields are earlier values with their own carriers.
            ClauseOperand::Construction { .. } => {}
            // A case test is a Boolean of an earlier sum value.
            ClauseOperand::CaseTest { .. } => {}
        }
    }
}

fn carrier(table: &mut IdentityTable, carrier: ClauseCarrier) {
    if !table.carriers.contains(&carrier) {
        table.carriers.push(carrier);
    }
}

fn operation(table: &mut IdentityTable, operation: IdentityOperation) {
    for &domain in &operation.domains {
        carrier(table, domain);
    }
    carrier(table, operation.result);
    if !table.operations.contains(&operation) {
        table.operations.push(operation);
    }
}

/// The law `identity` states, over the formals of `contract`: each whole
/// structural formal and each scalar formal written as its position among
/// them. `None` when the equality names anything else of a formal, any
/// other input, or leaves a formal out, since no citation could supply it.
fn law(
    instance: MachineId,
    clause: u32,
    supplier: Option<symbols::SymbolHandle>,
    contract: &MachineContract,
    identity: &ClauseIdentity,
) -> Option<IdentityLaw> {
    let structural = contract.structural_parameters.len();
    // A law instance read inside a generic form also takes that form's
    // const parameters after its own formals. A scalar formal the law never
    // names quantifies over an inhabited carrier, so the law holds without
    // it; the law keeps only the scalar formals its equality names, in
    // declaration order (`Declarations::cite` in stage 06 does the same).
    let scalars: Vec<_> = if contract.parameters.is_empty() {
        Vec::new()
    } else if contract.parameters.len() <= 64 {
        let mut mentioned_mask = 0u64;
        for value in &identity.values {
            if let ClauseOperand::Scalar(ScalarTerm::Value { id, .. }) = &value.operand
                && let Some(pos) = contract
                    .parameters
                    .iter()
                    .position(|formal| formal.id == *id)
            {
                mentioned_mask |= 1u64 << pos;
            }
        }
        contract
            .parameters
            .iter()
            .enumerate()
            .filter_map(|(pos, formal)| {
                ((mentioned_mask & (1u64 << pos)) != 0).then_some(formal.id)
            })
            .collect()
    } else {
        contract
            .parameters
            .iter()
            .filter(|formal| {
                identity.values.iter().any(|value| {
                    matches!(
                        &value.operand,
                        ClauseOperand::Scalar(ScalarTerm::Value { id, .. }) if *id == formal.id
                    )
                })
            })
            .map(|formal| formal.id)
            .collect()
    };
    let count = structural + scalars.len();
    let mut formals: Vec<Option<ClauseCarrier>> = vec![None; count];
    let mut rewrites: Vec<(usize, u32)> = Vec::new();
    for (value_index, value) in identity.values.iter().enumerate() {
        let position = match &value.operand {
            ClauseOperand::Input(input) => {
                let position = contract
                    .structural_parameters
                    .iter()
                    .position(|formal| formal.place == input.root())?;
                if !input.path().is_empty() {
                    return None;
                }
                position
            }
            ClauseOperand::Scalar(ScalarTerm::Value { id, .. }) => {
                structural + scalars.iter().position(|formal| formal == id)?
            }
            ClauseOperand::Scalar(term) if mentions_value(term) => return None,
            ClauseOperand::Formal(_) | ClauseOperand::ProjectedInput(_) => return None,
            _ => continue,
        };
        if formals[position]
            .replace(value.carrier)
            .is_some_and(|known| known != value.carrier)
        {
            return None;
        }
        rewrites.push((value_index, u32::try_from(position).ok()?));
    }
    let formals = formals.into_iter().collect::<Option<Vec<_>>>()?;
    let mut statement = identity.clone();
    for (value_index, position) in rewrites {
        statement.values[value_index].operand = ClauseOperand::Formal(position);
    }
    Some(IdentityLaw {
        instance,
        clause,
        supplier,
        formals,
        statement,
    })
}

/// Whether a scalar term reads a value: a law's citation supplies only a
/// whole formal, so a law that computes with one is not in the table.
fn mentions_value(term: &ScalarTerm) -> bool {
    match term {
        ScalarTerm::Value { .. } => true,
        ScalarTerm::DeclarationApplication { arguments, .. } => {
            arguments.iter().any(mentions_value)
        }
        ScalarTerm::Boolean(_)
        | semantic_vocabulary::scalar_integer_literal!()
        | ScalarTerm::IeeeFloatLiteral(_) => false,
        _ => true,
    }
}

#[cfg(test)]
mod tests {
    use super::{flatten_identity, mentions_value};
    use semantic_vocabulary::{
        ClauseCarrier, ClauseDeclaration, ClauseIdentity, ClauseOperand, ClauseValue, ScalarTerm,
        ScalarType, ValueId,
    };

    #[test]
    fn flatten_identity_reuses_remapped_scalar_declaration_application() {
        let decl = ClauseDeclaration::Source {
            member: (5, 1),
            supplier: Some((1, 1)),
        };
        let scalar_type = ScalarType::Boolean;
        let app_term = ScalarTerm::DeclarationApplication {
            declaration: decl,
            arguments: vec![
                ScalarTerm::Value {
                    id: ValueId::new(1).expect("nonzero"),
                    scalar_type,
                },
                ScalarTerm::Boolean(true),
            ],
            scalar_type,
        };
        assert!(mentions_value(&app_term));
        assert!(!mentions_value(&ScalarTerm::Boolean(false)));

        let identity = ClauseIdentity {
            values: vec![
                ClauseValue {
                    carrier: ClauseCarrier::Scalar(scalar_type),
                    operand: ClauseOperand::Scalar(app_term),
                },
                ClauseValue {
                    carrier: ClauseCarrier::Scalar(scalar_type),
                    operand: ClauseOperand::Application {
                        declaration: decl,
                        arguments: vec![0, 0],
                    },
                },
            ],
            left: 1,
            right: 0,
        };
        let flattened = flatten_identity(&identity).expect("flattens cleanly");
        assert_eq!(flattened.values.len(), 4);
        assert_eq!(flattened.left, 3);
        assert_eq!(flattened.right, 2);
        assert_eq!(
            flattened.values[3].operand,
            ClauseOperand::Application {
                declaration: decl,
                arguments: vec![2, 2],
            }
        );
    }
}
