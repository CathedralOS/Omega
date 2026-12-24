// Matches foreign boundary argument slots to declared Psi order for
// `byte_site_replay`, admitting only direct exports of borrowed scalar parameters.
use super::{Call, Foreign, list, whole_place};
use semantic_vocabulary::ScalarType;
use terminal_psi::execution::callable_reach::CallableInvocation;
use terminal_psi::{
    BoundaryParameterKind, OperationKind, StructuralAccess, StructuralTypeShape, TerminalMachine,
    TerminalModule,
};

pub(super) struct Export {
    slot: usize,    // Declared boundary parameter slot index.
    place: u64,     // Whole Psi place ID for the borrowed scalar parameter.
    ordinal: usize, // Position in `machine.structural_parameters`.
    view: u32,      // Target ABI register view ID carrying the indirect pointer.
}

impl Foreign {
    pub(super) fn check_exports(&self, expected: &[Export], result: &(u64, String)) {
        assert_eq!(
            self.result
                .as_ref()
                .map(|(value, kind)| (*value, kind.as_ref())),
            Some((result.0, result.1.as_str())),
            "foreign return disagrees with Psi"
        );
        assert_eq!(
            self.pointers.len(),
            expected.len(),
            "wrong foreign pointer count"
        );
        for ((slot, pointer), export) in self.pointers.iter().zip(expected) {
            assert_eq!(*slot, export.slot, "wrong foreign argument slot");
            assert_eq!(pointer.place, export.place, "wrong foreign borrow");
            pointer.check_parameter_register(export.ordinal, export.view);
        }
    }
}

impl Call {
    pub(super) fn exports(
        &self,
        module: &TerminalModule,
        machine: &TerminalMachine,
        invocation: &CallableInvocation,
        architecture: &str,
        abi: &str,
    ) -> (Vec<Export>, (u64, String)) {
        let declaration = module
            .boundary_machine(invocation.boundary.unwrap())
            .unwrap();
        assert!(declaration.has_valid_parameter_order());
        let (block, offset) = invocation.position;
        assert_eq!(machine.entry, block);
        assert_eq!(machine.blocks.len(), 1);
        let body = machine.block(&block).unwrap();
        let operation = &body.operations[offset as usize];
        assert!(
            declaration
                .result
                .matches_operation_result(&operation.result)
        );
        let result = operation
            .result
            .as_scalar()
            .expect("expected scalar foreign result");
        let terminal_psi::Terminator::Return {
            value,
            cleanup_actions,
            ..
        } = &body.terminator
        else {
            panic!("expected direct foreign return")
        };
        assert!(cleanup_actions.is_empty());
        assert_eq!(
            *value, result.id,
            "wrapper does not return the foreign result"
        );
        let ScalarType::Integer(integer) = result.scalar_type else {
            panic!("noninteger foreign result")
        };
        assert!(matches!(integer.bits(), Some(8 | 16 | 32 | 64)));
        let OperationKind::BoundaryCall {
            structural_arguments,
            ..
        } = &operation.kind
        else {
            panic!("expected foreign boundary")
        };
        assert_eq!(self.arguments.len(), declaration.scalar_parameters.len());
        for ((slot, argument), formal) in declaration
            .parameter_positions(BoundaryParameterKind::Scalar)
            .zip(&self.arguments)
            .zip(&declaration.scalar_parameters)
        {
            assert_eq!(argument.placement.as_ref(), slot.to_string());
            assert_eq!(
                argument.kind.as_ref(),
                format!("{formal:?}").replace(' ', "")
            );
        }
        assert_eq!(
            structural_arguments.len(),
            declaration.structural_parameters.len()
        );
        let mut exports = Vec::new();
        for ((slot, actual), formal) in declaration
            .parameter_positions(BoundaryParameterKind::Structural)
            .zip(structural_arguments)
            .zip(&declaration.structural_parameters)
        {
            assert!(actual.path.is_empty(), "projected foreign borrow");
            assert_eq!(actual.access, formal.access);
            assert!(matches!(
                actual.access,
                StructuralAccess::MutableBorrow | StructuralAccess::SharedBorrow
            ));
            let place = whole_place(module, machine, actual.place);
            let (ordinal, parameter) = machine
                .structural_parameters
                .iter()
                .enumerate()
                .find(|(_, item)| item.place == place)
                .expect("foreign borrow without entry parameter");
            assert_eq!(parameter.position as usize, ordinal);
            assert_eq!(parameter.access, actual.access);
            assert_eq!(parameter.structural_type, formal.structural_type);
            assert!(matches!(
                module
                    .structural_type(formal.structural_type)
                    .unwrap()
                    .shape,
                StructuralTypeShape::PrimitiveScalar(_)
            ));
            // Count only single-register integer parameters. Unknown/split
            // entries require a different placement proof.
            for scalar in &machine.parameters {
                let ScalarType::Integer(integer) = scalar.scalar_type else {
                    panic!("noninteger foreign wrapper input")
                };
                assert!(matches!(integer.bits(), Some(8 | 16 | 32 | 64)));
            }
            assert!(
                machine.structural_parameters[..ordinal]
                    .iter()
                    .all(|prior| matches!(
                        prior.access,
                        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                    ) && matches!(
                        module.structural_type(prior.structural_type).unwrap().shape,
                        StructuralTypeShape::PrimitiveScalar(_)
                    ))
            );
            let index = machine.parameters.len() + ordinal;
            let (name, view) = match architecture {
                "X86_64" => {
                    let (name, view) = super::super::visits::X86_ARGUMENTS[index];
                    (name.to_owned(), view)
                }
                "Aarch64" if index < 8 => (format!("Aarch64X({index})"), 2 * index as u32),
                _ => panic!("unsupported foreign register convention"),
            };
            let placements = abi
                .strip_prefix("Some(")
                .unwrap()
                .strip_suffix(')')
                .unwrap();
            let storage = list(placements).nth(index).expect("missing descriptor ABI");
            assert_eq!(
                storage,
                format!(
                    "ValuePlacement {{ shape: ValueShape {{ class: BorrowedScalarReference, byte_size: 16, alignment: 8 }}, locations: [Indirect {{ pointer: Register({name}), copy_stack_byte_offset: None, byte_size: 16, alignment: 8 }}] }}"
                ),
                "wrong foreign descriptor placement"
            );
            exports.push(Export {
                slot,
                place: place.get(),
                ordinal,
                view,
            });
        }
        (
            exports,
            (
                result.id.get(),
                format!("{:?}", result.scalar_type).replace(' ', ""),
            ),
        )
    }
}
