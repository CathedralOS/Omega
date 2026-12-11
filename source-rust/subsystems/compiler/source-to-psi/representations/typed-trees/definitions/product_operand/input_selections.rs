use crate::source_selections::AuthoredDeclarationSelectionOccurrenceId;
use crate::source_state::expression::ExpressionHandle;
use crate::source_state::{
    TypedTrees,
    expression::StaticMachineArgument,
    types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode},
};
use symbols::SymbolHandle;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum ProductArgumentStep {
    #[default]
    Invalid,
    Argument(u32),
    Member,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum ProductTypeSelectionSlot {
    Declaration,
    ArrayExtent,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum ProductInputSelectionTarget {
    #[default]
    Invalid,
    Argument(arena::HandleSpan<ProductArgumentStep>),
    Type {
        reference: TypeReferenceHandle,
        slot: ProductTypeSelectionSlot,
    },
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProductInputSelection {
    pub occurrence: Option<AuthoredDeclarationSelectionOccurrenceId>,
    pub argument_ordinal: u32,
    pub target: ProductInputSelectionTarget,
}

impl ProductInputSelection {
    pub fn selected_symbol(
        &self,
        program: &TypedTrees,
        arguments: &[StaticMachineArgument],
    ) -> Result<SymbolHandle, &'static str> {
        let symbol = match &self.target {
            ProductInputSelectionTarget::Invalid => {
                return Err("static input has no retained operand target");
            }
            ProductInputSelectionTarget::Argument(path) => {
                let steps = program.product_input_argument_steps.span_or_empty(*path);
                if !matches!(steps.first(), Some(ProductArgumentStep::Argument(index)) if *index == self.argument_ordinal)
                {
                    return Err("Product input selection lost its actual argument ordinal");
                }
                let mut argument = arguments
                    .get(self.argument_ordinal as usize)
                    .ok_or("static input has a foreign original argument ordinal")?;
                for step in steps.iter().skip(1) {
                    let application = argument
                        .application
                        .as_ref()
                        .ok_or("Product input selection has no retained source application")?;
                    argument = match step {
                        ProductArgumentStep::Invalid => {
                            return Err("static input has an invalid argument path step");
                        }
                        ProductArgumentStep::Argument(index) => application
                            .arguments
                            .get(*index as usize)
                            .ok_or("Product input selection has a foreign argument ordinal")?,
                        ProductArgumentStep::Member => program
                            .expression_table
                            .static_member(application.member)
                            .ok_or("Product input selection has a foreign member continuation")?,
                    };
                }
                argument.symbol
            }
            ProductInputSelectionTarget::Type { reference, slot } => {
                let actual = arguments
                    .get(self.argument_ordinal as usize)
                    .ok_or("Product type input selection lost its actual argument ordinal")?;
                struct Inputs {
                    target: TypeReferenceHandle,
                    found: bool,
                    types: crate::storage::HandleSet<crate::source_state::types::TypeReferenceNode>,
                    expressions:
                        crate::storage::HandleSet<crate::source_state::expression::ExpressionNode>,
                }
                impl Extend<SymbolHandle> for Inputs {
                    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, _: T) {}
                }
                impl crate::source_state::references::TypedReferences for Inputs {
                    fn collects_symbols(&self) -> bool {
                        false
                    }
                    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
                        if self.found {
                            return false;
                        }
                        if reference == self.target {
                            self.found = true;
                            return false;
                        }
                        self.types.insert(reference)
                    }
                    fn expression(&mut self, expression: ExpressionHandle) -> bool {
                        if self.found {
                            return false;
                        }
                        self.expressions.insert(expression)
                    }
                    fn proof_fact(
                        &mut self,
                        _: arena::Handle<crate::source_state::domain::ProofFact>,
                    ) -> bool {
                        false
                    }
                    fn mathematical_type(
                        &mut self,
                        _: crate::source_state::mathematical::MathematicalTypeHandle,
                    ) -> bool {
                        false
                    }
                }
                if !(actual.type_reference == *reference
                    && program.contains_type_reference(*reference))
                {
                    let mut inputs = Inputs {
                        target: *reference,
                        found: false,
                        types: Default::default(),
                        expressions: Default::default(),
                    };
                    crate::source_state::references::visit_static_argument(
                        program,
                        &mut inputs,
                        actual,
                    );
                    if !inputs.found {
                        return Err(
                            "Product type selection is not a retained input of its actual argument",
                        );
                    }
                    if !program.contains_type_reference(*reference) {
                        return Err("Product input selection has a foreign type reference");
                    }
                }
                match (
                    slot,
                    program.type_reference_table.type_reference(*reference),
                ) {
                    (
                        ProductTypeSelectionSlot::Declaration,
                        TypeReferenceNode::Named { symbol, .. },
                    ) => *symbol,
                    (
                        ProductTypeSelectionSlot::Declaration,
                        TypeReferenceNode::Generic { base_symbol, .. },
                    ) => *base_symbol,
                    (
                        ProductTypeSelectionSlot::ArrayExtent,
                        TypeReferenceNode::FixedArray {
                            length: FixedArrayLength::ConstParameter { symbol, .. },
                            ..
                        },
                    ) => *symbol,
                    (
                        ProductTypeSelectionSlot::ArrayExtent,
                        TypeReferenceNode::FixedArray {
                            length: FixedArrayLength::ConstCall { machine, .. },
                            ..
                        },
                    ) => *machine,
                    _ => {
                        return Err(
                            "Product input selection no longer names its retained type declaration slot",
                        );
                    }
                }
            }
        };
        if !symbol.is_valid() {
            return Err("Product input selection has no exact checked declaration");
        }
        Ok(program.symbols.authored_origin(symbol))
    }
}
