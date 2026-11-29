//! Resolve names of closed static operation records in their typed declaration scopes.

use super::{AppliedTraitScope, TraitDefinition};
use crate::source_state::expression::ExpressionNode;
use crate::source_state::{TypedTrees, constant::ConstDeclaration};
use application_identity::const_value::CanonicalConstValue;
use symbols::SymbolHandle;

impl TraitDefinition {
    /// Both ordinary and erased fields contribute to the value of an operation record.
    pub fn has_value_fields(&self, program: &TypedTrees) -> bool {
        program
            .symbols
            .child_handles(self.symbol)
            .into_iter()
            .flatten()
            .any(|field| program.symbols.get(field).kind == symbols::SymbolKind::Field)
    }
}

/// The exact named implementation selected by a static value and the constants
/// through which it was selected. Its member contracts are checked at construction.
pub struct NamedRecordSelection {
    pub implementation: SymbolHandle,
    pub constants: Vec<SymbolHandle>,
}

impl TypedTrees {
    /// A closed named record has its canonical fields before any code is run.
    /// The lowered checker must still judge the selected conformance.
    pub fn named_record_constant_value(
        &self,
        constant: &ConstDeclaration,
    ) -> Result<Option<(NamedRecordSelection, CanonicalConstValue)>, &'static str> {
        if self
            .static_record_schema(constant.declared_type, constant.symbol)
            .is_none()
            || !self
                .expression_table
                .expression_is_valid(constant.authored_initializer)
            || !matches!(
                self.expression_table
                    .expression(constant.authored_initializer),
                ExpressionNode::Name(_)
            )
        {
            return Ok(None);
        }
        let selected = self.named_record_selection(constant.symbol)?;
        let sources = source_admission::source_identity::toolchain_source_identities(
            self.symbols.source_files(),
        )
        .map_err(|_| "static operation record lost its source inventory")?;
        let value = self.canonical_operation_record_value(selected.implementation, &sources)?;
        Ok(Some((selected, value)))
    }

    pub fn named_record_selection(
        &self,
        mut symbol: SymbolHandle,
    ) -> Result<NamedRecordSelection, &'static str> {
        let mut constants = Vec::new();
        let mut declared = None::<AppliedTraitScope<'_>>;
        while let Some(constant) = self.const_declaration_by_symbol(symbol) {
            if constants.contains(&symbol) {
                return Err("static operation record depends on its own value");
            }
            let schema = self
                .static_record_schema(constant.declared_type, symbol)
                .ok_or("constant does not declare an operation record schema")?;
            if declared
                .as_ref()
                .is_some_and(|current| !schema.same_application(self, current))
            {
                return Err("constant selects an operation record of a different schema");
            }
            declared = Some(schema);
            constants.push(symbol);
            let initializer = constant.authored_initializer;
            if !self.expression_table.expression_is_valid(initializer) {
                return Err("static operation record lost its typed initializer");
            }
            let ExpressionNode::Name(path) = self.expression_table.expression(initializer) else {
                return Err(
                    "static operation record requires a checked value for its computed initializer",
                );
            };
            symbol = path.symbol;
        }
        let selected = self
            .conformance_by_symbol(symbol)
            .ok_or("constant does not select a named operation record")?;
        let actual = AppliedTraitScope::from_conformance(self, selected)
            .ok_or("selected operation record lost its complete schema")?;
        if !selected.type_parameters.is_empty() || !selected.lifetime_parameters.is_empty() {
            return Err("constant selects an operation record with unbound arguments");
        }
        if declared
            .as_ref()
            .is_some_and(|schema| !schema.same_application(self, &actual))
        {
            return Err("constant selects an operation record of a different schema");
        }
        Ok(NamedRecordSelection {
            implementation: symbol,
            constants,
        })
    }
}
