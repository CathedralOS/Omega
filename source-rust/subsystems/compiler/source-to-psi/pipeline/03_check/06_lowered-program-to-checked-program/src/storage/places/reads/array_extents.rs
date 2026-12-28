// Derives static fixed-array length equations and widens declared array extents
// (`Literal`, `Parameter`, `Application`) to canonical `u64` scalar terms.

use super::super::{Construct, MachineTables, Operation, Proposition, ScalarTerm, Storage};
use terminal_check_tables::Checked;

impl Storage<'_> {
    pub(in crate::storage::places) fn fixed_array_length_equation(
        &self,
        tables: &MachineTables,
        operation: &Operation,
    ) -> Checked<Proposition> {
        let extent = self.fixed_array_length(operation)?;
        let term = self.declared_extent_term(extent, tables, Construct::Operation(operation.id))?;
        let result = operation.result.expect_scalar();
        Ok(Proposition::Equal(
            ScalarTerm::value(result.id, result.scalar_type),
            term,
        ))
    }

    /// The declared extent at this exact storage projection, also used when
    /// comparing a fixed-array rank across a recursive edge.
    pub(crate) fn fixed_array_length(
        &self,
        operation: &Operation,
    ) -> Checked<terminal_psi::ArrayExtent> {
        terminal_semantics::fixed_array_length(self.type_index, self.lowered, operation)
            .map_err(|reason| self.foreign(Construct::Operation(operation.id), reason))
    }

    /// A declared count retains its exact const input or scalar application.
    /// Fixed storage and views formed over it therefore establish the same count.
    pub(in crate::storage::places) fn declared_extent_term(
        &self,
        extent: terminal_psi::ArrayExtent,
        tables: &MachineTables,
        concerns: Construct,
    ) -> Checked<ScalarTerm> {
        use terminal_psi::ArrayExtent;
        let invalid = |reason| self.foreign(concerns, reason);
        let count =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is valid");
        let term = match extent {
            ArrayExtent::Literal(length) => {
                return ScalarTerm::integer(
                    count,
                    semantic_vocabulary::IntegerValue::Unsigned(length.into()),
                )
                .map_err(|_| invalid("fixed-array length does not fit u64"));
            }
            ArrayExtent::Parameter { owner, value } => {
                if owner != self.machine {
                    return Err(invalid("array extent belongs to another machine"));
                }
                ScalarTerm::value(
                    value,
                    tables
                        .values
                        .get(value)
                        .ok_or_else(|| invalid("array extent has no constant input"))?
                        .scalar_type,
                )
            }
            ArrayExtent::Application(application) => ScalarTerm::Application {
                application,
                scalar_type: self
                    .module
                    .scalars
                    .scalar_applications
                    .declaration(application)
                    .and_then(|row| row.scalar_type())
                    .ok_or_else(|| invalid("array extent has no scalar application"))?,
            },
        };
        let value_type = term
            .scalar_type()
            .as_integer()
            .ok_or_else(|| invalid("array extent requires an integer"))?;
        if value_type == count {
            return Ok(term);
        }
        ScalarTerm::integer_widen(value_type, count, term)
            .map_err(|_| invalid("array extent cannot widen exactly to u64"))
    }
}
