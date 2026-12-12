//! Admit the concrete reflection operand before a layout policy can execute.
//! Lowering supplies the field identities and construction requirements of the
//! actual formal. Padding is ordinary data and owes the same requirements.

use crate::compile_time_invocations::BuildTimeValue as Value;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Segment, ContentPlaceVersion, IntegerSign, IntegerType,
    IntegerValue, PlaceId, ScalarTerm, ScalarType, StructuralCaseId, StructuralTypeId, ValueId,
};
use terminal_psi::{
    StructuralFieldDeclaration, StructuralFieldType, StructuralTypeShape, TerminalModule,
};
use terminal_semantics::substitution::clauses::{CaseAnswer, ClauseBindings, substitute_clause};

pub(super) fn admit(
    module: &TerminalModule,
    entry: &terminal_psi::TerminalMachine,
    value: &Value,
) -> Result<(), String> {
    let formal = entry
        .structural_parameters
        .iter()
        .find(|p| p.position == 0)
        .ok_or("layout policy caller lost its reflected schema parameter")?;
    if formal.access != terminal_psi::StructuralAccess::Owned
        || !formal.qualifications.is_empty()
        || !formal.projected_qualifications.is_empty()
        || !formal.additional_input_qualifications.is_empty()
    {
        return Err("layout schema requires an unqualified owned input".into());
    }
    check(module, formal.structural_type, value)
}

fn integer(integer_type: IntegerType, value: &Value) -> Option<IntegerValue> {
    let Value::Int(bits) = value else { return None };
    let integer_value = match integer_type.sign() {
        IntegerSign::Signed => IntegerValue::Signed(i128::from(*bits)),
        IntegerSign::Unsigned => IntegerValue::Unsigned(u128::from(*bits as u64)),
    };
    integer_type.admits(integer_value).then_some(integer_value)
}

fn check(module: &TerminalModule, ty: StructuralTypeId, value: &Value) -> Result<(), String> {
    let decl = module
        .structural_type(ty)
        .ok_or("missing reflected schema type")?;
    if decl.quotient_carrier.is_some()
        || decl.owns_linear_claim
        || decl.nominal_cleanup.is_some()
        || !decl.no_code_affine_cleanup
        || decl.scalar_restriction.is_some()
    {
        let name = module.identities.text(decl.identity).unwrap_or("<unknown>");
        return Err(format!(
            "reflected schema requires a plain data type at {name}"
        ));
    }
    let (fields, supplied): (&[StructuralFieldDeclaration], &[(String, Value)]) =
        match (&decl.shape, value) {
            (StructuralTypeShape::FixedArray { element, length }, Value::Array(items))
                if length.literal() == u64::try_from(items.len()).ok()
                    && length.literal().is_some() =>
            {
                // Adjacent equal values have identical construction obligations in
                // a fixed array. Their position does not change their element type.
                let mut prev: Option<&Value> = None;
                for item in items {
                    if prev == Some(item) {
                        continue;
                    }
                    check(module, *element, item)?;
                    prev = Some(item);
                }
                (&[], &[])
            }
            (StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(ty)), _)
                if integer(*ty, value).is_some() =>
            {
                (&[], &[])
            }
            (StructuralTypeShape::Record { fields, .. }, Value::Struct { fields: values, .. }) => {
                (fields, values)
            }
            (StructuralTypeShape::Sum { cases }, Value::Case { variant, payload }) => {
                let case = cases
                    .iter()
                    .find(|case| module.identities.text(case.identity) == Some(variant.as_str()))
                    .ok_or("reflected schema names an absent case")?;
                (&case.fields, payload)
            }
            _ => return Err("reflected schema does not match its declared type".into()),
        };
    if fields.len() != supplied.len() {
        return Err("reflected schema differs from its complete field roster".into());
    }
    for (field, (label, child)) in fields.iter().zip(supplied) {
        if field.relevance.is_erased()
            || module.identities.text(field.identity) != Some(label.as_str())
        {
            return Err("reflected schema differs from its declared field identity".into());
        }
        match field.field_type {
            StructuralFieldType::Structural(ty) => check(module, ty, child)?,
            StructuralFieldType::Scalar(ScalarType::Integer(ty))
                if integer(ty, child).is_some() => {}
            _ => return Err("reflected schema requires a representable field value".into()),
        }
    }
    if decl.requires.is_empty() {
        return Ok(());
    }
    closed_predicates::check_predicate_evaluation_size(&decl.requires)
        .map_err(|e| e.to_string())?;
    let mut bindings = Fields { fields, supplied };
    for clause in &decl.requires {
        let closed = substitute_clause(clause, &mut bindings)?;
        if closed_predicates::closed_guard(&closed, &mut Default::default())
            .map_err(|e| e.to_string())?
            != Some(true)
        {
            return Err(
                "reflected schema does not establish its declared construction requirement".into(),
            );
        }
    }
    Ok(())
}

// Data requirements are written over the declaration's own fields, with self
// at place one. The ordinary clause substitution and closed predicate evaluator
// own all operator meanings. An unavailable observation cannot supply a fact.
struct Fields<'a> {
    fields: &'a [StructuralFieldDeclaration],
    supplied: &'a [(String, Value)],
}

impl ClauseBindings for Fields<'_> {
    type Error = String;

    fn value(&mut self, _: ValueId, _: ScalarType) -> Result<ScalarTerm, String> {
        Err("schema requirement names an unavailable machine value".into())
    }

    fn field(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[Segment],
        ty: ScalarType,
    ) -> Result<ScalarTerm, String> {
        let [Segment::Field(id)] = path else {
            return Err("unsupported schema requirement path".into());
        };
        if version != ContentPlaceVersion::Current || root.get() != 1 {
            return Err("schema requirement does not name its current field".into());
        }
        let (position, field) = self
            .fields
            .iter()
            .enumerate()
            .find(|(_, field)| field.id == *id)
            .ok_or("schema requirement names an absent field")?;
        let ScalarType::Integer(integer_type) = ty else {
            return Err("schema requirement needs an integer field".into());
        };
        if field.field_type != StructuralFieldType::Scalar(ty) {
            return Err("schema requirement differs from the declared field type".into());
        }
        let value = integer(integer_type, &self.supplied[position].1)
            .ok_or("schema field exceeds its integer type")?;
        ScalarTerm::integer(integer_type, value).map_err(|e| format!("invalid schema field: {e:?}"))
    }

    fn case(
        &mut self,
        _: PlaceId,
        _: &[Segment],
        _: StructuralCaseId,
    ) -> Result<CaseAnswer, String> {
        Err("schema requirement needs an unavailable case observation".into())
    }
}
