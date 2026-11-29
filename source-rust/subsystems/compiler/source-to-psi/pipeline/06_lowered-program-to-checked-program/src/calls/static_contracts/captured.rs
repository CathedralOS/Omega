//! A selected generic body takes its scalar static inputs after its ordinary arguments.
//! Check the callback promise for every value of those inputs. Each gets a fresh name
//! so an enclosing const cannot accidentally stand for an argument or the callback result.

use super::{
    CallableContractView, CallableHeader, Checked, Elaboration, RefusalSite, StaticImplementation,
    ValueId, declarations, fault,
};
use std::borrow::Cow;
use terminal_check_tables::contracts::StaticConformanceQuestion;
use terminal_psi::{BoundaryParameterKind, ValueDeclaration};

pub(super) fn checking_header<'a>(
    elaboration: &Elaboration,
    question: &'a StaticConformanceQuestion,
    selected: CallableContractView<'_>,
) -> Checked<Cow<'a, CallableHeader>> {
    let captured = &question.captured_scalars;
    if captured.is_empty() {
        return Ok(Cow::Borrowed(&question.required));
    }
    let site = RefusalSite::Declaration(question.declaration);
    let StaticImplementation::Machine(machine) = question.implementation else {
        return Err(fault(
            site,
            "only a selected machine can supply static checking inputs",
        ));
    };
    let ordinary = question.required.scalar_parameters.len();
    if elaboration.value_parameters.get(machine) != Some(&captured.len())
        || selected
            .scalar_parameters
            .get(ordinary..)
            .is_none_or(|tail| {
                tail.len() != captured.len()
                    || tail.iter().zip(captured).any(|(formal, ty)| {
                        formal.scalar_type != *ty || !formal.qualifications.is_empty()
                    })
            })
    {
        return Err(fault(
            site,
            "callback application differs from its scalar static formals",
        ));
    }
    let mut header = question.required.clone();
    let mut last = declarations(&header)
        .iter()
        .map(|(id, _)| id.get())
        .max()
        .unwrap_or(0);
    for &ty in captured {
        let id = last
            .checked_add(1)
            .and_then(ValueId::new)
            .ok_or_else(|| fault(site, "no fresh identity for a callback static input"))?;
        last = id.get();
        header.scalar_parameters.push(ValueDeclaration {
            id,
            scalar_type: ty,
            qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
        });
        header.parameter_order.push(BoundaryParameterKind::Scalar);
    }
    Ok(Cow::Owned(header))
}
