use crate::read::refuse_at;
/*
The machine family of the reader: which declarations are admitted (the subset
gate), their signatures and formals, and
the driver that reads one body statement by statement.
*/

use crate::body::Qualification;
use crate::publication::identity as foreign;
use crate::publication::selection_questions::TransitionRead;
use crate::source_state::machine::{Machine, MachineBodyStatus, MachinePurpose};
use crate::source_state::signature::{SignatureContractKind, StateParameter, StateSignature};
use crate::source_state::state::State;
use crate::source_state::statement::StatementNode;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use semantic_vocabulary::{MachineId, ValueId};
use source_declarations::TerminationGuarantee;
use source_declarations::TerminationInterface;
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct};
use terminal_psi::{CrashPredicateTerm, CrashRouteGuard};

use crate::body::{
    ArmGuard, Body, BorrowedReferent, CrashCeiling, Expression, ExpressionKind, Signature,
    Statement, Target, Termination, ValueType,
};
use crate::canonical::{self, Repeated};
use crate::read::contracts::{ClauseScope, ResultTerm};
use crate::read::{Program, Slot, crash_cause, span};
use crate::{MachineNames, SourceOrigin, Unserved};
use source_text::SourceSpan;

impl<'t> Program<'t> {
    /// Give each open computed integer width one formal before the open array
    /// lengths. Each distinct width argument identity shares one `u64` input.
    fn bind_open_widths(
        &mut self,
        id: MachineId,
        owner: SymbolHandle,
        widths: Vec<(String, TypeReferenceHandle)>,
        prepared: &PreparedFormalValues,
        trailing_extents: usize,
        binders: &mut Vec<ValueBinder>,
        witness_inputs: Option<&[crate::read::ConstBinding]>,
    ) -> Checked<Vec<semantic_vocabulary::Proposition>> {
        let end = prepared.values.len() - trailing_extents;
        let slots = &prepared.values[end - widths.len()..end];
        let mut definitions = Vec::new();
        for (index, ((identity, argument), slot)) in widths.into_iter().zip(slots).enumerate() {
            let value =
                slot.ok_or_else(|| foreign(id, "open integer width without an input identity"))?;
            self.open_width_requirements(
                id,
                owner,
                argument,
                witness_inputs,
                value,
                &mut definitions,
            )?;
            binders.push(open_width_binder(index));
            self.open_widths.push(crate::read::OpenExtent {
                identity,
                owner: id,
                value,
            });
        }
        Ok(definitions)
    }

    /// Give each computed length one formal after the const binders. The
    /// generic body and a conformance witness must agree on their positions.
    fn bind_open_extents(
        &mut self,
        id: MachineId,
        owner: SymbolHandle,
        extents: Vec<(String, TypeReferenceHandle)>,
        prepared: &PreparedFormalValues,
        binders: &mut Vec<ValueBinder>,
        witness_inputs: Option<&[crate::read::ConstBinding]>,
    ) -> Checked<Vec<semantic_vocabulary::Proposition>> {
        let slots = &prepared.values[prepared.values.len() - extents.len()..];
        let mut definitions = Vec::new();
        for (index, ((identity, argument), slot)) in extents.into_iter().zip(slots).enumerate() {
            let value =
                slot.ok_or_else(|| foreign(id, "open array length without an input identity"))?;
            self.open_extent_requirements(
                id,
                owner,
                argument,
                witness_inputs,
                value,
                &mut definitions,
            )?;
            binders.push(open_extent_binder(index));
            self.open_extents.push(crate::read::OpenExtent {
                identity,
                owner: id,
                value,
            });
        }
        Ok(definitions)
    }

    /// Machine `id`'s body, read with the machine as the owner of the
    /// lifetimes its types name (lifetimes.md: a named data application
    /// must "use binders declared in the lexical owner").
    pub fn body(&mut self, id: MachineId) -> Checked<Body> {
        if self.type_purpose == crate::read::storage_metadata::TypePurpose::StorageDescription {
            return Err(foreign(id, "body admission after storage metadata"));
        }
        let symbol = *terminal_check_tables::row(&self.symbols, id, id, Construct::Machine)?;
        let owner = std::mem::replace(&mut self.lifetime_owner, symbol);
        // Block slots belong to one body's statement at a time.
        let blocks = (
            std::mem::take(&mut self.block_slots),
            std::mem::take(&mut self.block_slot_base),
            self.block_floor.take(),
        );
        let read = self.read_body(id, symbol);
        (self.block_slots, self.block_slot_base, self.block_floor) = blocks;
        self.lifetime_owner = owner;
        read.map_err(|refusal| self.read_failure_at(refusal, symbol, "the body"))
    }
}

/// Where a conformance witness found the requirement contract it proves.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WitnessRequirement {
    /// The implementation's own row or the trait's declaration. Every call
    /// that selects the implementation proves this same contract.
    Declared,
    /// The selected call's closed trait application, read because the
    /// implementation owns no row and its trait has parameters.
    Selected,
}

/// A declared contract and a callback binder are different abstract targets,
/// even when they promise the same complete signature. Record-member targets
/// belong to their existing receiver/member account instead of this family.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum RequirementHeaderOrigin {
    Declared(SymbolHandle),
    AppliedService {
        requirement: SymbolHandle,
        receiver: (
            SymbolHandle,
            crate::source_state::type_identity::NormalizedTypeIdentity,
        ),
    },
    CallableParameter(SymbolHandle),
}

#[derive(Clone, Copy)]
pub(in crate::read) enum RequirementValues<'a> {
    Bound(&'a [semantic_vocabulary::ScalarTerm]),
    BoundWithEnclosing {
        arguments: &'a [semantic_vocabulary::ScalarTerm],
        enclosing: &'a [ValueBinder],
    },
    Rigid,
}

/// The refusal of an identity that holds no reserved machine row.
fn missing_row(id: MachineId) -> terminal_check_tables::Refusal {
    foreign(id, "machine identity has no reserved row")
}

/// A refusal of what `declaration` writes between `<` and `>`, by the rule
/// it broke and the declaration's name.
fn refuse_parameters(
    id: MachineId,
    what: &'static str,
    declaration: &str,
) -> terminal_check_tables::Refusal {
    let mut refusal = refuse_at(id, Unserved::Machine(what));
    refusal.detail = format!("{}: `{declaration}`", refusal.detail);
    refusal
}

/// The written type arguments select either the machine itself or its enclosing map.
pub(in crate::read) enum ApplicationTypes<'a> {
    Machine(Vec<ValueType>, Vec<(SymbolHandle, TypeReferenceHandle)>),
    SelectedMap(Option<&'a [TypeReferenceHandle]>),
}

mod applications;
mod body_reading;
mod callable_signatures;
mod components;
mod conformers;
mod const_scope;
mod contracts;
mod primitive_signatures;
mod rows;
mod shape;
mod signatures;
mod witnesses;

/// Whose clauses a contract read is reading, for what an absent `crashes` row
/// means: on a machine, inference when private and no route when public; on
/// a requirement, deferral to the selected member. An authored `crashes
/// none` leaves no row on either, so it is carried beside them.
#[derive(Clone, Copy)]
pub(in crate::read) enum Declarer {
    Machine {
        declares_no_crash_route: bool,
        is_public: bool,
    },
    Requirement {
        declares_no_crash_route: bool,
    },
    RuntimeCallable {
        declares_no_crash_route: bool,
    },
    Boundary {
        declares_no_crash_route: bool,
    },
    Schema {
        declares_no_crash_route: bool,
        is_boundary: bool,
    },
}

struct PreparedFormalValues {
    shapes: Vec<crate::body::FormalValueShape>,
    result: bool,
    values: Vec<Option<ValueId>>,
}

impl PreparedFormalValues {
    fn matches(&self, signature: &Signature) -> bool {
        if self.shapes.len() != signature.parameters.len()
            || self.result != signature.result.and_then(ValueType::declared).is_some()
        {
            return false;
        }
        if self.shapes.is_empty() {
            return true;
        }
        let mut needs_values = false;
        for (position, (shape, value_type)) in
            self.shapes.iter().zip(&signature.parameters).enumerate()
        {
            if shape.declared != value_type.declared().is_some()
                || shape.erased != signature.is_erased(position)
                || shape.borrowed != signature.borrowed(position).is_some()
            {
                return false;
            }
            if !shape.erased {
                needs_values = true;
            }
        }
        if !needs_values {
            return true;
        }
        let typed = signature.formal_values();
        self.shapes
            .iter()
            .enumerate()
            .all(|(position, shape)| shape.erased || self.values[position] == typed[position])
    }
}

/// One value parameter of a generic check form: the binder's symbol, which
/// is what a name in the body or a clause resolves to, its spelling for
/// diagnostics, and its carrier.
#[derive(Clone)]
pub(in crate::read) struct ValueBinder {
    pub(in crate::read) symbol: SymbolHandle,
    pub(in crate::read) name: String,
    pub(in crate::read) value_type: ValueType,
}

/// One machine's rows in every machine table, from its read signature
/// (`Program::complete_row`).
pub(in crate::read) struct MachineRow {
    pub(in crate::read) signature: crate::body::Signature,
    pub(in crate::read) context: MachineContext,
}

/// The formal of a generic check form that stands for its `index`th open
/// computed integer width (`u<expr>` / `i<expr>`). Widths use `u64` in Psi.
pub(in crate::read) fn open_width_binder(index: usize) -> ValueBinder {
    ValueBinder {
        symbol: SymbolHandle::invalid(),
        name: format!("__open_width_{index}"),
        value_type: ValueType::plain(semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::width_binder(),
        )),
    }
}

/// The formal of a generic check form that stands for its `index`th open
/// computed length (`OpenExtent`). Array lengths use `u64` in Psi.
pub(in crate::read) fn open_extent_binder(index: usize) -> ValueBinder {
    ValueBinder {
        symbol: SymbolHandle::invalid(),
        name: format!("__array_extent_{index}"),
        value_type: ValueType::plain(semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is a fixed integer carrier"),
        )),
    }
}

#[derive(Default)]
pub(crate) struct MachineContext {
    pub(crate) has_body_law_contract: bool,
    pub(crate) names: MachineNames,
    pub(crate) value_parameters: usize,
    /// Enclosing const inputs of a requirement, in its formal parameter order.
    pub(in crate::read) enclosing_inputs: Box<[SymbolHandle]>,
    pub(crate) value_arguments: Vec<semantic_vocabulary::ScalarTerm>,
    pub(in crate::read) scope: Vec<(SymbolHandle, ValueType)>,
    pub(in crate::read) source_scope: std::sync::Arc<crate::source_state::SourceTypeScope>,
    pub(in crate::read) const_scope: Vec<crate::read::ConstBinding>,
    pub(in crate::read) rigid_carriers: Vec<(
        terminal_check_tables::values::RigidType,
        crate::read::carriers::CarrierFacts,
    )>,
    pub(in crate::read) open_qualification_params: Vec<SymbolHandle>,
    pub(in crate::read) synthetic_width_binders: usize,
    /// Inputs after the carrier-family width binders, one per open computed width.
    pub(in crate::read) open_widths: Vec<crate::read::OpenExtent>,
    /// Inputs after the width binders, one per open computed length.
    pub(in crate::read) open_extents: Vec<crate::read::OpenExtent>,
    /// When a requirement row is keyed by a binder or member symbol (`Chosen::hand`),
    /// its signature's declared and elided lifetimes still belong to `declared.symbol`
    /// (`Handoff::hand`).
    pub(in crate::read) signature_lifetimes: Option<SymbolHandle>,
}

#[derive(Default)]
pub(in crate::read) struct ReservedMachineRow {
    complete: bool,
    context: MachineContext,
}

/// One type parameter's binding in a `Reading::Alternative` check form.
#[derive(Clone, Copy)]
enum AlternativeValue {
    Value(ValueType),
    Source(TypeReferenceHandle),
    CarrierFamily(crate::read::carriers::CarrierFamily),
}

/// How a machine's declaration is read.
enum Reading {
    /// No generic parameter: every machine of a concrete module.
    Closed,
    /// Only the root implementation body of a conformance witness, under
    /// its own authored contract. Its callees still use `Closed` routes.
    Implementation,
    /// A body rooted by its exact supplied requirement. It has the same
    /// advertised runtime contract; boundary bodies remain uncallable by name.
    Provider,
    /// The entry of a generic check form, its parameters rigid.
    GenericEntry,
    /// A generic machine at the type arguments of one call in a generic
    /// check form's entry, in declaration order.
    Applied(Vec<ValueType>),
    /// The entry of one alternative's check of a finite or carrier-family type
    /// partition: the generic machine with its body, each type parameter fixed
    /// to that alternative's type or carrier family (`elaborate_alternatives`).
    Alternative(Vec<AlternativeValue>),
}

impl Program<'_> {
    /// The owner's row for a callback binder's formal `ty` that is a fixed
    /// array sized by the binder's input for its owner's `const` binder
    /// (`value: @[u8; Count]` in `CountedCallback<Count>` bound in
    /// `apply<const Count: u64, ..>`). Every call of the binder supplies the
    /// owner's binder at that input (`callable_signature`), so the two rows
    /// are one extent; the owner's ensures and the binder's result relation
    /// then name `apply`'s storage at one carrier. Any other type is `ty`.
    pub(in crate::read) fn callback_formal_owner_row(
        &mut self,
        id: MachineId,
        parameter: SymbolHandle,
        signature: &Signature,
        ty: ValueType,
    ) -> Checked<ValueType> {
        let ValueType::Record(record, record_qualification, regions) = ty else {
            return Ok(ty);
        };
        let &crate::body::StorageShape::FixedArray {
            element,
            qualification,
            length: terminal_psi::ArrayExtent::Parameter { owner, value },
        } = &self.data_type(id, record)?.shape
        else {
            return Ok(ty);
        };
        if owner != id {
            return Ok(ty);
        }
        let Some(contract) = self.typed.retained_static_machine_contract(parameter) else {
            return Ok(ty);
        };
        let formal_count = self
            .typed
            .state_parameters
            .span_or_empty(contract.signature().parameters)
            .len();
        // The binder's inputs are numbered over its scalar positions, as its
        // result relation names them (`callback_result_relation_statement`).
        let mut scalars = 0u64;
        let mut enclosing = None;
        for (position, &formal) in signature.parameters.iter().enumerate() {
            if let ValueType::Scalar(..) =
                self.callback_subject_type(id, signature, position, formal)?
            {
                scalars += 1;
                if scalars == value.get() {
                    if position >= formal_count {
                        enclosing = Some(position - formal_count);
                    }
                    break;
                }
            }
        }
        let Some(enclosing) = enclosing else {
            return Ok(ty);
        };
        let parent = self.typed.symbols.get(parameter).parent;
        let Some(length) = self
            .const_scope
            .iter()
            .filter(|binding| self.typed.symbols.get(binding.symbol).parent == parent)
            .nth(enclosing)
            .map(|binding| terminal_psi::ArrayExtent::Parameter {
                owner: binding.owner,
                value: binding.value,
            })
        else {
            return Ok(ty);
        };
        Ok(self
            .fixed_array_records
            .iter()
            .find(|(known_element, known_qualification, known_length, _)| {
                *known_element == element
                    && *known_qualification == qualification
                    && *known_length == length
            })
            .map_or(ty, |&(_, _, _, row)| {
                ValueType::Record(row, record_qualification, regions)
            }))
    }

    /// The opaque relation names the borrowed place, even when its contents are scalar.
    pub(in crate::read) fn callback_subject_type(
        &mut self,
        id: MachineId,
        signature: &Signature,
        position: usize,
        ty: ValueType,
    ) -> Checked<ValueType> {
        if let ValueType::Scalar(scalar, _) = ty
            && signature.borrowed(position).is_some()
        {
            let reference = self.plain_scalar_reference(id, scalar)?;
            return Ok(ValueType::record(self.storage_type(
                id,
                reference,
                ValueType::plain(scalar),
            )?));
        }
        Ok(ty)
    }
}

/// Build the opaque per-invocation callback result-relation statement
/// `F::ensures(a_0, ..., a_{n-1}, result) == true` over an abstract callback
/// requirement's formals and result (immutable arguments first scope).
fn callback_result_relation_statement(
    program: &mut Program<'_>,
    id: MachineId,
    parameter: SymbolHandle,
    signature: &Signature,
) -> Checked<
    Option<(
        semantic_vocabulary::ClauseDeclaration,
        semantic_vocabulary::Proposition,
    )>,
> {
    use semantic_vocabulary::{
        ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue, Proposition, ScalarTerm,
        ScalarType, ValueId,
    };
    if !signature.erased.is_empty() || signature.borrowed.iter().any(|b| b.access.is_exclusive()) {
        return Ok(None);
    }
    let defect = |what| foreign(id, what);
    let mut values = Vec::with_capacity(
        signature.parameters.len() + usize::from(signature.result.is_some()) + 2,
    );
    let mut scalar_count = 0u64;
    let mut place_count = 0u64;
    for (position, &ty) in signature.parameters.iter().enumerate() {
        let subject = program.callback_subject_type(id, signature, position, ty)?;
        let subject = program.callback_formal_owner_row(id, parameter, signature, subject)?;
        let (carrier, operand) = match subject {
            ValueType::Scalar(scalar_type, _) => {
                scalar_count += 1;
                let value = ValueId::new(scalar_count).ok_or_else(|| defect("formal identity"))?;
                (
                    ClauseCarrier::Scalar(scalar_type),
                    ClauseOperand::Scalar(ScalarTerm::value(value, scalar_type)),
                )
            }
            ValueType::Record(record, ..) => {
                place_count += 1;
                let place = semantic_vocabulary::PlaceId::new(place_count)
                    .ok_or_else(|| defect("formal place identity"))?;
                (
                    ClauseCarrier::Structural(record),
                    ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(
                        place,
                        Vec::new(),
                    )),
                )
            }
            ValueType::Rigid(_) => return Ok(None),
        };
        values.push(ClauseValue { carrier, operand });
    }
    if let Some(result) = signature.result {
        let (carrier, operand) = match result {
            ValueType::Scalar(scalar_type, _) => {
                let value =
                    ValueId::new(scalar_count + 1).ok_or_else(|| defect("result identity"))?;
                (
                    ClauseCarrier::Scalar(scalar_type),
                    ClauseOperand::Scalar(ScalarTerm::value(value, scalar_type)),
                )
            }
            ValueType::Record(record, ..) => {
                let place = semantic_vocabulary::PlaceId::new(place_count + 1)
                    .ok_or_else(|| defect("result place identity"))?;
                (
                    ClauseCarrier::Structural(record),
                    ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(
                        place,
                        Vec::new(),
                    )),
                )
            }
            ValueType::Rigid(_) => return Ok(None),
        };
        values.push(ClauseValue { carrier, operand });
    }
    let declaration = Program::callback_result_relation_declaration(parameter);
    let arg_count =
        u32::try_from(values.len()).map_err(|_| defect("clause term table overflow"))?;
    values.push(ClauseValue {
        carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
        operand: ClauseOperand::Application {
            declaration,
            arguments: (0..arg_count).collect(),
        },
    });
    values.push(ClauseValue {
        carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
        operand: ClauseOperand::Scalar(ScalarTerm::Boolean(true)),
    });
    Ok(Some((
        declaration,
        Proposition::DeclarationIdentity(ClauseIdentity {
            values,
            left: arg_count,
            right: arg_count + 1,
        }),
    )))
}
