// Record and composite value construction in the Terminal Psi interpreter.
//
// We never mutate live execution tables piecemeal while building a record,
// structural array, or call-argument copy. Instead, every constructor allocates
// a fresh opaque identity, stages all scalar fields, byte fields, atomic cells,
// nested subtrees, and overlay bindings into a detached `ConstructorStorage`
// (`storage`), validates projected qualifications and claim/affine-frontier
// transitions (`operands`), and only then appends the funded rows into
// `TerminalExecution` and commits operand retirements. If any check or storage
// reservation fails midway, live execution state remains untouched.
//
// Submodules divide the staging work by concern:
// - `storage` owns `ConstructorStorage` and `ConstructorValue`, relocating
//   subtrees across all runtime storage tables via `for_constructor_tables!`.
// - `operands` tracks linear claim transport, affine frontier splitting, and
//   consumed-place retirement.
// - `owned_value` captures a self-contained owned value (`StagedOwnedValue`)
//   for resident placement and moves.
// - `byte_fields` validates shared, bounded-owned, and borrowed byte-sequence
//   field initializers.
// - `structural_array` builds both fixed-length structural arrays and
//   stored-length immutable element sequences.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::StructuralRuntimePlace;
use crate::boundary::values::StructuralScalarRuntimeField;
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::execution::TerminalExecution;
use crate::engine::scalar_operations::terminal_scalar_belongs_to_type;
use crate::storage::runtime_rows::RuntimeRows;
use terminal_psi::StructuralAccess;
use terminal_psi::StructuralFieldType;
use terminal_psi::StructuralMultiplicity;
use terminal_psi::StructuralParameterDeclaration;
use terminal_psi::StructuralPathSegment;
use terminal_psi::StructuralTypeShape;

pub(crate) mod byte_fields;
pub(crate) mod owned_value;
pub(crate) mod storage;
pub(crate) mod structural_array;

pub(crate) use operands::ResultClaimOrigin;

pub(crate) mod operands;

use storage::{ConstructorStorage, ConstructorValue};

impl TerminalExecution<'_> {
    pub(crate) fn establish_record(
        &mut self,
        operation: semantic_vocabulary::OperationId,
        result: &terminal_psi::StructuralOperationResult,
        fields: &[terminal_psi::RecordFieldInitializer],
    ) -> Result<(), TerminalInterpretError> {
        if self.structural_values.contains_key(&result.place) {
            return Err(malformed());
        }
        let declaration = self
            .program
            .structural_declaration(result.structural_type)?;
        let StructuralTypeShape::Record {
            fields: declarations,
            ..
        } = &declaration.shape
        else {
            return Err(malformed());
        };
        let declarations = declarations
            .iter()
            .filter(|field| !field.relevance.is_erased());
        if fields.len() != declarations.clone().count() {
            return Err(malformed());
        }
        let mut cursor = self.local_structural_identities.cursor();
        let mut value = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            result.structural_type,
            result.qualifications.clone(),
        );
        let mut storage = ConstructorStorage::new(self.account.as_ref());

        let mut consumed = Vec::new();
        let mut claim_operands = Vec::new();
        let mut frontier = None;
        let checked = self.program.package_sites()?;
        for (binding, declaration) in fields.iter().zip(declarations) {
            if binding.field != declaration.id || declaration.relevance.is_erased() {
                return Err(malformed());
            }
            let field_type = checked
                .field_type(self.current_machine, operation, binding.field)
                .unwrap_or(&declaration.field_type);
            match &binding.value {
                terminal_psi::RecordFieldValue::Uninitialized => continue,
                terminal_psi::RecordFieldValue::Scalar { value: operand, .. }
                | terminal_psi::RecordFieldValue::PendingScalar { value: operand } => {
                    let scalar = self.scalar_value(*operand)?;
                    let matches = field_type.scalar_type() == Some(scalar.scalar_type())
                        || matches!(
                            (field_type.scalar_type(), scalar.scalar_type()),
                            (
                                Some(semantic_vocabulary::ScalarType::Callable(dst)),
                                semantic_vocabulary::ScalarType::Callable(src),
                            ) if self
                                .program
                                .catalogs
                                .execution
                                .callables
                                .structural_widens_from(dst, src)
                        )
                        || checked.repacked_field(self.current_machine, operation, binding.field).is_some_and(|origin| {
                            matches!(scalar.scalar_type(), semantic_vocabulary::ScalarType::Callable(actual)
                                if checked.admits_descriptor(&self.program.catalogs, self.current_machine, origin, actual))
                        });
                    if !matches || !terminal_scalar_belongs_to_type(&scalar) {
                        return Err(malformed());
                    }
                    storage.stage_scalar_endpoint(
                        &crate::storage::primitive_storage::PrimitiveStorageEndpoint::ScalarField(
                            StructuralScalarRuntimeField::member(
                                StructuralRuntimePlace::from(&value),
                                binding.field,
                            ),
                        ),
                        scalar,
                    )?;
                }
                terminal_psi::RecordFieldValue::Structural(argument) => {
                    claim_operands.push((
                        argument,
                        vec![StructuralPathSegment::Field(declaration.identity)],
                    ));
                    let child = ConstructorValue::resolve(self, argument)?;
                    let field_prefix = [StructuralPathSegment::Field(declaration.identity)];
                    if *field_type != declaration.field_type {
                        let mut actual_rows = Vec::new();
                        child.append_memberships(&field_prefix, &mut actual_rows);
                        let (actual_whole, actual_projected) =
                            terminal_psi::StructuralPathQualification::select(
                                &[],
                                &actual_rows,
                                &field_prefix,
                            );
                        let (public_whole, public_projected) =
                            terminal_psi::StructuralPathQualification::select(
                                &[],
                                &result.projected_qualifications,
                                &field_prefix,
                            );
                        let op_ref = self
                            .program
                            .verified_machine(self.current_machine)?
                            .operations()
                            .find(|candidate| candidate.id == operation)
                            .ok_or_else(malformed)?;
                        if !checked.field_memberships(
                            &self.program.catalogs,
                            self.current_machine,
                            op_ref,
                            declaration.id,
                            &terminal_semantics::structural_qualifications::Memberships {
                                whole: public_whole,
                                projected: public_projected,
                            },
                            &terminal_semantics::structural_qualifications::Memberships {
                                whole: actual_whole,
                                projected: actual_projected,
                            },
                        ) {
                            return Err(malformed());
                        }
                        for row in &result.projected_qualifications {
                            if row.path.first() == field_prefix.first() {
                                value.projected_qualifications.push(row.clone());
                            }
                        }
                    } else {
                        child
                            .append_memberships(&field_prefix, &mut value.projected_qualifications);
                    }
                    let frontier_mut =
                        frontier.get_or_insert_with(|| self.live_affine_frontier.clone());
                    if let Some(bytes) = self.prepare_constructor_byte_field(
                        declaration,
                        argument,
                        &child,
                        frontier_mut,
                        &mut consumed,
                    )? {
                        storage.stage_byte_field(
                            crate::boundary::values::StructuralByteSequenceRuntimeField {
                                parent: StructuralRuntimePlace::from(&value),
                                namespace:
                                    crate::boundary::values::StructuralFieldNamespace::Member,
                                field: binding.field,
                            },
                            bytes,
                        )?;
                        continue;
                    }
                    if field_type.atomic_cell_type().is_some()
                        && *field_type == declaration.field_type
                    {
                        let transfers_custody =
                            self.stage_constructor_operand(argument, frontier_mut, &mut consumed)?;
                        storage.stage_atomic_field(
                            self,
                            declaration,
                            argument,
                            &child,
                            crate::boundary::values::StructuralScalarRuntimeField {
                                parent: StructuralRuntimePlace::from(&value),
                                namespace:
                                    crate::boundary::values::StructuralFieldNamespace::Member,
                                field: binding.field,
                            },
                            transfers_custody,
                        )?;
                        continue;
                    }
                    if argument.access != StructuralAccess::Owned
                        || *field_type != StructuralFieldType::Structural(child.structural_type())
                    {
                        return Err(malformed());
                    }
                    let transfers_custody =
                        self.stage_constructor_operand(argument, frontier_mut, &mut consumed)?;
                    let home = StructuralRuntimePlace {
                        opaque_identity: value.opaque_identity,
                        path: vec![StructuralPathSegment::Field(declaration.identity)],
                    };
                    storage.stage(self, argument, &child, &home, transfers_custody)?;
                    if *field_type != declaration.field_type
                        && matches!(
                            self.structural_declaration(child.structural_type())?.shape,
                            StructuralTypeShape::Record { .. }
                        )
                    {
                        storage.stage_package_owner(home, child.structural_type())?;
                    }
                }
            }
        }
        if value.projected_qualifications.len() > 1 {
            if !value.projected_qualifications.is_sorted() {
                value.projected_qualifications.sort();
            }
            value.projected_qualifications.dedup();
        }
        storage.validate_projected_memberships(
            self,
            &value,
            result.projected_qualifications.iter().filter(|row| {
                !terminal_psi::uninitialized_constructor_member(
                    &declaration.shape,
                    None,
                    fields,
                    &row.path,
                )
            }),
        )?;
        storage.publish_construction(
            self,
            result,
            value,
            &claim_operands,
            frontier,
            &consumed,
            Some((None, fields)),
        )?;
        self.local_structural_identities.commit_cursor(cursor);
        Ok(())
    }
    // Owned unrestricted arguments are passed by value: mint a fresh opaque
    // identity and stage a detached copy so mutations in the callee cannot
    // alias the caller's live storage.
    pub(crate) fn stage_owned_value_arguments(
        &self,
        parameters: &[StructuralParameterDeclaration],
        values: &mut RuntimeRows<semantic_vocabulary::PlaceId, TerminalStructuralValue>,
        cursor: &mut Option<u64>,
    ) -> Result<ConstructorStorage, TerminalInterpretError> {
        if !parameters.iter().any(|parameter| {
            parameter.access == StructuralAccess::Owned
                && parameter.multiplicity == StructuralMultiplicity::Unrestricted
        }) {
            return Ok(ConstructorStorage::new(None));
        }
        let mut payload = ConstructorStorage::new(self.account.as_ref());
        let types = self.structural_types();
        for parameter in parameters {
            if parameter.access != StructuralAccess::Owned
                || parameter.multiplicity != StructuralMultiplicity::Unrestricted
            {
                continue;
            }
            let declaration = types.declaration(&parameter.structural_type)?;
            let composite = declaration.shape.is_composite_shape();
            let primitive = match declaration.shape {
                StructuralTypeShape::PrimitiveScalar(scalar_type) => Some(scalar_type),
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => None,
            };
            if !composite && primitive.is_none() && !declaration.is_bounded_owned_byte_sequence() {
                continue;
            }
            let value = values.get_mut(&parameter.place).ok_or(
                TerminalInterpretError::VerifiedStructuralPlaceMissing(parameter.place),
            )?;
            let source = StructuralRuntimePlace::from(&*value);
            let identity = self.local_structural_identities.allocate_staged(cursor)?;
            if let Some(scalar_type) = primitive {
                let (storage, actual, shared_view) =
                    self.primitive_view_access(value, &[], scalar_type, false)?;
                let scalar = self.read_primitive_storage(
                    parameter.place,
                    storage,
                    actual,
                    scalar_type,
                    shared_view,
                )?;
                payload.stage_scalar_endpoint(
                    &crate::storage::primitive_storage::PrimitiveStorageEndpoint::Scalar(
                        StructuralRuntimePlace {
                            opaque_identity: identity,
                            path: Vec::new(),
                        },
                    ),
                    scalar,
                )?;
            } else if composite {
                payload.stage_subtree(
                    self,
                    &source,
                    &StructuralRuntimePlace {
                        opaque_identity: identity,
                        path: Vec::new(),
                    },
                    false,
                )?;
            }
            value.opaque_identity = identity;
            value.path.clear();
        }
        Ok(payload)
    }
}
