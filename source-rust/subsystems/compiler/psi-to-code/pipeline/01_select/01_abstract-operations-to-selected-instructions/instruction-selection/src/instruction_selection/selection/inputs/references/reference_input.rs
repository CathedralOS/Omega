// Validates reference establishment (`EstablishReference`, `UpgradeMutability`,
// `EstablishAccessReference`, `BorrowAt`), referent projections, borrowed call
// arguments, and uniform scalar-reference codecs.

use crate::instruction_selection::structural_inputs::structural_reference_input::{
    PointerSlot, RuntimeElement, borrowed_projection_geometry_at, projected_scalar_codec_at,
    reference_formation_geometry_at, reference_projection, scalar_storage_type,
};
use legalized_operations::LegalizedScalarInstructionKind;
use semantic_vocabulary::{PlaceId, StructuralTypeId};
use terminal_psi::{
    StructuralAccess, StructuralMultiplicity, StructuralPathSegment, StructuralTypeShape,
};
use terminal_semantics::descriptor_results::descriptor_value_access_in;

pub(crate) struct ReferenceAddress {
    pub(crate) place: PlaceId, // Root place holding the backing storage or source reference.
    pub(crate) byte_offset: u32, // Static byte offset from the final dereferenced base.
    pub(crate) load_pointer: bool, // True when the base address must be loaded from storage (e.g., referent or resident backing).
    pub(crate) load_codec: bool, // True when a runtime scalar codec must be loaded alongside `load_pointer`.
    pub(crate) codec: Option<runtime_abi::ScalarStorageCodec>, // Static scalar codec when known without loading a runtime descriptor.
    pub(crate) storage: Option<terminal_psi::ReferenceStorageView>, // Explicit storage-view recast, if any.
    pub(crate) pointer_slots: Vec<PointerSlot>, // Intermediate pointer dereferences before reaching `byte_offset`.
    pub(crate) indices: Vec<legalized_operations::LegalizedRuntimeIndexOperand>, // Runtime array indices consumed along the path.
}

pub(crate) struct SourceAccess {
    pub structural_type: StructuralTypeId, // Declared root structural type of the place.
    pub multiplicity: StructuralMultiplicity, // Multiplicity of the place (linear, affine, or unrestricted).
    pub access: StructuralAccess, // Effective borrow or ownership authority (unwrapped for descriptor values).
}

pub(crate) fn source_access(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> Option<SourceAccess> {
    let signature = function.structural.as_ref()?;
    if let Some(parameter) =
        crate::instruction_selection::selection::arrival_parameter_input::parameter(function, place)
    {
        let access = if parameter.access == StructuralAccess::Owned
            && function
                .geometry()
                .declaration(parameter.structural_type)
                .is_ok_and(|descriptor| descriptor.shape.is_view_descriptor())
        {
            descriptor_value_access_in(
                function.declarations(),
                parameter.structural_type,
                parameter.multiplicity,
            )?
        } else {
            parameter.access
        };
        return Some(SourceAccess {
            structural_type: parameter.structural_type,
            multiplicity: parameter.multiplicity,
            access,
        });
    }
    if let Some((_, result)) =
        crate::instruction_selection::selection::aggregate_result_input::operation_result(
            function, place,
        )
    {
        let access = if function
            .geometry()
            .declaration(result.structural_type)
            .is_ok_and(|descriptor| descriptor.shape.is_view_descriptor())
        {
            crate::instruction_selection::selection::established_view_input::view_access(
                function, place,
            )?
        } else {
            StructuralAccess::Owned
        };
        return Some(SourceAccess {
            structural_type: result.structural_type,
            multiplicity: result.multiplicity,
            access,
        });
    }
    let semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
        structural_type, ..
    } = signature.structural_place(place)?.kind
    else {
        return None;
    };
    Some(SourceAccess {
        structural_type,
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: crate::instruction_selection::selection::established_view_input::view_access(
            function, place,
        )?,
    })
}

pub(crate) fn borrowed_scalar_source(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> Option<semantic_vocabulary::ScalarType> {
    let signature = function.structural.as_ref()?;
    let parameter = if let Some((places_unique, parameters_unique)) =
        crate::instruction_selection::selection::place_declaration::active_place_uniqueness(
            function,
        )
        && places_unique
        && parameters_unique
    {
        let declaration = signature.structural_place(place)?;
        match declaration.kind {
            semantic_vocabulary::StructuralPlaceKind::Parameter { position } => signature
                .parameters
                .get(position as usize)
                .filter(|row| row.semantic.place == place)
                .map(|row| &row.semantic)?,
            semantic_vocabulary::StructuralPlaceKind::BlockParameter { block, position }
                if block != function.entry_block =>
            {
                function
                    .block(block)?
                    .structural_parameters
                    .get(position as usize)
                    .filter(|row| row.place == place)?
            }
            semantic_vocabulary::StructuralPlaceKind::BlockParameter { .. }
            | semantic_vocabulary::StructuralPlaceKind::Result
            | semantic_vocabulary::StructuralPlaceKind::OperationResult { .. }
            | semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral { .. }
            | semantic_vocabulary::StructuralPlaceKind::ProviderAttachment { .. }
            | semantic_vocabulary::StructuralPlaceKind::TrivialAffineLocal { .. } => return None,
        }
    } else {
        signature
            .parameters
            .iter()
            .find(|parameter| parameter.semantic.place == place)
            .map(|parameter| &parameter.semantic)
            .or_else(|| {
                function
                    .block_structural_parameters()
                    .find(|parameter| parameter.place == place)
            })?
    };
    (parameter.access != StructuralAccess::Owned).then_some(())?;
    scalar_storage_type(parameter.structural_type, function.geometry())
}

/// Returns the unique static `ScalarStorageCodec` for a borrowed scalar
/// `StructuralBlockParameter` when every incoming edge binding `place` projects
/// concrete backing storage (never a runtime scalar descriptor) with the same
/// codec.
pub(crate) fn uniform_block_parameter_scalar_codec(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> Option<runtime_abi::ScalarStorageCodec> {
    let signature = function.structural.as_ref()?;
    if signature
        .parameters
        .iter()
        .any(|parameter| parameter.semantic.place == place)
    {
        return None;
    }
    let parameter = function
        .block_structural_parameters()
        .find(|parameter| parameter.place == place)?;
    if parameter.access == StructuralAccess::Owned {
        return None;
    }
    scalar_storage_type(parameter.structural_type, function.geometry())?;

    let mut uniform: Option<runtime_abi::ScalarStorageCodec> = None;
    let mut inspect_binding = |binding: &legalized_operations::LegalizedStructuralBinding| -> bool {
        if binding.semantic.parameter != place {
            return true;
        }
        let argument = &binding.semantic.argument;
        let Some(root) = root_type(function, argument.place) else {
            return false;
        };
        let formal = crate::instruction_selection::selection::arrival_parameter_input::parameter(
            function,
            argument.place,
        );
        let Some(geometry) =
            reference_formation_geometry_at(root, formal, &argument.path, function.geometry())
        else {
            return false;
        };
        let is_descriptor = geometry
            .pointer_slots
            .last()
            .is_some_and(|slot| slot.scalar_descriptor)
            || (argument.path.is_empty()
                && borrowed_scalar_source(function, argument.place).is_some());
        if is_descriptor {
            return false;
        }
        let Some(codec) =
            projected_scalar_codec_at(root, formal, &argument.path, function.geometry())
        else {
            return false;
        };
        match uniform {
            None => {
                uniform = Some(codec);
                true
            }
            Some(existing) => existing == codec,
        }
    };

    for block in &function.blocks {
        match &block.terminator {
            legalized_operations::LegalizedScalarTerminator::Jump { successor, .. } => {
                for binding in &successor.structural_bindings {
                    if !inspect_binding(binding) {
                        return None;
                    }
                }
            }
            legalized_operations::LegalizedScalarTerminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                for binding in when_true
                    .structural_bindings
                    .iter()
                    .chain(&when_false.structural_bindings)
                {
                    if !inspect_binding(binding) {
                        return None;
                    }
                }
            }
            legalized_operations::LegalizedScalarTerminator::StructuralCase { cases, .. } => {
                for case in cases.iter() {
                    for binding in case.structural_bindings.iter() {
                        if !inspect_binding(binding) {
                            return None;
                        }
                    }
                }
            }
            legalized_operations::LegalizedScalarTerminator::EliminateEmpty { .. }
            | legalized_operations::LegalizedScalarTerminator::InvokeNoNormal { .. }
            | legalized_operations::LegalizedScalarTerminator::ExternalCompletion { .. }
            | legalized_operations::LegalizedScalarTerminator::Crash { .. }
            | legalized_operations::LegalizedScalarTerminator::PrivilegeExit { .. }
            | legalized_operations::LegalizedScalarTerminator::Return(_)
            | legalized_operations::LegalizedScalarTerminator::ReturnCleanup { .. } => {}
        }
    }
    uniform
}

pub(crate) fn validate_scalar_foreign_export(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    backings: &crate::instruction_selection::selection::foreign_scalar_backings::ForeignScalarBackings<'_>,
    argument: &terminal_psi::StructuralArgument,
    scalar: semantic_vocabulary::ScalarType,
    width: u32,
) -> Result<(), crate::instruction_selection::SelectedInstructionError> {
    if terminal_semantics::reference_storage_export_byte_width(scalar, argument.access)
        .map(u32::from)
        == Some(width)
        || backings.matches(function, argument, width)?
    {
        Ok(())
    } else {
        Err(
            crate::instruction_selection::SelectedInstructionError::custody_because(
                "thin scalar foreign pointer requires the same byte footprint in every backing",
            ),
        )
    }
}

/// The caller asserts ordinary target-layout storage. Scalar references
/// additionally carry its canonical codec into reads, writes and foreign calls.
pub(crate) fn native_address<'row>(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    kind: Option<&'row legalized_operations::LegalizedScalarInstructionKind>,
    scalar_result: Option<legalized_operations::LegalizedValueDefinition>,
    operation: semantic_vocabulary::OperationId,
) -> Option<(
    &'row terminal_psi::StructuralOperationResult,
    semantic_vocabulary::ValueId,
    Option<semantic_vocabulary::ValueId>,
    Option<runtime_abi::ScalarStorageCodec>,
)> {
    let LegalizedScalarInstructionKind::BorrowAt {
        result,
        address,
        element_count,
        shape,
    } = kind?
    else {
        return None;
    };
    let geometry = function.geometry();
    let destination = &geometry.declaration(result.structural_type).ok()?.shape;
    let referent = match (element_count, destination) {
        (Some(_), destination) if destination.native_slice_access().is_some() => None,
        (
            None,
            StructuralTypeShape::Reference {
                referent,
                access: StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow,
            },
        ) => Some(*referent),
        _ => return None,
    };
    if result.multiplicity != StructuralMultiplicity::Affine
        || !result.qualification_establishments.is_empty()
        || !result.claims.is_empty()
        || scalar_result.is_some()
        || crate::instruction_selection::structural_inputs::shape(result.structural_type, geometry)
            != Some(*shape)
        || super::super::aggregate_result_input::home(function, result.place)
            != Some((operation, result))
    {
        return None;
    }
    let codec = match referent.and_then(|referent| scalar_storage_type(referent, geometry)) {
        Some(scalar) => Some(runtime_abi::ScalarStorageCodec::from_scalar(scalar)?),
        None => None,
    };
    Some((result, *address, *element_count, codec))
}

pub(crate) fn establishment(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    kind: Option<&legalized_operations::LegalizedScalarInstructionKind>,
    scalar_result: Option<legalized_operations::LegalizedValueDefinition>,
    operation: semantic_vocabulary::OperationId,
) -> Option<ReferenceAddress> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let (result, source, storage, indices, shape, placed) = match kind? {
        LegalizedScalarInstructionKind::EstablishReference {
            result,
            source,
            storage,
            indices,
            shape,
        } => (result, source, *storage, indices, shape, None),
        LegalizedScalarInstructionKind::UpgradeMutability {
            result,
            source,
            indices,
            shape,
        } => (result, source, None, indices, shape, None),
        LegalizedScalarInstructionKind::EstablishAccessReference {
            result,
            source,
            correspondence,
            indices,
            shape,
        } => (result, source, None, indices, shape, Some(correspondence)),
        _ => return None,
    };
    let signature = function.structural.as_ref()?;
    let declarations = function.geometry();
    if scalar_result.is_some()
        || Some(*shape)
            != crate::instruction_selection::structural_inputs::shape(
                result.structural_type,
                declarations,
            )
        || result.multiplicity != StructuralMultiplicity::Affine
        || !result.qualification_establishments.is_empty()
        || !result.claims.is_empty()
        || crate::instruction_selection::selection::aggregate_result_input::home(
            function,
            result.place,
        ) != Some((operation, result))
    {
        return None;
    }
    let StructuralTypeShape::Reference { access, referent } =
        declarations.declaration(result.structural_type).ok()?.shape
    else {
        return None;
    };
    if source.access == StructuralAccess::Owned
        || !(access == source.access
            || matches!(
                kind?,
                LegalizedScalarInstructionKind::UpgradeMutability { .. }
            ) && access == StructuralAccess::MutableBorrow
                && source.access == StructuralAccess::SharedBorrow
            || source.access == StructuralAccess::MutableBorrow
                && matches!(
                    access,
                    StructuralAccess::SharedBorrow | StructuralAccess::WriteOnlyBorrow
                ))
    {
        return None;
    }
    let root = root_type(function, source.place)?;
    let original_path = &source.path;
    let address_source = match placed {
        Some(backing) => std::borrow::Cow::Owned(backing.address_source(source, declarations)?),
        None => std::borrow::Cow::Borrowed(source),
    };
    let source = address_source.as_ref();
    let semantic_scalar = scalar_storage_type(referent, declarations);
    let (path, through_referent) = match source.path.split_last() {
        Some((StructuralPathSegment::Referent, prefix)) => (prefix, true),
        _ => (source.path.as_slice(), false),
    };
    let formal = super::super::arrival_parameter_input::parameter(function, source.place);
    let geometry = reference_formation_geometry_at(root, formal, path, declarations)?;
    if !crate::instruction_selection::structural_inputs::runtime_indices_match(
        indices,
        &geometry.elements,
    ) {
        return None;
    }
    let byte_offset = geometry.byte_offset;
    let selected = match geometry.selected.as_ref() {
        terminal_psi::StructuralFieldType::Structural(identity) => Some(*identity),
        field @ terminal_psi::StructuralFieldType::Scalar(_)
        | field @ terminal_psi::StructuralFieldType::Atomic(_)
        | field @ terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
        | field @ terminal_psi::StructuralFieldType::BoundedInteger(_)
        | field @ terminal_psi::StructuralFieldType::RefinedScalar(_)
        | field @ terminal_psi::StructuralFieldType::IeeeFloat(_)
        | field @ terminal_psi::StructuralFieldType::ByteSequence(_)
        | field @ terminal_psi::StructuralFieldType::PredicateByteSequence { .. }
        | field @ terminal_psi::StructuralFieldType::Erased { .. } => {
            let contract = if source.access == StructuralAccess::SharedBorrow {
                field
                    .shared_observation_type()
                    .filter(|observed| observed.scalar_type().is_some())
                    .or_else(|| field.canonical_leaf_type())
            } else {
                field.canonical_leaf_type()
            };
            contract.and_then(|contract| {
                contract
                    .leaf_declaration(declarations.iter())
                    .map(|row| row.id)
            })
        }
    };
    let selected_shape = selected.and_then(|identity| {
        declarations
            .declaration(identity)
            .ok()
            .map(|row| &row.shape)
    });
    let (actual, mut load_pointer) = match selected_shape {
        Some(StructuralTypeShape::Reference { referent, .. }) if through_referent => {
            (Some(*referent), true)
        }
        _ => (selected, false),
    };
    load_pointer |= borrowed_scalar_source(function, source.place).is_some();
    load_pointer |= placed.is_some_and(|backing| backing.resident_source().is_some());
    // Without an explicit storage view, dereferencing a pointer to a scalar
    // requires loading the runtime codec from the source descriptor.
    let load_codec = storage.is_none() && semantic_scalar.is_some() && load_pointer;
    let codec = match storage {
        Some(storage) => storage
            .projection_scalar(&declarations.declaration(referent).ok()?.shape)
            .and_then(|stored| {
                // A same-width scalar representation view reinterprets the
                // backing bits under the presented scalar's codec (for
                // example, sign-extending `u8` bits read through `@i8`).
                let presented = semantic_scalar.filter(|logical| {
                    terminal_semantics::reference_storage_byte_width(stored)
                        == terminal_semantics::reference_storage_byte_width(*logical)
                });
                runtime_abi::ScalarStorageCodec::from_scalar(presented.unwrap_or(stored))
            }),
        None if !load_codec && semantic_scalar.is_some() => {
            Some(projected_scalar_codec_at(root, formal, path, declarations)?)
        }
        None => None,
    };
    (if let Some(correspondence) = placed {
        let owner = terminal_semantics::runtime_structural_path_tip(
            function.declarations(),
            root,
            original_path,
        )
        .map(|declaration| declaration.id);
        let mut plans = signature
            .structural_types
            .access_views()
            .iter()
            .filter(|plan| plan.carrier == referent);
        match (plans.next(), plans.next()) {
            (Some(plan), None) => {
                owner == Some(correspondence.source_type())
                    && (correspondence.resident_source().is_some()
                        || actual == Some(correspondence.schema()))
                    && structural_storage_queries::access_reference_validation::validate_backing(
                        declarations,
                        signature.structural_types.access_views(),
                        plan,
                        correspondence.source_type(),
                        correspondence,
                    )
                    .is_ok()
            }
            _ => false,
        }
    } else {
        match storage {
            Some(storage) if storage.window_end.is_some() => {
                storage.stored_scalar.is_none()
                    && declarations
                        .byte_window_recast(root, &source.path, result.structural_type)
                        .is_some()
            }
            Some(storage) if storage.stored_scalar.is_none() => declarations
                .storage_view_source_compatible(
                    root,
                    &source.path,
                    result.structural_type,
                    storage.stored_scalar,
                ),
            Some(storage) => {
                actual.is_some_and(|actual| {
                    terminal_semantics::reference_storage_source_compatible(
                        function.declarations(),
                        actual,
                        result.structural_type,
                        storage.stored_scalar,
                    )
                }) || declarations.storage_view_source_compatible(
                    root,
                    &source.path,
                    result.structural_type,
                    storage.stored_scalar,
                )
            }
            None => terminal_semantics::reference_source_projection_compatible(
                function.declarations(),
                root,
                &source.path,
                result.structural_type,
            ),
        }
    })
    .then(|| ReferenceAddress {
        place: source.place,
        byte_offset,
        load_pointer,
        load_codec,
        codec,
        storage,
        pointer_slots: geometry.pointer_slots,
        indices: indices.to_vec(),
    })
}

pub(crate) fn root_type(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> Option<StructuralTypeId> {
    let signature = function.structural.as_ref()?;
    if let Some((places_unique, parameters_unique)) =
        crate::instruction_selection::selection::place_declaration::active_place_uniqueness(
            function,
        )
        && places_unique
        && parameters_unique
    {
        if let Some(declaration) = signature.structural_place(place) {
            match declaration.kind {
                semantic_vocabulary::StructuralPlaceKind::Parameter { position } => {
                    if let Some(row) = signature.parameters.get(position as usize)
                        && row.semantic.place == place
                    {
                        return Some(row.semantic.structural_type);
                    }
                }
                semantic_vocabulary::StructuralPlaceKind::BlockParameter { block, position }
                    if block != function.entry_block =>
                {
                    if let Some(row) = function
                        .block(block)
                        .and_then(|block| block.structural_parameters.get(position as usize))
                        && row.place == place
                    {
                        return Some(row.structural_type);
                    }
                }
                semantic_vocabulary::StructuralPlaceKind::BlockParameter { .. }
                | semantic_vocabulary::StructuralPlaceKind::Result
                | semantic_vocabulary::StructuralPlaceKind::OperationResult { .. }
                | semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral { .. }
                | semantic_vocabulary::StructuralPlaceKind::ProviderAttachment { .. }
                | semantic_vocabulary::StructuralPlaceKind::TrivialAffineLocal { .. } => {}
            }
        }
    } else {
        let mut parameters =
            crate::instruction_selection::selection::record_input::declared_parameters(function)?
                .filter(|parameter| parameter.place == place);
        if let Some(parameter) = parameters.next() {
            return parameters
                .next()
                .is_none()
                .then_some(parameter.structural_type);
        }
    }
    if let Some((_, result, _, _)) =
        crate::instruction_selection::selection::primitive_local_input::local(function, place)
    {
        return Some(result.structural_type);
    }
    crate::instruction_selection::selection::aggregate_result_input::home(function, place)
        .map(|(_, result)| result.structural_type)
        .or_else(|| {
            let semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
                structural_type,
                ..
            } = signature.structural_place(place)?.kind
            else {
                return None;
            };
            crate::instruction_selection::selection::established_view_input::view_access(
                function, place,
            )?;
            (crate::instruction_selection::selection::established_view_input::view_type(
                function, place,
            ) == Some(structural_type))
            .then_some(structural_type)
        })
}

pub(crate) fn referent_projection<'path>(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
    path: &'path [StructuralPathSegment],
    required_access: StructuralAccess,
) -> Option<(StructuralTypeId, &'path [StructuralPathSegment])> {
    let crossing = path
        .iter()
        .rposition(|segment| *segment == StructuralPathSegment::Referent)?;
    let (structural_type, multiplicity) = if let Some((_, result)) =
        crate::instruction_selection::selection::aggregate_result_input::home(function, place)
    {
        if !result.qualification_establishments.is_empty() || !result.claims.is_empty() {
            return None;
        }
        (result.structural_type, result.multiplicity)
    } else {
        let parameter =
            crate::instruction_selection::selection::arrival_parameter_input::parameter(
                function, place,
            )?;
        if function
            .structural
            .as_ref()?
            .entry_claims
            .iter()
            .any(|claim| claim.input == place)
        {
            return None;
        }
        (parameter.structural_type, parameter.multiplicity)
    };
    if multiplicity == StructuralMultiplicity::Linear {
        return None;
    }
    let source = source_access(function, place)?;
    if source.structural_type != structural_type || source.multiplicity != multiplicity {
        return None;
    }
    let declarations = function.geometry();
    if !terminal_semantics::reference_source_projection_accessible(
        function.declarations(),
        structural_type,
        multiplicity,
        source.access,
        path,
        required_access,
    ) {
        return None;
    }
    let projection = reference_projection(
        structural_type,
        &path[..=crossing],
        required_access,
        None,
        declarations,
    )?;
    Some((projection.selected, &path[crossing + 1..]))
}

pub(crate) fn store_destination<'path>(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    destination: &operation_operands::structural_stores::StructuralScalarStoreDestination,
    path: &'path [StructuralPathSegment],
    required_access: StructuralAccess,
) -> Option<(StructuralTypeId, &'path [StructuralPathSegment])> {
    let admitted = match destination {
        operation_operands::structural_stores::StructuralScalarStoreDestination::OwnedResult {
            producer,
            result,
        } => {
            crate::instruction_selection::selection::aggregate_result_input::home(function, result.place)
                == Some((*producer, result))
        }
        operation_operands::structural_stores::StructuralScalarStoreDestination::OwnedBlockParameter {
            block,
            parameter,
        } => {
            crate::instruction_selection::selection::aggregate_result_input::block_home(function, parameter.place)
                == Some((*block, parameter))
        }
        operation_operands::structural_stores::StructuralScalarStoreDestination::Parameter(parameter) => {
            crate::instruction_selection::selection::arrival_parameter_input::store_destination(function, parameter)
        }
    };
    if !admitted {
        return None;
    }
    referent_projection(function, destination.place(), path, required_access)
}

/// Check the path against the retained declaration. Selection must consume
/// exactly the pointer boundaries and selector ranges supplied by lowering.
pub(crate) fn validate_loan(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    root: &terminal_psi::StructuralParameterDeclaration,
    argument: &terminal_psi::StructuralArgument,
    target: &target_vocabulary::TargetStructuralArgument,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
) -> Option<Vec<RuntimeElement>> {
    use target_vocabulary::StructuralArgumentDerivation as Derivation;

    if argument.path.is_empty()
        || argument.access == StructuralAccess::Owned
        || root.place != argument.place
        || root.structural_type != target.root_structural_type
        || !terminal_semantics::descriptor_source_projection_accessible(
            function.declarations(),
            root.structural_type,
            root.multiplicity,
            root.access,
            &argument.path,
            argument.access,
        )
    {
        return None;
    }
    let declarations = function.geometry();
    let projection = borrowed_projection_geometry_at(
        root.structural_type,
        Some(root),
        &argument.path,
        argument.access,
        Some(target.structural_type),
        declarations,
    )?;
    let selected = projection.selected;
    if selected != target.structural_type
        || projection.byte_offset != target.source_byte_offset
        || !crate::instruction_selection::structural_inputs::runtime_indices_match(
            indices,
            &projection.elements,
        )
    {
        return None;
    }
    if projection.pointer_slots.is_empty() {
        return (target.derivation == Derivation::InlineLoan && target.opened_referent.is_none())
            .then_some(projection.elements);
    }
    let Derivation::IndirectLoan(slots) = &target.derivation else {
        return None;
    };
    if slots.as_ref() != projection.pointer_slots
        || root.access == StructuralAccess::WriteOnlyBorrow
    {
        return None;
    }
    let witnesses = declarations.storage_inputs();
    let valid_witness = match target.opened_referent {
        Some(opened) => {
            witnesses.is_package_witness(selected)
                && witnesses.is_package_witness(opened)
                && selected != opened
                && argument.path.last() == Some(&StructuralPathSegment::Referent)
                && projection.byte_offset == 0
        }
        None => !witnesses.is_package_witness(selected),
    };
    valid_witness.then_some(projection.elements)
}

pub(crate) struct BorrowedReferenceAddress<'input> {
    pub(crate) opened_package: bool,
    pub(crate) pointer_slots: &'input [PointerSlot],
    pub(crate) indices: &'input [legalized_operations::LegalizedRuntimeIndexOperand],
    pub(crate) referent_offset: u32,
    pub(crate) scalar_descriptor: bool,
}

impl<'input> BorrowedReferenceAddress<'input> {
    pub(crate) fn new(
        target: &target_vocabulary::TargetStructuralArgument,
        pointer_slots: &'input [PointerSlot],
        indices: &'input [legalized_operations::LegalizedRuntimeIndexOperand],
    ) -> Option<Self> {
        Some(Self {
            opened_package: target.opened_referent.is_some(),
            pointer_slots,
            indices,
            referent_offset: target.source_byte_offset,
            scalar_descriptor: pointer_slots.last()?.scalar_descriptor,
        })
    }
}
#[cfg(test)]
pub(crate) mod tests;
