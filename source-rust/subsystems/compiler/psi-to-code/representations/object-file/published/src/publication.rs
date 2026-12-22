// Issued body object publications, optional audit-replay containers, and placement verification.

use crate::issuer::ObjectPublisher;
use crate::placed_body::{
    PlacedBodyEvidence, PlacedFunctionText as IssuedPlacedText, RetainedFrameApplication,
};
use crate::sections::{BodyObjectError, FunctionObjectSections};
use machine_code::code_layout::{NativeCodeLayout, NativeCodeLayoutError};
use native_object::{RelocationFreeObjectError, RelocationFreeObjectPlan};
use std::sync::Arc;

pub type BodyPublication =
    machine_code::layout::EncodedBodyPublication<Arc<physical_program::BoundBodyContracts>>;
pub type PlacedFunctionText = IssuedPlacedText<BodyPublication>;

/// Linkable object sections, physical source evidence, and any requested audit inputs.
/// Only object construction can issue the three together.
///
/// ```compile_fail,E0308
/// fn forge(
///     publication: published_object::ObjectPublication,
///     sections: std::sync::Arc<published_object::FunctionObjectSections>,
/// ) {
///     let _ = published_object::PublishedFunctionObject::issue((), publication, sections, None);
/// }
/// ```
pub struct PublishedFunctionObject {
    publication: ObjectPublication,
    sections: Arc<FunctionObjectSections>,
    replay: Option<Arc<StagedOptimizedRelocationFreeObjectContainer>>, // Present only when audit retention is requested.
}

impl PublishedFunctionObject {
    pub fn issue(
        _: ObjectPublisher,
        publication: ObjectPublication,
        sections: Arc<FunctionObjectSections>,
        replay: Option<Arc<StagedOptimizedRelocationFreeObjectContainer>>,
    ) -> Self {
        Self {
            publication,
            sections,
            replay,
        }
    }

    pub fn publication(&self) -> &ObjectPublication {
        &self.publication
    }

    pub fn sections(&self) -> &FunctionObjectSections {
        &self.sections
    }

    pub fn shared_sections(&self) -> Arc<FunctionObjectSections> {
        Arc::clone(&self.sections)
    }

    /// Independent replay verifies the retained physical inputs against this
    /// settled layout when audit retention is active.
    pub fn relaxed_layout_for_audit(&self) -> Option<&machine_code::OptimizedMachineLayout> {
        self.replay
            .as_deref()
            .map(|replay| replay.frame_application_for_audit().relaxed_layout())
    }

    pub fn into_parts(
        self,
    ) -> (
        ObjectPublication,
        FunctionObjectSections,
        Option<Arc<StagedOptimizedRelocationFreeObjectContainer>>,
    ) {
        (
            self.publication,
            Arc::unwrap_or_clone(self.sections),
            self.replay,
        )
    }

    pub fn into_shared_parts(
        self,
    ) -> (
        ObjectPublication,
        Arc<FunctionObjectSections>,
        Option<Arc<StagedOptimizedRelocationFreeObjectContainer>>,
    ) {
        (self.publication, self.sections, self.replay)
    }
}

#[derive(Debug)]
#[must_use = "a staged object container owns its complete text-section custody"]
pub struct StagedOptimizedRelocationFreeObjectContainer {
    sections: Arc<FunctionObjectSections>,
    publication: ObjectPublication,
    source: PlacedFunctionText,
    frame_application: RetainedFrameApplication,
}

impl StagedOptimizedRelocationFreeObjectContainer {
    pub fn issue(
        _: ObjectPublisher,
        sections: Arc<FunctionObjectSections>,
        publication: ObjectPublication,
        source: PlacedFunctionText,
        frame_application: RetainedFrameApplication,
    ) -> Self {
        Self {
            sections,
            publication,
            source,
            frame_application,
        }
    }

    pub fn published_object(&self) -> PublishedFunctionObject {
        PublishedFunctionObject {
            replay: None,
            publication: self.publication.clone(),
            sections: Arc::clone(&self.sections),
        }
    }

    pub fn sections(&self) -> &FunctionObjectSections {
        &self.sections
    }

    pub fn shared_sections(&self) -> Arc<FunctionObjectSections> {
        Arc::clone(&self.sections)
    }

    pub fn original_encoding(&self) -> Option<&machine_code::layout::PhysicalEncodingReadback> {
        self.source.contracts().original_encoding()
    }

    /// Share the placed code, object relocations and body evidence that image
    /// construction consumes.
    pub fn publication(&self) -> ObjectPublication {
        self.publication.clone()
    }

    pub fn frame_application_for_audit(&self) -> &RetainedFrameApplication {
        &self.frame_application
    }

    /// Independently check the physical roots and frame of supplied placed code
    /// against the bindings issued for this object.
    pub fn verify_placement(
        &self,
        placed: &PlacedFunctionText,
    ) -> Result<(), RelocationFreeObjectContainerError> {
        if self.publication.contracts.needs_installed_branch_checks()
            != placed.placed_body().has_installed_branch_checks()
        {
            return Err(RelocationFreeObjectContainerError::PublicationMismatch);
        }
        let placed_text = placed.shared_text_section();
        if !Arc::ptr_eq(&self.publication.text, &placed_text)
            && self.publication.text != placed_text
        {
            return Err(RelocationFreeObjectContainerError::PublicationMismatch);
        }
        let placed_activations = placed.shared_fixed_activations();
        if !Arc::ptr_eq(&self.publication.fixed_activations, &placed_activations)
            && self.publication.fixed_activations != placed_activations
        {
            return Err(RelocationFreeObjectContainerError::PublicationMismatch);
        }
        if !Arc::ptr_eq(&self.publication.contracts, &placed.contracts().body)
            && self.publication.contracts != placed.contracts().body
        {
            return Err(RelocationFreeObjectContainerError::PublicationMismatch);
        }
        let encoded = placed.encoding_subject();
        let bound = self
            .publication
            .contracts
            .encoding_subject(encoded.frame.clone())
            .map_err(|_| RelocationFreeObjectContainerError::PublicationMismatch)?;
        if bound != encoded {
            return Err(RelocationFreeObjectContainerError::PublicationMismatch);
        }
        Ok(())
    }

    pub fn installation_authority(&self) -> &installation_admission::BoundInstallationAuthority {
        &self.publication.contracts.installations
    }

    pub const fn source(&self) -> &PlacedFunctionText {
        &self.source
    }

    pub fn object(&self) -> &RelocationFreeObjectPlan {
        self.publication.object()
    }

    pub fn emission_facts(&self) -> &physical_program::EmissionFacts {
        &self.publication.contracts.facts
    }

    pub fn same_text(&self, other: &Self) -> bool {
        self.publication.same_text(&other.publication)
    }
}

/// The complete current records needed to interpret an object's placed code.
/// Construction is restricted to the object producer; independent admission
/// compares these records with the explicitly retained originals.
#[derive(Debug, Clone, Eq)]
pub struct ObjectPublication {
    contracts: Arc<physical_program::BoundBodyContracts>,
    object: Arc<RelocationFreeObjectPlan>,
    text: Arc<machine_code::RelocationFreeTextSectionPlacement>,
    native_layouts: Result<Arc<[NativeCodeLayout]>, NativeCodeLayoutError>,
    body: Arc<PlacedBodyEvidence>,
    fixed_activations: Arc<[encoded_body::entries::IssuedFixedActivationCall]>,
}

// Short-circuit each Arc field by pointer identity before falling back to
// deep structural comparison, since clones of one issuance share every Arc.
impl PartialEq for ObjectPublication {
    fn eq(&self, other: &Self) -> bool {
        (Arc::ptr_eq(&self.object, &other.object) || *self.object == *other.object)
            && (Arc::ptr_eq(&self.text, &other.text) || *self.text == *other.text)
            && (Arc::ptr_eq(&self.fixed_activations, &other.fixed_activations)
                || *self.fixed_activations == *other.fixed_activations)
            && (Arc::ptr_eq(&self.contracts, &other.contracts)
                || *self.contracts == *other.contracts)
            && (Arc::ptr_eq(&self.body, &other.body) || *self.body == *other.body)
            && match (&self.native_layouts, &other.native_layouts) {
                (Ok(left), Ok(right)) => Arc::ptr_eq(left, right) || *left == *right,
                (Err(left), Err(right)) => left == right,
                _ => false,
            }
    }
}

impl ObjectPublication {
    pub fn issue(
        _: ObjectPublisher,
        contracts: Arc<physical_program::BoundBodyContracts>,
        object: Arc<RelocationFreeObjectPlan>,
        text: Arc<machine_code::RelocationFreeTextSectionPlacement>,
        native_layouts: Result<Arc<[NativeCodeLayout]>, NativeCodeLayoutError>,
        body: Arc<PlacedBodyEvidence>,
        fixed_activations: Arc<[encoded_body::entries::IssuedFixedActivationCall]>,
    ) -> Self {
        Self {
            contracts,
            object,
            text,
            native_layouts,
            body,
            fixed_activations,
        }
    }

    pub fn fixed_activations(&self) -> &[encoded_body::entries::IssuedFixedActivationCall] {
        &self.fixed_activations
    }

    /// Clones of one publication share the object issued for that body.
    pub fn same_issuance(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.object, &other.object)
    }

    pub fn emission_facts(&self) -> &physical_program::EmissionFacts {
        &self.contracts.facts
    }

    pub fn installation_authority(
        &self,
    ) -> &Arc<installation_admission::BoundInstallationAuthority> {
        &self.contracts.installations
    }

    pub fn bindings(&self) -> &machine_code::import_code::EncodedBodyBindings {
        &self.body.bindings
    }

    pub fn body(&self) -> &PlacedBodyEvidence {
        &self.body
    }

    pub fn object(&self) -> &RelocationFreeObjectPlan {
        &self.object
    }

    /// Releases the shared handle fields so callers with worker pools can
    /// tear down large placed text and object tables concurrently.
    pub fn into_drop_parts(
        self,
    ) -> (
        Arc<physical_program::BoundBodyContracts>,
        Arc<RelocationFreeObjectPlan>,
        Arc<machine_code::RelocationFreeTextSectionPlacement>,
        Arc<PlacedBodyEvidence>,
    ) {
        let Self {
            contracts,
            object,
            text,
            native_layouts,
            body,
            fixed_activations,
        } = self;
        drop(native_layouts);
        drop(fixed_activations);
        (contracts, object, text, body)
    }

    pub fn native_code_layouts(&self) -> Result<Arc<[NativeCodeLayout]>, NativeCodeLayoutError> {
        self.native_layouts.clone()
    }

    pub fn text(&self) -> &machine_code::RelocationFreeTextSectionPlacement {
        &self.text
    }

    /// Two publications place the same code when their placed text sections
    /// are equal. Clones of one publication share the text and compare by address.
    #[inline]
    pub fn same_text(&self, other: &Self) -> bool {
        (Arc::ptr_eq(&self.text, &other.text) || self.text == other.text)
            && (Arc::ptr_eq(&self.fixed_activations, &other.fixed_activations)
                || self.fixed_activations == other.fixed_activations)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RelocationFreeObjectContainerError {
    Sections(BodyObjectError),
    PublicationMismatch,
    InvalidObject(RelocationFreeObjectError),
    LengthOverflow,
    MissingSemanticEntry,
    ArtifactMismatch,
}

impl std::fmt::Display for RelocationFreeObjectContainerError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "relocation-free optimizer object custody failed: {self:?}"
        )
    }
}

impl std::error::Error for RelocationFreeObjectContainerError {}
