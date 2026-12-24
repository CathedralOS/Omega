// Support module for `image-emission`: wraps Stage 14's issued
// `ObjectPublication` and `FunctionObjectSections` behind a closed read-only
// carrier so image emission cannot reach back into source/producer state.

//! Closed input to object publication and its independent byte checks.
//! No producer, selected instruction graph or source lookup capability escapes
//! into the image through this carrier. Original programs belong to replay only.
use crate::FunctionFragmentObjectArtifactError as Error;
use machine_code::placed_body::NativeBodyReadback;
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ObjectEmissionInput {
    publication: published_object::ObjectPublication,
    sections: Arc<published_object::FunctionObjectSections>,
    pub termination: Result<(), Arc<str>>, // Pre-formatted physical termination check result from `publication.emission_facts()`.
}

impl ObjectEmissionInput {
    pub fn from_issued(
        publication: published_object::ObjectPublication,
        sections: Arc<published_object::FunctionObjectSections>,
    ) -> Self {
        let termination = publication
            .emission_facts()
            .physical
            .termination
            .clone()
            .map_err(|detail| {
                Arc::from(Error::PhysicalSourceObservation(detail.into()).to_string())
            });
        Self {
            publication,
            sections,
            termination,
        }
    }
    pub fn readback(&self) -> &NativeBodyReadback {
        self.publication.body().code()
    }
    pub fn publication(&self) -> &published_object::ObjectPublication {
        &self.publication
    }
    pub fn sections(&self) -> &published_object::FunctionObjectSections {
        &self.sections
    }
    pub fn emission_facts(&self) -> &physical_program::EmissionFacts {
        self.publication.emission_facts()
    }
    pub fn text_section(&self) -> &machine_code::RelocationFreeTextSectionPlacement {
        self.publication.text()
    }
    pub fn fragments(&self) -> &machine_code::FunctionFragmentEmissionPlan {
        &self.readback().frame_application.fragments
    }
    pub fn frame_layout(&self) -> &machine_code::TargetFrameLayoutPlan {
        &self.readback().frame
    }
    pub fn installation_authority(
        &self,
    ) -> &Arc<installation_admission::BoundInstallationAuthority> {
        self.publication.installation_authority()
    }
}
