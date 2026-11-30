use std::sync::Arc;

use published_object::StagedOptimizedRelocationFreeObjectContainer;
pub use verified_optimization_input::publication::target_replay::RetainedTargetOperations;

pub use machine_code::layout::PhysicalEncodingReadback;

/// The preceding object stage supplies every input to this explicit audit.
///
/// ```compile_fail,E0061
/// fn inject_target(artifact: &mut image_emission::ObjectArtifact, object: std::sync::Arc<published_object::StagedOptimizedRelocationFreeObjectContainer>,
///                  target: image_emission::RetainedTargetOperations) {
///     let _ = artifact.attach_issued_replay(object, Some(target));
/// }
/// ```
#[derive(Debug, Clone)]
pub struct FragmentReplay {
    object: Arc<StagedOptimizedRelocationFreeObjectContainer>,
}

impl FragmentReplay {
    /// Attach the archive only to the completed object that issued its publication.
    pub fn attach_to(
        self,
        artifact: &mut crate::ObjectArtifact,
    ) -> Result<(), diagnostics::Diagnostic> {
        if !self
            .fragment_source()
            .publication()
            .same_issuance(artifact.publication())
            || self.target_source().is_some_and(|original| {
                !original.belongs_to(&artifact.publication().emission_facts().semantic)
            })
        {
            return Err(diagnostics::Diagnostic::error(
                "retained object belongs to another publication",
            ));
        }
        if artifact.fragment_replay.is_some() {
            return Err(diagnostics::Diagnostic::error(
                "object already has retained replay inputs",
            ));
        }
        artifact.fragment_replay = Some(self);
        Ok(())
    }

    pub fn fragment_source(&self) -> &StagedOptimizedRelocationFreeObjectContainer {
        &self.object
    }

    pub fn original_encoding(&self) -> Option<&PhysicalEncodingReadback> {
        self.object.original_encoding()
    }

    pub fn target_source(&self) -> Option<&RetainedTargetOperations> {
        self.object.original_target()
    }
}

impl crate::ObjectArtifact {
    pub fn attach_issued_replay(
        &mut self,
        object: std::sync::Arc<StagedOptimizedRelocationFreeObjectContainer>,
    ) -> Result<(), diagnostics::Diagnostic> {
        FragmentReplay { object }.attach_to(self)
    }

    /// The exact inputs intentionally retained for this body, if requested.
    pub fn fragment_replay(&self) -> Option<&FragmentReplay> {
        self.fragment_replay.as_ref()
    }
}

impl PartialEq for FragmentReplay {
    fn eq(&self, other: &Self) -> bool {
        self.object.object() == other.object.object() && self.object.same_text(&other.object)
    }
}

impl Eq for FragmentReplay {}

pub(crate) fn validate(artifact: &crate::ObjectArtifact) -> Result<(), diagnostics::Diagnostic> {
    super::validation::validate_available(artifact)
        .map_err(|error| diagnostics::Diagnostic::error(error.to_string()))
}
