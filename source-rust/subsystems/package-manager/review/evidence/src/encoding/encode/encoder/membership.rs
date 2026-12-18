// Implements `Encoder`'s membership-observer mode and identity observation
// hooks for traversing a package policy baseline without emitting bytes.

use super::{Encoder, PackageReviewEncodingError};
use crate::encoding::encode::membership::{Observer, PackagePolicyMembershipError};

impl<'identity> Encoder<'identity> {
    pub(in crate::encoding::encode) fn policy_membership(
        observer: &'identity mut dyn Observer,
    ) -> Self {
        Self {
            membership: Some(observer),
            write_binary: false,
            ..Self::policy_bounded(usize::MAX)
        }
    }

    pub(in crate::encoding) fn membership_error(&self) -> Option<PackagePolicyMembershipError> {
        self.membership_error
    }

    // First error wins so subsequent unwinding hooks cannot overwrite the
    // originating membership failure.
    pub(super) fn record_membership_result(
        &mut self,
        result: Result<(), PackagePolicyMembershipError>,
    ) {
        if self.membership_error.is_none() {
            self.membership_error = result.err();
        }
    }

    pub(crate) fn observe_type_identity(
        &mut self,
        identity: &str,
        declared_lifetimes: Option<usize>,
    ) -> Result<(), PackageReviewEncodingError> {
        if let Some(observer) = &mut self.membership {
            let result = match declared_lifetimes {
                Some(count) => observer.declared_type_identity(identity, count),
                None => observer.type_identity(identity),
            };
            self.record_membership_result(result);
        }
        self.check()
    }

    pub(crate) fn static_argument(
        &mut self,
        argument: &crate::record::PackageReviewTypeIdentity,
    ) -> Result<(), PackageReviewEncodingError> {
        if let Some(observer) = &mut self.membership {
            let result = observer.static_argument(&argument.canonical);
            self.record_membership_result(result);
        }
        self.string_field("canonical", &argument.canonical)
    }

    pub(crate) fn observe_service_application(
        &mut self,
        identity: &str,
    ) -> Result<(), PackageReviewEncodingError> {
        if let Some(observer) = &mut self.membership {
            let result = observer.service_application(identity);
            self.record_membership_result(result);
        }
        self.check()
    }

    pub(crate) fn observe_static_argument(
        &mut self,
        identity: &str,
    ) -> Result<(), PackageReviewEncodingError> {
        if let Some(observer) = &mut self.membership {
            let result = observer.static_argument(identity);
            self.record_membership_result(result);
        }
        self.check()
    }

    pub(crate) fn observe_nominal_path(
        &mut self,
        path: &str,
    ) -> Result<(), PackageReviewEncodingError> {
        if let Some(observer) = &mut self.membership {
            let result = observer.nominal_path(path);
            self.record_membership_result(result);
        }
        self.check()
    }
}
