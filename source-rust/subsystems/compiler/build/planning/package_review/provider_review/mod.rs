// Provider-review entry module that joins published services, selected provider
// plans, and evaluated target native bindings to their checked source declarations,
// feeding canonical provider, service, calling-plan, and native-binding inventories
// into `package_review::policy`.

mod calling {
    mod physical;
    pub(super) use physical::project;
}
pub(in crate::planning::package_review) mod boundary_applications;
pub(in crate::planning::package_review) mod external_supplies;
pub(in crate::planning::package_review) mod native_bindings;
pub(in crate::planning::package_review) mod providers;
