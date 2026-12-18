// Provider-review entry module that joins published services and selected provider
// plans to their checked source declarations, feeding canonical provider and service
// inventories into `package_review::policy`.

pub(in crate::planning::package_review) mod providers;
