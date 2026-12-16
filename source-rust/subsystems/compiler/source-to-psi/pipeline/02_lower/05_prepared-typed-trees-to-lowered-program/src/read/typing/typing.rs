//! Types, carriers, casts, families, applications, templates, signatures, quotients, reflection, constants, and float meaning.

#[path = "generics/applications.rs"]
pub(in crate::read) mod applications;
pub(in crate::read) mod carriers;
pub(in crate::read) mod casts;
pub(in crate::read) mod constant_values;
pub(in crate::read) mod families;
pub(in crate::read) mod float_meaning;
#[path = "generics/nominal_applications.rs"]
pub(in crate::read) mod nominal_applications;
pub(crate) mod quotients;
pub(in crate::read) mod record_transport;
pub(in crate::read) mod reflection;
#[path = "signature/signature.rs"]
pub(in crate::read) mod signature;
#[path = "generics/static_contexts.rs"]
pub(in crate::read) mod static_contexts;
#[path = "generics/templates.rs"]
pub(crate) mod templates;
#[path = "generics/type_equations.rs"]
pub(in crate::read) mod type_equations;
#[path = "generics/type_parameters.rs"]
pub(in crate::read) mod type_parameters;
pub(in crate::read) mod types;
