//! Types, carriers, casts, families, applications, templates, signatures, quotients, reflection, constants, and float meaning.

#[path = "typing/generics/applications.rs"]
pub(in crate::read) mod applications;
pub(in crate::read) mod carriers;
pub(in crate::read) mod casts;
pub(in crate::read) mod constant_values;
pub(in crate::read) mod families;
pub(in crate::read) mod float_meaning;
#[path = "typing/generics/nominal_applications.rs"]
pub(in crate::read) mod nominal_applications;
pub(crate) mod quotients;
pub(in crate::read) mod record_transport;
pub(in crate::read) mod reflection;
#[path = "typing/signature/signature.rs"]
pub(in crate::read) mod signature;
#[path = "typing/generics/static_contexts.rs"]
pub(in crate::read) mod static_contexts;
#[path = "typing/generics/templates.rs"]
pub(crate) mod templates;
#[path = "typing/generics/type_equations.rs"]
pub(in crate::read) mod type_equations;
#[path = "typing/generics/type_parameters.rs"]
pub(in crate::read) mod type_parameters;
pub(in crate::read) mod types;
