/*
Queries describe selected types using the caller's visibility. Construction
stays here; language semantics owns the shared type descriptions. Consumers
keep the original query and its complete description. Descriptions alone grant
no permission to call a function or access storage.
*/

pub mod reflection;
