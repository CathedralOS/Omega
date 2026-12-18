// We deep-copy syntax items, bodies, expressions, and type references from one
// `SyntaxTrees` forest into another while remapping arena handles, applying
// exact or lexical binder substitutions, and preserving DAG-shared expression
// and match-capture identity within each copied unit. `items` owns the
// `SyntaxCopy` session state and declaration entry points; `bodies` handles
// recursive statement, expression, pattern, and type-reference walks;
// `statement_paths` inspects receiver-member identifier chains in place.

// Scope boundary: this module handles cross-forest cloning and template
// instantiation. Whole-page coordinate rebinding for freshly parsed units is
// derived by `SyntaxRelocate` in `syntax-trees/derive` instead.

pub(crate) mod bodies;
pub(crate) mod items;
pub(crate) mod statement_paths;
