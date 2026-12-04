# Schema descriptions

A [schema](schema.rs) retains the declaration, fields, cases and nominal references visible to its requester. Its [nodes](nodes.rs), [revision](revision.rs) and [runtime image](runtime_image.rs) describe the same checked graph. Decoding an image validates its shape and primitive identities.

An authored type's graph carries its declaring source revision. The bundled library reads that revision and the selected field node to produce the same `FieldInfo` as a direct declaration selection. `fields_from_schema` borrows an existing graph, `fields_count` reports its number of declared fields and `fields_get` returns an optional field in declaration order. [Field enumeration](../../../../../../wiki/spec/language/reflection.md#field-enumeration)

A dependent application retains edges from its declaration to the free type parameters in its subject, including parameters absent from its fields. Each parameter node records its declaring owner and source revision, formal position, parameter identity and selected type. The declaration and each referring field contain the same graph-local handle. Closed applications have an empty parameter list. [Semantic descriptions](../../../../../../wiki/spec/language/reflection.md#semantic-descriptions)

The [source type checker](../../../source-to-psi/representations/typed-trees/definitions/declaration_reflection/mod.rs) settles queries using the requester's visibility. Psi and runtime consumers read the resulting description. [Reflection and runtime visitation](../../../../../../wiki/spec/language/reflection.md)
