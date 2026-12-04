# Chapter 21: Reflection

Reflection lets serializers, inspectors, and layout policies walk a type's
fields without hand-written boilerplate. It runs at compile time and expands to
ordinary typed code.

## Visit a record's fields

```omega
use {omega}/language/core/reflect/reflect.omg;

data Player {
    health: u32;
    speed: f32;
}

machine show_player_field<Value>(
    output: @mutable InspectorOutput,
    field: |reflect|::FieldInfo,
    value: @Value
)
    requires Value == u32 || Value == f32
{
    transition {
        Value == u32 -> show_u32(output, field.name, value),
        Value == f32 -> show_f32(output, field.name, value)
    }
}

machine inspect_player(player: @Player, output: @mutable InspectorOutput) {
    |reflect|::visit_runtime_fields::<Player, show_player_field>(player, output);
}
```

The compiler specializes `show_player_field` once per field in declaration
order. Adding a field with an unhandled type fails to compile at that field, so
nothing is skipped silently. Recurse into nested records yourself.

## Describe declarations

```omega
|reflect|::schema::<Player>()          // fields, cases, names, and types
|reflect|::field(Player::health)       // one field
|reflect|::callable(inspect_player)    // one machine
```

These return compile-time descriptors of declarations (including
`|reflect|::parameter` for boundary formals). To read a field at runtime, write
`player.health`; to get its byte offset, ask its
[layout](chapter_20_memory_layout_abi.md).

## Serializers and access rules

Serializers pair field visiting with compile-time encoder selection:

```text
Compile time: field type + field descriptor -> selected encoder
Runtime:      selected encoder + field borrow + output -> encoded bytes
```

Encoders bind to declarations rather than field-name strings, so renaming a
field cannot silently switch encoders. On a sum type, the visitor reports the
active case and reads only that payload.

Reflection grants no extra privileges: visitors receive ordinary borrows and
cannot bypass a domain's access policy.

## Where next

[Chapter 22](chapter_22_inline_assembly.md) covers inline assembly. Complete
rules, including the encoder-selection API, are in
[reflection](../spec/language/reflection.md).
