// Schema extraction and structural compatibility checks for directional wire
// compatibility (`wiki/spec/build/configuration.md#directional-wire-compatibility`,
// `wiki/spec/layouts/codecs.md#presence-and-representation`).
//
// Extracts numbered `#n` fields/variants, `DataMember::Retired(u64)` tombstones,
// `DataVariant::retired_payload_identities`, and canonical toolchain
// `Optional<T>` presence from Product `data` declarations.

use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::{DataDefinition, DataField, DataMember, Item};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::{TypeId, TypeKind, TypePool, TypedSideTable};

/// Canonical normalized wire member extracted from a Product `data` field or
/// sum variant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireSchemaMember {
    pub number: u64,
    pub name: Box<str>,
    pub is_variant: bool,
    pub is_optional: bool,
    pub type_signature: Box<str>,
    pub inner_type_signature: Box<str>,
    pub payload_members: Box<[WireSchemaMember]>,
    pub retired_payload_numbers: Box<[u64]>,
    pub retired_payload_collision: Option<u64>,
    pub duplicate_payload_number: Option<u64>,
    pub unnumbered_payload_members: Box<[Box<str>]>,
}

/// Extracted wire schema for one Product `data` declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireSchemaRecord {
    pub symbol: SymbolId,
    pub display_name: Box<str>,
    pub is_sum_type: bool,
    pub members: Box<[WireSchemaMember]>,
    pub retired_numbers: Box<[u64]>,
    pub retired_collision: Option<u64>,
    pub duplicate_number: Option<u64>,
    pub unnumbered_members: Box<[Box<str>]>,
}

impl WireSchemaRecord {
    /// Returns an error explanation if this schema violates retired-number
    /// disjointness, has duplicate member numbers, or has unnumbered members.
    pub fn structural_error(&self) -> Option<String> {
        if let Some(number) = self.retired_collision {
            return Some(format!(
                "schema `{}` reuses retired member identity #{number}",
                self.display_name
            ));
        }
        if let Some(number) = self.duplicate_number {
            return Some(format!(
                "schema `{}` declares duplicate member identity #{number}",
                self.display_name
            ));
        }
        if let Some(first_unnumbered) = self.unnumbered_members.first() {
            return Some(format!(
                "schema `{}` member `{first_unnumbered}` lacks a stable `#n` wire identity",
                self.display_name
            ));
        }
        for member in &self.members {
            if let Some(number) = member.retired_payload_collision {
                return Some(format!(
                    "schema `{}` variant `{}#{}` reuses retired payload identity #{number}",
                    self.display_name, member.name, member.number
                ));
            }
            if let Some(number) = member.duplicate_payload_number {
                return Some(format!(
                    "schema `{}` variant `{}#{}` declares duplicate payload identity #{number}",
                    self.display_name, member.name, member.number
                ));
            }
            if let Some(first_unnumbered) = member.unnumbered_payload_members.first() {
                return Some(format!(
                    "schema `{}` variant `{}#{}` payload field `{first_unnumbered}` lacks a stable `#n` wire identity",
                    self.display_name, member.name, member.number
                ));
            }
        }
        None
    }

    pub fn has_retired_number(&self, number: u64) -> bool {
        self.retired_numbers.binary_search(&number).is_ok()
    }

    pub fn member_by_number(&self, number: u64) -> Option<&WireSchemaMember> {
        let position = self
            .members
            .binary_search_by_key(&number, |member| member.number)
            .ok()?;
        self.members.get(position)
    }
}

/// Checks whether a `Data` symbol is the canonical toolchain `Optional<T>`
/// declared in `source/library/core/types/option.omg`.
pub(crate) fn is_toolchain_optional_symbol(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    symbol: SymbolId,
) -> bool {
    let Some(handle) = resolved.unique_item_for_symbol(syntax, symbol) else {
        return false;
    };
    let Item::Data(definition) = syntax.root_item(handle) else {
        return false;
    };
    if definition.name.as_str(syntax) != "Optional" {
        return false;
    }
    let Some(file) = sources.get(definition.name.source_span().source_id) else {
        return false;
    };
    if !file.origin.is_toolchain() {
        return false;
    }
    let normalized = file.path.to_string_lossy().replace('\\', "/");
    normalized.ends_with("types/option.omg")
        && resolved.item_symbol(dense_index, handle) == Some(symbol)
}

/// Canonical display label for a `SymbolId` from syntax and sources.
pub(crate) fn symbol_display_name(
    syntax: &SyntaxTrees,
    resolved: &ResolvedSideTable,
    symbol: SymbolId,
) -> Box<str> {
    if let Some(handle) = resolved.unique_item_for_symbol(syntax, symbol) {
        let name = match syntax.root_item(handle) {
            Item::Data(definition) => definition.name.as_str(syntax),
            Item::Trait(definition) => definition.name.as_str(syntax),
            Item::Machine(machine) => machine.name.as_str(syntax),
            Item::Conformance(conformance) => conformance
                .alias
                .as_ref()
                .map(|alias| alias.as_str(syntax))
                .unwrap_or_else(|| conformance.trait_name.as_str(syntax)),
            Item::Const(constant) => constant.declaration.name.as_str(syntax),
            Item::Domain(domain) => domain.name.as_str(syntax),
            Item::Measure(_) => "measure",
            Item::Package(_) => "package",
            Item::TypeAlias(alias) => alias.name.as_str(syntax),
            Item::Use(_) => "use",
        };
        return Box::from(name);
    }
    Box::from(format!("symbol#{}", symbol.raw()))
}

/// Formats a canonical structural signature for a Stage 03 [`TypeId`] so two
/// fields are type-compatible iff their canonical signatures match.
fn format_type_signature(
    syntax: &SyntaxTrees,
    resolved: &ResolvedSideTable,
    type_pool: &TypePool,
    type_id: TypeId,
    depth: u8,
) -> String {
    if depth == 0 {
        return format!("type#{}", type_id.raw());
    }
    let Some(row) = type_pool.row(type_id) else {
        return format!("type#{}", type_id.raw());
    };
    match row.kind {
        TypeKind::Unit => "()".to_owned(),
        TypeKind::Bool => match row.boolean_width() {
            Some(width) => format!("bool{width}"),
            None => "bool".to_owned(),
        },
        TypeKind::Never => "never".to_owned(),
        TypeKind::Str => "str".to_owned(),
        TypeKind::Int => {
            let prefix = if row.data_first == 0 { "u" } else { "i" };
            if row.data_second == 0 {
                "address".to_owned()
            } else {
                format!("{prefix}{}", row.data_second)
            }
        }
        TypeKind::Float => format!("f{}", row.data_second),
        TypeKind::UntypedInt => "untyped_int".to_owned(),
        TypeKind::UntypedFloat => "untyped_float".to_owned(),
        TypeKind::Data => {
            let sym_id = row.data_first;
            match SymbolId::new(sym_id) {
                Some(symbol) => format!(
                    "data:{}#{}",
                    symbol_display_name(syntax, resolved, symbol),
                    sym_id
                ),
                None => format!("data#{sym_id}"),
            }
        }
        TypeKind::GenericParam => format!("param#{}", row.data_first),
        TypeKind::Reference => {
            let mutability = if row.data_second == typed_trees::side_table::REFERENCE_ACCESS_MUTABLE
            {
                "@mutable "
            } else {
                "@"
            };
            let inner = TypeId::new(row.data_first)
                .map(|target| format_type_signature(syntax, resolved, type_pool, target, depth - 1))
                .unwrap_or_else(|| format!("type#{}", row.data_first));
            format!("{mutability}{inner}")
        }
        TypeKind::Slice => {
            let inner = TypeId::new(row.data_first)
                .map(|target| format_type_signature(syntax, resolved, type_pool, target, depth - 1))
                .unwrap_or_else(|| format!("type#{}", row.data_first));
            format!("[{inner}]")
        }
        TypeKind::Array => {
            let inner = TypeId::new(row.data_first)
                .map(|target| format_type_signature(syntax, resolved, type_pool, target, depth - 1))
                .unwrap_or_else(|| format!("type#{}", row.data_first));
            format!("[{inner}; extent#{}]", row.data_second)
        }
        TypeKind::Tuple => {
            let elements = type_pool.arguments_slice(row.data_first, row.data_second);
            let mut rendered = String::from("(");
            for (index, &element_raw) in elements.iter().enumerate() {
                if index > 0 {
                    rendered.push_str(", ");
                }
                let piece = TypeId::new(element_raw)
                    .map(|target| {
                        format_type_signature(syntax, resolved, type_pool, target, depth - 1)
                    })
                    .unwrap_or_else(|| format!("type#{element_raw}"));
                rendered.push_str(&piece);
            }
            rendered.push(')');
            rendered
        }
        TypeKind::GenericInstance => {
            let base = SymbolId::new(row.data_first)
                .map(|symbol| {
                    format!(
                        "{}#{}",
                        symbol_display_name(syntax, resolved, symbol),
                        row.data_first
                    )
                })
                .unwrap_or_else(|| format!("generic#{}", row.data_first));
            let args = type_pool.arguments_slice(row.data_second, row.data_third);
            let mut rendered = format!("{base}<");
            for (index, &arg_raw) in args.iter().enumerate() {
                if index > 0 {
                    rendered.push_str(", ");
                }
                let piece = TypeId::new(arg_raw)
                    .map(|target| {
                        format_type_signature(syntax, resolved, type_pool, target, depth - 1)
                    })
                    .unwrap_or_else(|| format!("type#{arg_raw}"));
                rendered.push_str(&piece);
            }
            rendered.push('>');
            rendered
        }
        TypeKind::Machine => format!("machine#{}:{}", row.data_first, row.data_second),
        TypeKind::MathematicalSort => format!("sort#{}", row.data_first),
        TypeKind::MathematicalInteger => "math_int".to_owned(),
        TypeKind::PolicyInteger => format!("policy_int#{}:{}", row.data_first, row.data_second),
        TypeKind::ConstInteger => format!("const_int#{}", row.data_first),
        TypeKind::ClassifiedScalar => {
            format!("classified#{}:{}", row.data_first, row.data_second)
        }
    }
}

fn extract_field_member(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    sources: &crate::source_inputs::SourceMap,
    field: &DataField,
    number: u64,
) -> WireSchemaMember {
    let field_name = Box::from(field.name.as_str(syntax));
    let type_slot = dense_index.type_reference_slot(field.type_reference);
    let type_id = type_slot.and_then(|slot| typed.type_reference_type(slot));
    let (is_optional, type_signature, inner_type_signature) = match type_id {
        Some(resolved_type) => {
            let full = format_type_signature(syntax, resolved, &typed.type_pool, resolved_type, 8);
            let optional_inner = typed.type_pool.row(resolved_type).and_then(|row| {
                if row.kind != TypeKind::GenericInstance || row.data_third != 1 {
                    return None;
                }
                let owner = SymbolId::new(row.data_first)?;
                if !is_toolchain_optional_symbol(syntax, dense_index, resolved, sources, owner) {
                    return None;
                }
                let args = typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third);
                let inner_id = TypeId::new(*args.first()?)?;
                Some(format_type_signature(
                    syntax,
                    resolved,
                    &typed.type_pool,
                    inner_id,
                    8,
                ))
            });
            match optional_inner {
                Some(inner) => (true, Box::from(full), Box::from(inner)),
                None => (false, Box::from(full.clone()), Box::from(full)),
            }
        }
        None => (false, Box::from("<unresolved>"), Box::from("<unresolved>")),
    };
    WireSchemaMember {
        number,
        name: field_name,
        is_variant: false,
        is_optional,
        type_signature,
        inner_type_signature,
        payload_members: Box::new([]),
        retired_payload_numbers: Box::new([]),
        retired_payload_collision: None,
        duplicate_payload_number: None,
        unnumbered_payload_members: Box::new([]),
    }
}

/// Extracts a [`WireSchemaRecord`] from a Product `data` declaration symbol.
pub fn extract_wire_schema(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    sources: &crate::source_inputs::SourceMap,
    symbol: SymbolId,
) -> WireSchemaRecord {
    let display_name = symbol_display_name(syntax, resolved, symbol);
    let Some(handle) = resolved.unique_item_for_symbol(syntax, symbol) else {
        return WireSchemaRecord {
            symbol,
            display_name,
            is_sum_type: false,
            members: Box::new([]),
            retired_numbers: Box::new([]),
            retired_collision: None,
            duplicate_number: None,
            unnumbered_members: Box::new([]),
        };
    };
    let Item::Data(definition) = syntax.root_item(handle) else {
        return WireSchemaRecord {
            symbol,
            display_name,
            is_sum_type: false,
            members: Box::new([]),
            retired_numbers: Box::new([]),
            retired_collision: None,
            duplicate_number: None,
            unnumbered_members: Box::new([]),
        };
    };
    extract_wire_schema_from_definition(
        syntax,
        dense_index,
        resolved,
        typed,
        sources,
        symbol,
        display_name,
        definition,
    )
}

#[allow(clippy::too_many_arguments)]
fn extract_wire_schema_from_definition(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    sources: &crate::source_inputs::SourceMap,
    symbol: SymbolId,
    display_name: Box<str>,
    definition: &DataDefinition,
) -> WireSchemaRecord {
    let mut members: Vec<WireSchemaMember> = Vec::new();
    let mut retired_numbers: Vec<u64> = Vec::new();
    let mut unnumbered_members: Vec<Box<str>> = Vec::new();
    let mut is_sum_type = false;

    for member in syntax.items.data_members(definition.members) {
        match member {
            DataMember::Retired(number) => {
                retired_numbers.push(*number);
            }
            DataMember::Field(field) => match field.identity {
                Some(number) => {
                    members.push(extract_field_member(
                        syntax,
                        dense_index,
                        resolved,
                        typed,
                        sources,
                        field,
                        number,
                    ));
                }
                None => {
                    unnumbered_members.push(Box::from(field.name.as_str(syntax)));
                }
            },
            DataMember::Variant(variant) => {
                is_sum_type = true;
                match variant.identity {
                    Some(number) => {
                        let mut payload_members: Vec<WireSchemaMember> = Vec::new();
                        let mut unnumbered_payload: Vec<Box<str>> = Vec::new();
                        for payload_field in syntax.items.data_payload_fields(variant.payload) {
                            match payload_field.identity {
                                Some(payload_num) => {
                                    payload_members.push(extract_field_member(
                                        syntax,
                                        dense_index,
                                        resolved,
                                        typed,
                                        sources,
                                        payload_field,
                                        payload_num,
                                    ));
                                }
                                None => {
                                    unnumbered_payload
                                        .push(Box::from(payload_field.name.as_str(syntax)));
                                }
                            }
                        }
                        let mut retired_payload: Vec<u64> =
                            variant.retired_payload_identities.clone();
                        retired_payload.sort_unstable();
                        retired_payload.dedup();
                        payload_members.sort_unstable_by_key(|entry| entry.number);
                        let duplicate_payload_number =
                            find_duplicate_member_number(&payload_members);
                        let retired_payload_collision =
                            find_retired_collision(&payload_members, &retired_payload);
                        members.push(WireSchemaMember {
                            number,
                            name: Box::from(variant.name.as_str(syntax)),
                            is_variant: true,
                            is_optional: false,
                            type_signature: Box::from("variant"),
                            inner_type_signature: Box::from("variant"),
                            payload_members: payload_members.into_boxed_slice(),
                            retired_payload_numbers: retired_payload.into_boxed_slice(),
                            retired_payload_collision,
                            duplicate_payload_number,
                            unnumbered_payload_members: unnumbered_payload.into_boxed_slice(),
                        });
                    }
                    None => {
                        unnumbered_members.push(Box::from(variant.name.as_str(syntax)));
                    }
                }
            }
        }
    }

    retired_numbers.sort_unstable();
    retired_numbers.dedup();
    members.sort_unstable_by_key(|entry| entry.number);
    let duplicate_number = find_duplicate_member_number(&members);
    let retired_collision = find_retired_collision(&members, &retired_numbers);

    WireSchemaRecord {
        symbol,
        display_name,
        is_sum_type,
        members: members.into_boxed_slice(),
        retired_numbers: retired_numbers.into_boxed_slice(),
        retired_collision,
        duplicate_number,
        unnumbered_members: unnumbered_members.into_boxed_slice(),
    }
}

fn find_duplicate_member_number(sorted_members: &[WireSchemaMember]) -> Option<u64> {
    sorted_members
        .windows(2)
        .find_map(|pair| (pair[0].number == pair[1].number).then_some(pair[0].number))
}

fn find_retired_collision(
    sorted_members: &[WireSchemaMember],
    sorted_retired: &[u64],
) -> Option<u64> {
    sorted_members.iter().find_map(|member| {
        sorted_retired
            .binary_search(&member.number)
            .ok()
            .map(|_| member.number)
    })
}

/// Result of checking directional structural compatibility from `sender` to
/// `receiver` under a given unknown-member handling policy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SchemaTransferCheck {
    Compatible { unknown_sender_members: usize },
    Incompatible(Box<str>),
}

/// Checks whether a `receiver` schema can decode every value emitted by `sender`
/// when `receiver` rejects unknown members (`reject_unknown == true` for
/// `StrictDecode`) or accepts them (`reject_unknown == false` for
/// `ProjectingDecode`/`PreservingDecode`).
pub fn check_schema_transfer(
    sender: &WireSchemaRecord,
    receiver: &WireSchemaRecord,
    reject_unknown: bool,
) -> SchemaTransferCheck {
    if let Some(error) = sender.structural_error() {
        return SchemaTransferCheck::Incompatible(error.into_boxed_str());
    }
    if let Some(error) = receiver.structural_error() {
        return SchemaTransferCheck::Incompatible(error.into_boxed_str());
    }
    if sender.is_sum_type != receiver.is_sum_type {
        return SchemaTransferCheck::Incompatible(
            format!(
                "schema kind mismatch between sender `{}` and receiver `{}`",
                sender.display_name, receiver.display_name
            )
            .into_boxed_str(),
        );
    }

    // 1. Every required member of `receiver` must be present in `sender` with a
    // compatible type (for records). For sum types, every sender variant must
    // be handled or accepted as unknown.
    if !receiver.is_sum_type {
        for receiver_member in &receiver.members {
            match sender.member_by_number(receiver_member.number) {
                Some(sender_member) => {
                    if !members_type_compatible(sender_member, receiver_member) {
                        return SchemaTransferCheck::Incompatible(
                            format!(
                                "member #{} (`{}`) type mismatch: sender `{}` has `{}`, receiver `{}` expects `{}`",
                                receiver_member.number,
                                receiver_member.name,
                                sender.display_name,
                                sender_member.type_signature,
                                receiver.display_name,
                                receiver_member.type_signature
                            )
                            .into_boxed_str(),
                        );
                    }
                }
                None if !receiver_member.is_optional => {
                    return SchemaTransferCheck::Incompatible(
                        format!(
                            "required member #{} (`{}`) of receiver `{}` is missing in sender `{}`",
                            receiver_member.number,
                            receiver_member.name,
                            receiver.display_name,
                            sender.display_name
                        )
                        .into_boxed_str(),
                    );
                }
                None => {}
            }
        }
    }

    // 2. Every sender member must not collide with any retired number on the
    // receiver, and if unknown to the receiver must be tolerated by the
    // receiver's decoder policy.
    let mut unknown_sender_members = 0usize;
    for sender_member in &sender.members {
        if receiver.has_retired_number(sender_member.number) {
            return SchemaTransferCheck::Incompatible(
                format!(
                    "sender `{}` member #{} (`{}`) collides with retired member identity #{} in receiver `{}`",
                    sender.display_name,
                    sender_member.number,
                    sender_member.name,
                    sender_member.number,
                    receiver.display_name
                )
                .into_boxed_str(),
            );
        }
        match receiver.member_by_number(sender_member.number) {
            Some(receiver_member) => {
                if sender.is_sum_type
                    && let Some(reason) = check_variant_payload_transfer(
                        sender,
                        sender_member,
                        receiver,
                        receiver_member,
                        reject_unknown,
                    )
                {
                    return SchemaTransferCheck::Incompatible(reason);
                }
            }
            None => {
                unknown_sender_members += 1;
                if reject_unknown {
                    return SchemaTransferCheck::Incompatible(
                        format!(
                            "sender `{}` sends unknown member #{} (`{}`), which receiver `{}` strict decoder rejects",
                            sender.display_name,
                            sender_member.number,
                            sender_member.name,
                            receiver.display_name
                        )
                        .into_boxed_str(),
                    );
                }
            }
        }
    }

    SchemaTransferCheck::Compatible {
        unknown_sender_members,
    }
}

fn members_type_compatible(sender: &WireSchemaMember, receiver: &WireSchemaMember) -> bool {
    if sender.type_signature == receiver.type_signature {
        return true;
    }
    // A required `T` on the sender satisfies an `Optional<T>` on the receiver
    // (the sender always supplies `Some(value)`). The reverse (`Optional<T>` on
    // sender to required `T` on receiver) is NOT compatible because sender may
    // omit `None`.
    if !sender.is_optional && receiver.is_optional {
        return sender.inner_type_signature == receiver.inner_type_signature;
    }
    false
}

fn check_variant_payload_transfer(
    sender: &WireSchemaRecord,
    sender_variant: &WireSchemaMember,
    receiver: &WireSchemaRecord,
    receiver_variant: &WireSchemaMember,
    reject_unknown: bool,
) -> Option<Box<str>> {
    for receiver_field in &receiver_variant.payload_members {
        match sender_variant
            .payload_members
            .binary_search_by_key(&receiver_field.number, |field| field.number)
            .ok()
            .and_then(|pos| sender_variant.payload_members.get(pos))
        {
            Some(sender_field) => {
                if !members_type_compatible(sender_field, receiver_field) {
                    return Some(
                        format!(
                            "variant #{} payload field #{} (`{}`) type mismatch between `{}` and `{}`",
                            sender_variant.number,
                            receiver_field.number,
                            receiver_field.name,
                            sender.display_name,
                            receiver.display_name
                        )
                        .into_boxed_str(),
                    );
                }
            }
            None if !receiver_field.is_optional => {
                return Some(
                    format!(
                        "variant #{} required payload field #{} (`{}`) of `{}` is missing in `{}`",
                        receiver_variant.number,
                        receiver_field.number,
                        receiver_field.name,
                        receiver.display_name,
                        sender.display_name
                    )
                    .into_boxed_str(),
                );
            }
            None => {}
        }
    }
    for sender_field in &sender_variant.payload_members {
        if receiver_variant
            .retired_payload_numbers
            .binary_search(&sender_field.number)
            .is_ok()
        {
            return Some(
                format!(
                    "variant #{} sender payload field #{} collides with retired payload identity in `{}`",
                    sender_variant.number, sender_field.number, receiver.display_name
                )
                .into_boxed_str(),
            );
        }
        let exists = receiver_variant
            .payload_members
            .binary_search_by_key(&sender_field.number, |field| field.number)
            .is_ok();
        if !exists && reject_unknown {
            return Some(
                format!(
                    "variant #{} sender payload field #{} is unknown to `{}` strict decoder",
                    sender_variant.number, sender_field.number, receiver.display_name
                )
                .into_boxed_str(),
            );
        }
    }
    None
}
