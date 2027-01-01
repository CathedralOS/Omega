// Parses `data` declarations (records, sums, transparent type aliases,
// quotients, and opaque `boundary data`) along with any nested `data`
// declarations in their bodies. Nested declarations are hoisted to top-level
// root items under `Owner::Name` (with the owner first in
// `ParsedDeclaration::DataFamily`), inheriting enclosing static and lifetime
// parameters via `owner.rs`. Once an owner's body finishes, `nested.rs`
// rewrites unqualified references inside that owner's arena frontier to their
// hoisted names; inner owners finish first so the innermost declaration wins
// and an already-qualified handle is never rewritten by an enclosing owner.

// This module stops at syntax-level shape construction and local structural
// rules (forbidding mixed fields and cases, requiring nested `data` after
// fields/cases, enforcing all-or-nothing `#N` stable identities and `retired
// #N;` tombstones, and disambiguating ordinary vs. mathematical field types).
// Name resolution, quotient equivalence checking, and memory layout happen in
// downstream stages.

// Follows `wiki/spec/language/data_and_literals.md` ("Records, sums and nested
// declarations") and `wiki/spec/proofs/mathematical_bindings.md` (mathematical
// evidence fields). `nested.rs` owns arena-frontier rewriting; `owner.rs` owns
// lexical parameter inheritance and shadowed-binder disambiguation.

use crate::contracts::conformance::parse_conformance_trait_application;
use crate::contracts::facts::parse_required_logical_proof_facts_until;
use crate::parameters::generics::GenericParameterSyntax;
use crate::parameters::generics::parse_generic_parameters;
use crate::parameters::relevance::parse_binding_relevance_brackets;
use crate::parameters::requirements::parse_machine_parameter_contracts;
use crate::parameters::requirements::validate_machine_parameter_contracts;
use crate::token_input::cursor::{Input, ParseResult, parse_path_handle_span};
use crate::types::properties::parse_property_brackets;
use crate::types::references::{
    parse_type_reference_handle, parse_type_reference_handle_allowing_borrow,
};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    DataDefinition, DataField, DataMember, DataVariant, Item, QuotientDefinition,
    QuotientEquivalenceSelection, TypeAliasDefinition,
};
use syntax_trees::types::TypeReferenceHandle;
use tokens::PunctuationKind;

pub(crate) fn parse_data_family<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, crate::declarations::items::ParsedDeclaration> {
    let mut family = NestedData::default();
    let (owner, rest) = parse_data_definition(syntax_trees, input, None, &mut family)?;
    if family.declarations.is_empty() {
        return Ok((
            crate::declarations::items::ParsedDeclaration::Item(owner),
            rest,
        ));
    }
    let mut items = Vec::with_capacity(family.declarations.len() + 1);
    items.push(owner);
    items.extend(family.declarations);
    Ok((
        crate::declarations::items::ParsedDeclaration::DataFamily(items),
        rest,
    ))
}

mod nested;
mod owner;
use nested::{NestedData, ScopeStart};
use owner::{DataOwner, HiddenParameters};

fn parse_data_definition<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    owner: Option<&DataOwner>,
    family: &mut NestedData,
) -> ParseResult<'tokens, 'source, Item> {
    let (leaf, mut input) = input.take_identifier()?;
    if leaf.as_str(syntax_trees) == "Slice" {
        return Err(input.error_here(
            "data name `Slice` is reserved: `Slice<T>` is the slice type (alias of `[T]`)",
        ));
    }
    let name = match owner {
        Some(owner) => Identifier::new(
            format!(
                "{}::{}",
                owner.qualified.as_str(syntax_trees),
                leaf.as_str(syntax_trees)
            ),
            leaf.source_span(),
        ),
        None => leaf.clone(),
    };
    let scope_start = ScopeStart::at(syntax_trees);
    let (generic_parameters, next) =
        parse_generic_parameters(syntax_trees, input, GenericParameterSyntax::DataDeclaration)?;
    input = next;
    let raw_type_parameters = generic_parameters.type_parameters;
    let raw_lifetime_parameters = generic_parameters.lifetime_parameters;
    let (properties, next) = parse_property_brackets(input)?;
    input = next;
    let ((), next) = parse_machine_parameter_contracts(syntax_trees, raw_type_parameters, input)?;
    validate_machine_parameter_contracts(syntax_trees, raw_type_parameters, next)?;
    input = next;
    let (lifetime_parameters, type_parameters, hidden, own_lifetimes) = if owner.is_some() {
        let scope = DataOwner {
            leaf: leaf.clone(),
            qualified: name.clone(),
            parent: owner,
            lifetimes: &raw_lifetime_parameters,
            parameters: raw_type_parameters,
        };
        let hidden = scope.hidden_parameters(syntax_trees);
        let (lifetimes, parameters) = scope.header(syntax_trees, &hidden);
        (lifetimes, parameters, hidden, Some(raw_lifetime_parameters))
    } else {
        let hidden = if raw_lifetime_parameters.len() > 1 || raw_type_parameters.len() > 1 {
            let scope = DataOwner {
                leaf: leaf.clone(),
                qualified: name.clone(),
                parent: None,
                lifetimes: &raw_lifetime_parameters,
                parameters: raw_type_parameters,
            };
            scope.hidden_parameters(syntax_trees)
        } else {
            HiddenParameters::default()
        };
        (raw_lifetime_parameters, raw_type_parameters, hidden, None)
    };
    let (mut access_policy, next) =
        crate::declarations::domains::parse_data_access_policy(syntax_trees, input)?;
    input = next;
    if input.at_punctuation(PunctuationKind::Equal) {
        input = input.take_punctuation(PunctuationKind::Equal, "=")?;
        let (carrier, next) = if input.at_keyword(tokens::KeywordKind::Machine) {
            let input = input.take_keyword(tokens::KeywordKind::Machine, "machine")?;
            if !input.at_punctuation(PunctuationKind::LeftParen)
                && !input.at_punctuation(PunctuationKind::Less)
            {
                return Err(input.error_here("expected the parameter list of a callable alias"));
            }
            let (signature, next) =
                crate::parameters::requirements::parse_structural_machine_contract(
                    syntax_trees,
                    name.clone(),
                    input,
                )?;
            if !next.at_punctuation(PunctuationKind::Semicolon) {
                return Err(next.error_here("expected `;` after the callable alias signature"));
            }
            let signature = syntax_trees.items.insert_state_signature(&signature);
            (
                syntax_trees
                    .type_references
                    .insert(syntax_trees::types::TypeReferenceNode::Callable { signature }),
                next,
            )
        } else {
            parse_type_reference_handle(syntax_trees, input)?
        };
        if next.at_punctuation(PunctuationKind::Semicolon) {
            if syntax_trees
                .items
                .type_parameters(type_parameters)
                .iter()
                .any(|parameter| {
                    matches!(
                        parameter.kind,
                        syntax_trees::item::TypeParameterKind::SomeType
                    )
                })
            {
                return Err(
                    next.error_here("a transparent type alias cannot introduce a `some` binder")
                );
            }
            // Typing checks an alias's asserted multiplicity. Access policies belong to its expansion.
            if access_policy.is_some() {
                return Err(next.error_here(
                    "a transparent type alias inherits its expansion's access policy; it may assert only `copy` or `linear`",
                ));
            }
            family.finish_scope(syntax_trees, &scope_start, hidden);
            return Ok((
                Item::TypeAlias(TypeAliasDefinition {
                    name,
                    is_public: false,
                    lifetime_parameters,
                    type_parameters,
                    authored_expansion: carrier,
                    expansion: carrier,
                    asserted_multiplicity: (properties.multiplicity
                        != language_core::Multiplicity::Affine)
                        .then_some(properties.multiplicity),
                }),
                next.take_punctuation(PunctuationKind::Semicolon, ";")?,
            ));
        }
        if properties.multiplicity == language_core::Multiplicity::Linear {
            return Err(next.error_here(
                "a quotient data declaration cannot declare linear multiplicity; the initial quotient surface excludes custody",
            ));
        }
        input = next.take_punctuation(PunctuationKind::Percent, "%")?;
        let (relation, next) = parse_path_handle_span(input, |member| {
            syntax_trees.items.append_identifier_path_member(member)
        })?;
        let (relation_arguments, next) = parse_quotient_arguments(syntax_trees, next)?;
        input = next;
        let equivalence = if input.at_contextual("requires") {
            input = input.take_contextual("requires")?;
            let (selected_relation, next) = parse_path_handle_span(input, |member| {
                syntax_trees.items.append_identifier_path_member(member)
            })?;
            let (selected_relation_arguments, next) = parse_quotient_arguments(syntax_trees, next)?;
            input = next.take_contextual("satisfies")?;
            let ((trait_name, trait_lifetime_arguments, trait_arguments), next) =
                parse_conformance_trait_application(syntax_trees, input)?;
            let mut trait_lifetime_span = HandleSpan::empty();
            for lifetime in trait_lifetime_arguments {
                trait_lifetime_span
                    .push_contiguous(syntax_trees.items.append_identifier_path_member(lifetime));
            }
            input = next.take_contextual("as")?;
            let (conformance_name, next) = input.take_identifier()?;
            let (conformance_arguments, next) = parse_quotient_arguments(syntax_trees, next)?;
            input = next;
            Some(QuotientEquivalenceSelection {
                relation: selected_relation,
                relation_arguments: selected_relation_arguments,
                trait_name,
                trait_lifetime_arguments: trait_lifetime_span,
                trait_arguments,
                conformance_name,
                conformance_arguments,
            })
        } else {
            None
        };
        input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
        family.finish_scope(syntax_trees, &scope_start, hidden);
        return Ok((
            Item::Data(DataDefinition {
                name,
                is_public: false,
                supply_mode: language_core::DataSupplyMode::CheckedShape,
                lifetime_parameters,
                type_parameters,
                generic_instance: None,
                properties,
                access_policy,
                quotient: Some(std::sync::Arc::new(QuotientDefinition {
                    carrier,
                    relation,
                    relation_arguments,
                    equivalence,
                })),
                requires_facts: HandleSpan::empty(),
                members: HandleSpan::empty(),
            }),
            input,
        ));
    }
    let mut default_domain_facts = arena::HandleSpan::empty();
    while input.at_contextual("requires") {
        input = input.take_contextual("requires")?;
        let (facts, rest) =
            parse_required_logical_proof_facts_until(syntax_trees, input, |input, _| {
                input.at_contextual("requires")
                    || input.at_contextual("access")
                    || input.at_punctuation(PunctuationKind::LeftBrace)
                    || input.is_empty()
            })?;
        default_domain_facts.extend_contiguous(facts);
        input = rest;
    }
    let requires_facts = default_domain_facts;
    if access_policy.is_none() {
        let (trailing_policy, next) =
            crate::declarations::domains::parse_data_access_policy(syntax_trees, input)?;
        access_policy = trailing_policy;
        input = next;
    } else if input.at_contextual("access") {
        return Err(input.error_here("duplicate `access` clause on data declaration"));
    }
    input = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;

    let mut nested_names = Vec::new();
    let (members, input) = {
        let scope = DataOwner {
            leaf,
            qualified: name.clone(),
            parent: owner,
            lifetimes: own_lifetimes.as_deref().unwrap_or(&lifetime_parameters),
            parameters: raw_type_parameters,
        };
        let (members, input) =
            parse_data_members(syntax_trees, input, &scope, &mut nested_names, family)?;
        let input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
        family.finish_scope(syntax_trees, &scope_start, hidden);
        family.qualify_names(syntax_trees, scope_start, &scope, &nested_names);
        (members, input)
    };

    Ok((
        Item::Data(DataDefinition {
            name,
            is_public: false,
            supply_mode: language_core::DataSupplyMode::CheckedShape,
            lifetime_parameters,
            type_parameters,
            generic_instance: None,
            properties,
            access_policy,
            quotient: None,
            requires_facts,
            members,
        }),
        input,
    ))
}

pub(crate) fn parse_boundary_data_definition<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, DataDefinition> {
    let (name, input) = input.take_identifier()?;
    if name.as_str(syntax_trees) == "Slice" {
        return Err(input.error_here(
            "data name `Slice` is reserved: `Slice<T>` is the slice type (alias of `[T]`)",
        ));
    }
    let (generic_parameters, input) =
        parse_generic_parameters(syntax_trees, input, GenericParameterSyntax::DataDeclaration)?;
    let type_parameters = generic_parameters.type_parameters;
    let lifetime_parameters = generic_parameters.lifetime_parameters;
    let (properties, input) = parse_property_brackets(input)?;
    let ((), input) = parse_machine_parameter_contracts(syntax_trees, type_parameters, input)?;
    validate_machine_parameter_contracts(syntax_trees, type_parameters, input)?;
    if input.at_contextual("requires") {
        return Err(input.error_here(
            "opaque `boundary data` has no visible fields for default-domain predicates",
        ));
    }
    let (access_policy, input) =
        crate::declarations::domains::parse_data_access_policy(syntax_trees, input)?;
    let input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
    Ok((
        DataDefinition {
            name,
            is_public: false,
            access_policy,
            supply_mode: language_core::DataSupplyMode::BoundaryOpaque,
            lifetime_parameters,
            type_parameters,
            generic_instance: None,
            properties,
            quotient: None,
            requires_facts: HandleSpan::empty(),
            members: HandleSpan::empty(),
        },
        input,
    ))
}

// A retired identity starts with both tokens. The same word before a
// colon remains a field name in records and case payloads.
fn take_retired_identity<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Option<u64>> {
    if !input.at_contextual("retired") {
        return Ok((None, input));
    }
    let after_name = input.take_contextual("retired")?;
    if !after_name.at_punctuation(PunctuationKind::Hash) {
        return Ok((None, input));
    }
    let after_hash = after_name.take_punctuation(PunctuationKind::Hash, "#")?;
    let (identity, rest) = after_hash.take_identity()?;
    Ok((Some(identity), rest))
}

fn parse_data_members<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
    owner: &DataOwner,
    nested_names: &mut Vec<Identifier>,
    family: &mut NestedData,
) -> ParseResult<'tokens, 'source, HandleSpan<DataMember>> {
    // A nested declaration appends its own members while this body is
    // parsed, so this body's members are appended together at its end.
    let mut parsed = Vec::new();
    let mut after_nested_declaration = false;
    let mut field_count = 0usize;
    let mut numbered_field_count = 0usize;
    let mut case_count = 0usize;
    let mut numbered_case_count = 0usize;
    let mut retired_count = 0usize;

    while !input.at_punctuation(PunctuationKind::RightBrace) {
        if input.at_keyword(tokens::KeywordKind::Public)
            && input
                .take_keyword(tokens::KeywordKind::Public, "public")?
                .at_keyword(tokens::KeywordKind::Data)
        {
            return Err(input.error_here(
                "a nested data declaration inherits its owner's visibility and takes no `public` of its own",
            ));
        }
        if input.at_keyword(tokens::KeywordKind::Data) {
            let after_data = input.take_keyword(tokens::KeywordKind::Data, "data")?;
            let (_, next) =
                parse_nested_data(syntax_trees, after_data, owner, nested_names, family)?;
            after_nested_declaration = true;
            input = next;
            continue;
        }
        // The spec writes nested declarations after the fields or cases.
        if after_nested_declaration {
            return Err(input.error_here(
                "a data member follows a nested data declaration; declare nested data after the fields or cases",
            ));
        }
        let (member, next) = parse_data_member(syntax_trees, input, owner, nested_names, family)?;
        match &member {
            DataMember::Field(field) => {
                field_count += 1;
                if field.identity.is_some() {
                    numbered_field_count += 1;
                }
            }
            DataMember::Variant(case) => {
                case_count += 1;
                if case.identity.is_some() {
                    numbered_case_count += 1;
                }
            }
            DataMember::Retired(_) => {
                retired_count += 1;
            }
        }
        input = next;
        parsed.push(member);
    }
    if field_count > 0 && case_count > 0 {
        return Err(input.error_here(
            "`data` cannot declare both fields and cases; put the sum in a field instead: `data Outer { field: T; kind: data Kind { case A; case B; }; }`",
        ));
    }
    let mut members = arena::HandleSpan::empty();
    for member in parsed {
        members.push_contiguous(syntax_trees.items.append_data_member(member));
    }
    if numbered_field_count > 0 || numbered_case_count > 0 || retired_count > 0 {
        validate_data_identity_modes(
            syntax_trees.items.data_members(members),
            field_count,
            numbered_field_count,
            case_count,
            numbered_case_count,
            retired_count,
            input,
        )?;
    }
    Ok((members, input))
}

/// Parse a nested `data` declaration after its keyword and hoist it.
/// Returns the declaration's qualified name.
fn parse_nested_data<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    owner: &DataOwner,
    nested_names: &mut Vec<Identifier>,
    family: &mut NestedData,
) -> ParseResult<'tokens, 'source, Identifier> {
    let outer_call_depth = input.call_depth();
    let input = input.deepen_call()?;
    let (leaf, _) = input.take_identifier()?;
    let (item, rest) = parse_data_definition(syntax_trees, input, Some(owner), family)?;
    let name = match &item {
        Item::Data(data) => data.name.clone(),
        Item::TypeAlias(alias) => alias.name.clone(),
        Item::Conformance(_)
        | Item::Const(_)
        | Item::Domain(_)
        | Item::Measure(_)
        | Item::Package(_)
        | Item::Use(_)
        | Item::Machine(_)
        | Item::Trait(_) => unreachable!("a data declaration parses to data or a type alias"),
    };
    nested_names.push(leaf);
    family.declarations.push(item);
    Ok((name, rest.with_call_depth(outer_call_depth)))
}

// `name: data Type { ... }` in a field or case-payload position is shorthand
// for `name: Type` plus a hoisted nested declaration of `Type`. The inline
// form cannot introduce generic parameters or be a quotient/alias.
fn parse_inline_nested_data<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    owner: &DataOwner,
    nested_names: &mut Vec<Identifier>,
    family: &mut NestedData,
) -> ParseResult<'tokens, 'source, TypeReferenceHandle> {
    let declaration = input.take_keyword(tokens::KeywordKind::Data, "data")?;
    let (leaf, after_name) = declaration.take_identifier()?;
    let (_, rest) = parse_nested_data(syntax_trees, declaration, owner, nested_names, family)?;
    let introduces_parameters = after_name.at_punctuation(PunctuationKind::Less)
        || !matches!(family.declarations.last(), Some(Item::Data(data)) if data.quotient.is_none());
    if introduces_parameters {
        return Err(declaration.error_here(
            "a type declared with its field takes no parameters and has a `{ ... }` body; declare it separately and apply it at the field",
        ));
    }
    let reference = syntax_trees.type_references.insert_named(leaf);
    Ok((reference, rest))
}

fn validate_data_identity_modes(
    members: &[DataMember],
    field_count: usize,
    numbered_field_count: usize,
    case_count: usize,
    numbered_case_count: usize,
    retired_count: usize,
    input: Input<'_, '_>,
) -> Result<(), crate::errors::parse_error::ParseError> {
    if retired_count > 0 && field_count > 0 && case_count > 0 {
        return Err(input.error_here(
            "`retired #N;` is ambiguous in mixed field-and-case data; publish separate record \
             and sum shapes so each retired identity has one structural scope",
        ));
    }

    let field_retired_count = if case_count == 0 { retired_count } else { 0 };
    validate_identity_scope(
        "record fields",
        field_count,
        numbered_field_count,
        field_retired_count,
        members.iter().filter_map(|member| match member {
            DataMember::Field(field) => field.identity,
            DataMember::Retired(identity) if case_count == 0 => Some(*identity),
            DataMember::Variant(_) | DataMember::Retired(_) => None,
        }),
        input,
    )?;

    let case_retired_count = if field_count == 0 { retired_count } else { 0 };
    validate_identity_scope(
        "sum cases",
        case_count,
        numbered_case_count,
        case_retired_count,
        members.iter().filter_map(|member| match member {
            DataMember::Variant(case) => case.identity,
            DataMember::Retired(identity) if field_count == 0 => Some(*identity),
            DataMember::Field(_) | DataMember::Retired(_) => None,
        }),
        input,
    )
}

fn validate_identity_scope(
    scope: &str,
    member_count: usize,
    numbered_count: usize,
    retired_count: usize,
    identities: impl Iterator<Item = u64>,
    input: Input<'_, '_>,
) -> Result<(), crate::errors::parse_error::ParseError> {
    if numbered_count == 0 && retired_count == 0 {
        return Ok(());
    }
    if numbered_count > 0 && numbered_count != member_count {
        return Err(input.error_here(format!(
            "stable identities are all-or-nothing for {scope}: number every member with `#N` \
             or number none of them"
        )));
    }
    if retired_count > 0 && numbered_count != member_count {
        return Err(input.error_here(format!(
            "`retired #N;` enters numbered mode for {scope}: every live member also needs `#N`"
        )));
    }

    let mut seen = FlatU64Set::with_capacity(numbered_count + retired_count);
    for identity in identities {
        if !seen.insert(identity) {
            return Err(input.error_here(format!(
                "stable identity #{identity} is declared more than once among {scope} and their retired identities"
            )));
        }
    }
    Ok(())
}

// Ascending field identities need only an append. Promote on the first
// inversion so out-of-order declarations never shift previously seen rows.
struct FlatU64Set {
    entries: Vec<u64>,   // Sorted while `buckets` is empty; append-only once hashed.
    buckets: Vec<usize>, // Empty until promoted; power-of-two linear-probing table of `entries` indices (`usize::MAX` = empty).
}

impl FlatU64Set {
    fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: Vec::with_capacity(capacity),
            buckets: Vec::new(),
        }
    }

    fn hash_identity(identity: u64) -> usize {
        let mixed = identity.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (mixed ^ (mixed >> 32)) as usize
    }

    fn rebuild_buckets(&mut self, min_entries: usize) {
        let bucket_count = (min_entries.saturating_mul(2)).max(32).next_power_of_two();
        self.buckets.clear();
        self.buckets.resize(bucket_count, usize::MAX);
        let mask = bucket_count - 1;
        for (entry_index, &identity) in self.entries.iter().enumerate() {
            let mut bucket_index = Self::hash_identity(identity) & mask;
            while self.buckets[bucket_index] != usize::MAX {
                bucket_index = (bucket_index + 1) & mask;
            }
            self.buckets[bucket_index] = entry_index;
        }
    }

    fn insert(&mut self, identity: u64) -> bool {
        if self.buckets.is_empty() {
            match self.entries.last().copied() {
                None => {
                    self.entries.push(identity);
                    return true;
                }
                Some(last) if identity > last => {
                    self.entries.push(identity);
                    return true;
                }
                Some(last) if identity == last => return false,
                Some(_) => {}
            }
            self.rebuild_buckets(self.entries.len() + 1);
        } else if (self.entries.len() + 1) * 2 > self.buckets.len() {
            self.rebuild_buckets(self.entries.len() + 1);
        }

        let mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_identity(identity) & mask;
        loop {
            let entry_index = self.buckets[bucket_index];
            if entry_index == usize::MAX {
                let new_index = self.entries.len();
                self.entries.push(identity);
                self.buckets[bucket_index] = new_index;
                return true;
            }
            if self.entries[entry_index] == identity {
                return false;
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }
}

fn take_optional_identity<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Option<u64>> {
    if !input.at_punctuation(PunctuationKind::Hash) {
        return Ok((None, input));
    }
    let after_hash = input.take_punctuation(PunctuationKind::Hash, "#")?;
    let (identity, rest) = after_hash.take_identity()?;
    Ok((Some(identity), rest))
}

fn parse_data_member<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    owner: &DataOwner,
    nested_names: &mut Vec<Identifier>,
    family: &mut NestedData,
) -> ParseResult<'tokens, 'source, DataMember> {
    let word = input.current_word_spelling();
    if word == Some("retired") {
        let (retired, after_retired) = take_retired_identity(input)?;
        if let Some(identity) = retired {
            let input = after_retired.take_punctuation(PunctuationKind::Semicolon, ";")?;
            return Ok((DataMember::Retired(identity), input));
        }
    } else if word == Some("reserved") {
        let after_reserved = input.take_contextual("reserved")?;
        if after_reserved.at_integer() {
            return Err(input.error_here(
                "`reserved` is retired: tombstone an identity number with `retired #N;`",
            ));
        }
    } else if word == Some("version") {
        let after_version = input.take_contextual("version")?;
        if after_version.at_name_like() {
            let (_, after_name) = after_version.take_identifier()?;
            if after_name.at_punctuation(PunctuationKind::LeftBrace) {
                return Err(input.error_here(
                        "data `version` blocks are removed; declare immutable version data types and a sum type instead",
                    ));
            }
        }
    }

    let (identity, mut input) = take_optional_identity(input)?;
    if input.at_contextual("case") {
        let after_case = input.take_contextual("case")?;
        if after_case.at_punctuation(PunctuationKind::Hash) {
            return Err(after_case
                .error_here("numbered cases are spelled `#N case Name`, not `case #N Name`"));
        }
        if after_case.at_punctuation(PunctuationKind::LeftBrace) {
            return Err(after_case.error_here(
                "case declaration blocks are not supported; declare each `case Name` separately",
            ));
        }
        if after_case.at_name_like() {
            return parse_case_member(
                syntax_trees,
                after_case,
                identity,
                owner,
                nested_names,
                family,
            );
        }
    }

    let (field_name, next) = input.take_identifier()?;
    let (relevance, next) = parse_binding_relevance_brackets(next, "data-field")?;
    input = next;

    if input.at_punctuation(PunctuationKind::Colon) {
        input = input.take_punctuation(PunctuationKind::Colon, ":")?;
        let ((type_reference, mathematical_type), next) =
            if input.at_keyword(tokens::KeywordKind::Data) {
                let (type_reference, next) =
                    parse_inline_nested_data(syntax_trees, input, owner, nested_names, family)?;
                ((type_reference, None), next)
            } else {
                parse_field_type(syntax_trees, input)?
            };
        input = next;
        if input.at_punctuation(PunctuationKind::Equal) {
            return Err(input.error_here(format!(
                "data field `{}` declares a default initializer -- field defaults \
                 are retired: every field is zero-initialized (ZII), and a \
                 constructed default belongs in an ordinary constructor machine \
                 that writes the field",
                field_name.as_str(syntax_trees)
            )));
        }
        input = if input.at_punctuation(PunctuationKind::Semicolon) {
            input.take_punctuation(PunctuationKind::Semicolon, ";")?
        } else {
            input
        };
        return Ok((
            DataMember::Field(DataField {
                identity,
                name: field_name,
                relevance,
                type_reference,
                mathematical_type,
            }),
            input,
        ));
    }

    Err(input.error_here_with_kind(
        diagnostics::ParseRefusalKind::RetiredSyntax,
        format!(
            "expected `:` after data field `{}` (alternatives are spelled `case {};`)",
            field_name.as_str(syntax_trees),
            field_name.as_str(syntax_trees)
        ),
    ))
}

fn parse_case_member<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    identity: Option<u64>,
    owner: &DataOwner,
    nested_names: &mut Vec<Identifier>,
    family: &mut NestedData,
) -> ParseResult<'tokens, 'source, DataMember> {
    let (case_name, mut input) = input.take_identifier()?;

    let (payload, retired_payload_identities) = if input.at_punctuation(PunctuationKind::LeftParen)
    {
        let (payload, next) =
            parse_case_payload_fields(syntax_trees, input, owner, nested_names, family)?;
        input = next;
        payload
    } else {
        (HandleSpan::empty(), Vec::new())
    };

    if input.at_contextual("requires") {
        return Err(input.error_here(
            "case-local predicate clauses are retired; write the predicate in the data declaration's default-domain `requires`",
        ));
    }
    let requires_facts = HandleSpan::empty();

    input = if input.at_punctuation(PunctuationKind::Semicolon) {
        input.take_punctuation(PunctuationKind::Semicolon, ";")?
    } else {
        input
    };
    Ok((
        DataMember::Variant(DataVariant {
            identity,
            name: case_name,
            payload,
            requires_facts,
            retired_payload_identities,
        }),
        input,
    ))
}

fn parse_case_payload_fields<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    owner: &DataOwner,
    nested_names: &mut Vec<Identifier>,
    family: &mut NestedData,
) -> ParseResult<'tokens, 'source, (HandleSpan<DataField>, Vec<u64>)> {
    let mut input = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
    // An inline nested declaration appends its own payload fields, so this
    // payload's fields are appended together at its end.
    let mut fields = Vec::new();

    let mut retired_identities = Vec::new();
    while !input.at_punctuation(PunctuationKind::RightParen) {
        let (retired, next) = take_retired_identity(input)?;
        if let Some(identity) = retired {
            retired_identities.push(identity);
            input = next;
            if input.at_punctuation(PunctuationKind::Comma) {
                input = input.take_punctuation(PunctuationKind::Comma, ",")?;
                continue;
            }
            break;
        }
        let (identity, after_identity) = take_optional_identity(input)?;
        let (field_name, next) = after_identity.take_identifier()?;
        let (relevance, next) = parse_binding_relevance_brackets(next, "data-field")?;
        input = next.take_punctuation(PunctuationKind::Colon, ":")?;
        // A type declared in a case payload is named under the enclosing
        // data; a case is not a scope.
        let ((type_reference, mathematical_type), next) =
            if input.at_keyword(tokens::KeywordKind::Data) {
                let (type_reference, next) =
                    parse_inline_nested_data(syntax_trees, input, owner, nested_names, family)?;
                ((type_reference, None), next)
            } else {
                parse_field_type_with_delimiters(syntax_trees, input, true)?
            };
        input = next;

        fields.push(DataField {
            identity,
            name: field_name,
            relevance,
            type_reference,
            mathematical_type,
        });

        if input.at_punctuation(PunctuationKind::Comma) {
            input = input.take_punctuation(PunctuationKind::Comma, ",")?;
        } else {
            break;
        }
    }

    let input = input.take_punctuation(PunctuationKind::RightParen, ")")?;
    let mut numbered_count = 0usize;
    let mut payload = arena::HandleSpan::empty();
    for field in fields {
        if field.identity.is_some() {
            numbered_count += 1;
        }
        payload.push_contiguous(syntax_trees.items.append_data_payload_field(field));
    }
    if numbered_count > 0 || !retired_identities.is_empty() {
        let payload_fields = syntax_trees.items.data_payload_fields(payload);
        validate_identity_scope(
            "structured case-payload fields",
            payload_fields.len(),
            numbered_count,
            retired_identities.len(),
            payload_fields
                .iter()
                .filter_map(|field| field.identity)
                .chain(retired_identities.iter().copied()),
            input,
        )?;
    }
    Ok(((payload, retired_identities), input))
}

/// The generic arguments a quotient writes after its relation or its
/// conformance (`same_length<T>`, `SameLength<T>`), if any.
fn parse_quotient_arguments<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, HandleSpan<TypeReferenceHandle>> {
    if !input.at_punctuation(PunctuationKind::Less) {
        return Ok((HandleSpan::empty(), input));
    }
    input = input.take_punctuation(PunctuationKind::Less, "<")?;
    let mut arguments = Vec::new();
    loop {
        let (argument, next) =
            crate::types::references::parse_static_argument_reference(syntax_trees, input)?;
        arguments.push(argument);
        input = next;
        if input.at_punctuation(PunctuationKind::Comma) {
            input = input.take_punctuation(PunctuationKind::Comma, ",")?;
            continue;
        }
        input = input.take_punctuation(PunctuationKind::Greater, ">")?;
        break;
    }
    Ok((
        syntax_trees
            .type_references
            .insert_type_reference_handles(arguments),
        input,
    ))
}

/// Parse a record or trait field type, admitting both ordinary type references
/// and mathematical evidence types such as `(value: u32) -> positive(encode(value))`
/// or `positive(1u32)` (`wiki/spec/proofs/mathematical_bindings.md`).
pub(crate) fn parse_field_type<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<
    'tokens,
    'source,
    (
        TypeReferenceHandle,
        Option<syntax_trees::item::MathematicalTypeHandle>,
    ),
> {
    parse_field_type_with_delimiters(syntax_trees, input, false)
}

fn parse_field_type_with_delimiters<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    in_case_payload: bool,
) -> ParseResult<
    'tokens,
    'source,
    (
        TypeReferenceHandle,
        Option<syntax_trees::item::MathematicalTypeHandle>,
    ),
> {
    if input.at_punctuation(PunctuationKind::LeftParen) {
        let after_paren = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
        let is_unit = after_paren.at_punctuation(PunctuationKind::RightParen)
            && after_paren
                .take_punctuation(PunctuationKind::RightParen, ")")
                .is_ok_and(|rest| !rest.at_punctuation(PunctuationKind::Arrow));
        if !is_unit {
            let (math_type, next) =
                crate::declarations::mathematical_bindings::parse_mathematical_type(
                    syntax_trees,
                    input,
                )?;
            return Ok(((TypeReferenceHandle::invalid(), Some(math_type)), next));
        }
    }
    let checkpoint = syntax_trees.append_checkpoint();
    match parse_type_reference_handle_allowing_borrow(syntax_trees, input) {
        Ok((type_reference, next)) => {
            if matches!(
                next.first_punctuation(),
                Some(PunctuationKind::Arrow | PunctuationKind::LeftParen | PunctuationKind::Dot)
            ) {
                syntax_trees.rewind_appended(checkpoint);
                let (math_type, next) =
                    crate::declarations::mathematical_bindings::parse_mathematical_type(
                        syntax_trees,
                        input,
                    )?;
                return Ok(((TypeReferenceHandle::invalid(), Some(math_type)), next));
            }
            if next.at_expression_arguments() {
                syntax_trees.rewind_appended(checkpoint);
                let math_checkpoint = syntax_trees.append_checkpoint();
                if let Ok((math_type, math_next)) =
                    crate::declarations::mathematical_bindings::parse_mathematical_type(
                        syntax_trees,
                        input,
                    )
                    && matches!(
                        syntax_trees.items.mathematical_type(math_type),
                        syntax_trees::item::MathematicalTypeNode::Application { .. }
                            | syntax_trees::item::MathematicalTypeNode::Arrow { .. }
                    )
                {
                    return Ok(((TypeReferenceHandle::invalid(), Some(math_type)), math_next));
                }
                syntax_trees.rewind_appended(math_checkpoint);
                let (type_reference, next) =
                    parse_type_reference_handle_allowing_borrow(syntax_trees, input)?;
                return Ok(((type_reference, None), next));
            }
            Ok(((type_reference, None), next))
        }
        Err(original_error) => {
            syntax_trees.rewind_appended(checkpoint);
            if input.at_keyword(tokens::KeywordKind::Machine) {
                return Err(original_error);
            }
            let math_checkpoint = syntax_trees.append_checkpoint();
            if let Ok((math_type, next)) =
                crate::declarations::mathematical_bindings::parse_mathematical_type(
                    syntax_trees,
                    input,
                )
                && matches!(
                    syntax_trees.items.mathematical_type(math_type),
                    syntax_trees::item::MathematicalTypeNode::Application { .. }
                        | syntax_trees::item::MathematicalTypeNode::Arrow { .. }
                )
                && (if in_case_payload {
                    matches!(
                        next.first_punctuation(),
                        Some(PunctuationKind::Comma | PunctuationKind::RightParen)
                    )
                } else {
                    matches!(
                        next.first_punctuation(),
                        Some(PunctuationKind::Semicolon | PunctuationKind::RightBrace)
                    )
                })
            {
                return Ok(((TypeReferenceHandle::invalid(), Some(math_type)), next));
            }
            syntax_trees.rewind_appended(math_checkpoint);
            Err(original_error)
        }
    }
}
