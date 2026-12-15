/*
    One member namespace per data declaration.

    `wiki/spec/language/data_and_literals.md`, "Records, sums and nested
    declarations": "Cases, nested data and attached domains share their
    owner's member namespace; data does not own machine declarations.
    Collisions reject rather than selecting by priority." A case also declares
    its same-named domain, so `domain Signal::Ready;` beside `case Ready;`
    names one member twice, and so does a second `case Ready;`.

    Collect the selected declarations once and compare neighbours sorted by
    owner, namespace and spelling. A nested data declaration belongs to its
    owner. Fields have a separate namespace per record or case payload.
*/

use diagnostics::Diagnostic;
use source_text::SourceSpan;
use symbols::SymbolHandle;

use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::data::DataMember;
use crate::source_resolved::types::TypeReference;

#[derive(Clone, Copy, PartialEq, Eq)]
enum MemberKind {
    Field,
    Case,
    NestedData,
    Domain,
}

impl MemberKind {
    const fn named(self) -> &'static str {
        match self {
            Self::Field => "field",
            Self::Case => "case",
            Self::NestedData => "nested data declaration",
            Self::Domain => "attached domain",
        }
    }
}

struct Member<'program> {
    owner: SymbolHandle,
    name: &'program str,
    kind: MemberKind,
    span: SourceSpan,
}

impl<'a> Member<'a> {
    fn field(owner: SymbolHandle, field: &'a crate::source_resolved::data::DataField) -> Self {
        Self {
            owner,
            name: field.name.as_str(),
            kind: MemberKind::Field,
            span: field.name.source_span(),
        }
    }

    fn namespace_name(&self) -> (bool, &'a str) {
        (matches!(self.kind, MemberKind::Field), self.name)
    }
}

/// The data declaration a domain attaches to, when its carrier names one.
fn attached_owner(program: &SymbolResolvedTrees, carrier: &TypeReference) -> Option<SymbolHandle> {
    let symbol = match carrier {
        TypeReference::Named { symbol, .. } => *symbol,
        TypeReference::Generic(application) => application.base_symbol,
        _ => return None,
    };
    (symbol.is_valid() && program.data_definition_by_symbol(symbol).is_some()).then_some(symbol)
}

pub(crate) fn reject_member_collisions(
    program: &SymbolResolvedTrees,
) -> Result<(), Vec<Diagnostic>> {
    let selected = |symbol| program.symbols.symbol_source_is_selected(symbol);
    let mut members = Vec::new();
    let mut nested_candidates = Vec::new();
    for definition in program
        .data_definitions
        .iter()
        .filter(|definition| selected(definition.symbol))
    {
        for member in program.data_members(definition.members) {
            match member {
                DataMember::Field(field) => members.push(Member::field(definition.symbol, field)),
                DataMember::Variant(variant) => {
                    members.push(Member {
                        owner: definition.symbol,
                        name: variant.name.as_str(),
                        kind: MemberKind::Case,
                        span: variant.name.source_span(),
                    });
                    members.extend(
                        program
                            .data_payload_fields(variant.payload)
                            .iter()
                            .map(|field| Member::field(variant.symbol, field)),
                    );
                }
            }
        }
        // The parser names a nested declaration `Owner::Name` beside its owner
        // in the same file; the member is its last segment.
        if let Some((owner_path, name)) = definition.name.as_str().rsplit_once("::") {
            nested_candidates.push((owner_path, name, definition.name.source_span()));
        }
    }
    if !nested_candidates.is_empty() {
        let mut data_owners = program
            .data_definitions
            .iter()
            .map(|owner| {
                (
                    owner.name.source_span().source_id.0,
                    owner.name.as_str(),
                    owner.symbol,
                )
            })
            .collect::<Vec<_>>();
        if data_owners.len() > 1
            && !data_owners.is_sorted_by(|left, right| (left.0, left.1) <= (right.0, right.1))
        {
            data_owners.sort_by(|left, right| (left.0, left.1).cmp(&(right.0, right.1)));
        }
        for (owner_path, name, span) in nested_candidates {
            let key = (span.source_id.0, owner_path);
            let owner_index = data_owners.partition_point(|entry| (entry.0, entry.1) < key);
            if let Some(&(source_id, candidate_path, owner_symbol)) = data_owners.get(owner_index)
                && source_id == span.source_id.0
                && candidate_path == owner_path
            {
                members.push(Member {
                    owner: owner_symbol,
                    name,
                    kind: MemberKind::NestedData,
                    span,
                });
            }
        }
    }
    for domain in program
        .domain_definitions
        .iter()
        .filter(|domain| selected(domain.symbol) && domain.alias.is_none())
    {
        if let Some(owner) = attached_owner(program, &domain.target_type) {
            // A domain's name is its whole path, `Signal::Ready`; the member
            // is its last segment.
            let path = domain.name.as_str();
            members.push(Member {
                owner,
                name: path.rsplit("::").next().unwrap_or(path),
                kind: MemberKind::Domain,
                span: domain.name.source_span(),
            });
        }
    }
    // Source order within one name keeps the earlier declaration first.
    members.sort_by_key(|member| {
        (
            member.owner.arena_index(),
            member.namespace_name(),
            member.span.span.start,
        )
    });
    let diagnostics = members
        .windows(2)
        .filter(|pair| pair[0].owner == pair[1].owner && pair[0].namespace_name() == pair[1].namespace_name())
        .map(|pair| {
            let (first, second) = (&pair[0], &pair[1]);
            let owner = program.symbols.display_path(second.owner, "::");
            let message = match second.kind {
                MemberKind::Field => format!(
                    "field `{}` is declared twice in `{owner}`: each field in a record or case payload needs a distinct name",
                    second.name,
                ),
                _ => format!(
                    "`{owner}::{}` is declared twice: this {} and an earlier {} share the data \
                     declaration's one member namespace, and a collision rejects",
                    second.name,
                    second.kind.named(),
                    first.kind.named(),
                ),
            };
            Diagnostic::error(message)
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::DuplicateMemberDeclaration)
            .with_source_span(second.span)
        })
        .collect::<Vec<_>>();
    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}
