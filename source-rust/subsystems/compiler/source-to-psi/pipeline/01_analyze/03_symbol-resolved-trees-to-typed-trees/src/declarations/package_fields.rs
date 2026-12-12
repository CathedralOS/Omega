//! A package's concrete witnesses may change from value to value. Its stored
//! fields and the calling conventions of its operations must stay uniform.

use crate::source_state::TypedTrees;
use crate::source_state::expression::ExpressionHandle;
use crate::source_state::types::{
    FixedArrayLength, TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode,
};
use diagnostics::Diagnostic;
use language_core::Multiplicity;
use language_core::core_vocabulary::{CoreVocabulary, ExtentDomain};
use symbols::SymbolHandle;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Storage {
    Independent,
    Uniform,
    Owned,
    Inline,
    Unsized,
    Invalid,
}

type Bindings = [(SymbolHandle, Storage)];

const EMPTY_BUCKET: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct CompletedEntry {
    symbol: SymbolHandle,
    start: u32,
    len: u32,
    usage: Storage,
}

#[derive(Default)]
struct CompletedTable {
    storage_pool: Vec<Storage>,
    entries: Vec<CompletedEntry>,
    buckets: Vec<u32>,
}

impl CompletedTable {
    #[inline]
    fn hash_key(symbol: SymbolHandle, args: &[Storage]) -> u64 {
        let mut h = ((symbol.arena_index() as u64) << 32) | (symbol.generation() as u64);
        h = h.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        for &arg in args {
            h = (h ^ (arg as u64).wrapping_add(1)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        }
        h ^ (h >> 31)
    }

    fn get(&self, symbol: SymbolHandle, args: &[Storage]) -> Option<Storage> {
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (Self::hash_key(symbol, args) as usize) & mask;
        loop {
            let idx = self.buckets[slot];
            if idx == EMPTY_BUCKET {
                return None;
            }
            let entry = self.entries[idx as usize];
            if entry.symbol == symbol && entry.len as usize == args.len() {
                let start = entry.start as usize;
                if &self.storage_pool[start..start + args.len()] == args {
                    return Some(entry.usage);
                }
            }
            slot = (slot + 1) & mask;
        }
    }

    fn grow(&mut self, min_entries: usize) {
        let new_cap = (min_entries * 2).next_power_of_two().max(8);
        self.buckets.clear();
        self.buckets.resize(new_cap, EMPTY_BUCKET);
        let mask = new_cap - 1;
        for (i, entry) in self.entries.iter().enumerate() {
            let start = entry.start as usize;
            let slice = &self.storage_pool[start..start + entry.len as usize];
            let mut slot = (Self::hash_key(entry.symbol, slice) as usize) & mask;
            while self.buckets[slot] != EMPTY_BUCKET {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = i as u32;
        }
    }

    fn insert(&mut self, symbol: SymbolHandle, args: &[Storage], usage: Storage) {
        if self.buckets.is_empty() || (self.entries.len() + 1) * 10 >= self.buckets.len() * 7 {
            self.grow(self.entries.len() + 1);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (Self::hash_key(symbol, args) as usize) & mask;
        loop {
            let idx = self.buckets[slot];
            if idx == EMPTY_BUCKET {
                let start = self.storage_pool.len() as u32;
                let len = args.len() as u32;
                self.storage_pool.extend_from_slice(args);
                let new_idx = self.entries.len() as u32;
                self.entries.push(CompletedEntry {
                    symbol,
                    start,
                    len,
                    usage,
                });
                self.buckets[slot] = new_idx;
                return;
            }
            let entry = &mut self.entries[idx as usize];
            if entry.symbol == symbol && entry.len as usize == args.len() {
                let start = entry.start as usize;
                if &self.storage_pool[start..start + args.len()] == args {
                    entry.usage = usage;
                    return;
                }
            }
            slot = (slot + 1) & mask;
        }
    }
}

#[derive(Default)]
struct Traversal {
    active: Vec<SymbolHandle>,
    recursive_edges: usize,
    completed: CompletedTable,
}

pub(crate) fn validate_in_cohort(program: &TypedTrees, first: usize) -> Result<(), Diagnostic> {
    let mut bound = Vec::new();
    let mut visiting = Traversal::default();
    for data in program.data_definitions().iter().skip(first) {
        if data.package_parameters.is_empty() {
            continue;
        }
        bound.clear();
        bound.extend(
            program
                .data_type_parameters
                .span_or_empty(data.package_parameters)
                .iter()
                .map(|parameter| (parameter.symbol, Storage::Inline)),
        );
        for field in program.stored_data_fields(data) {
            visiting.recursive_edges = 0;
            let (reason, kind) = match storage(program, field.type_reference, &bound, &mut visiting)
            {
                Storage::Inline => (
                    "has a witness-dependent inline layout",
                    diagnostics::TypingRefusalKind::PackageFieldLayoutDependent,
                ),
                Storage::Unsized => (
                    "has a witness-dependent unsized element type",
                    diagnostics::TypingRefusalKind::PackageFieldLayoutDependent,
                ),
                Storage::Invalid => (
                    "requires a witness-dependent layout or calling convention",
                    diagnostics::TypingRefusalKind::PackageFieldLayoutDependent,
                ),
                Storage::Owned if data.properties.multiplicity != Multiplicity::Linear => (
                    "owns the hidden state and requires a [linear] package",
                    diagnostics::TypingRefusalKind::PackageFieldRequiresLinearity,
                ),
                _ => continue,
            };
            let mut error = Diagnostic::error(format!(
                "package field '{}' in '{}' {reason}",
                field.name, data.name
            ))
            .with_refusal_kind(kind);
            if let Some(span) = program.symbols.symbol_source_span(field.symbol) {
                error = error.with_source_span(span);
            }
            return Err(error);
        }
    }
    Ok(())
}

fn binding(symbol: SymbolHandle, bound: &Bindings) -> Storage {
    bound
        .iter()
        .find(|(key, _)| *key == symbol)
        .map_or(Storage::Independent, |(_, usage)| *usage)
}

fn descriptor(arg: Storage) -> Storage {
    match arg {
        Storage::Independent => Storage::Independent,
        Storage::Uniform | Storage::Owned => Storage::Uniform,
        _ => Storage::Invalid,
    }
}

fn storage(
    program: &TypedTrees,
    ty: TypeReferenceHandle,
    bound: &Bindings,
    visiting: &mut Traversal,
) -> Storage {
    use Storage::*;
    let table = &program.type_reference_table;
    if !table.contains_type_reference(ty) {
        return Independent;
    }
    match table.type_reference(ty) {
        TypeReferenceNode::Unit => Independent,
        TypeReferenceNode::Named { symbol, .. } => binding(*symbol, bound),
        TypeReferenceNode::Reference { referee, .. } => {
            match storage(program, *referee, bound, visiting) {
                Independent => Independent,
                Unsized | Invalid => Invalid,
                _ => Uniform,
            }
        }
        TypeReferenceNode::Slice { element_type } => {
            match storage(program, *element_type, bound, visiting) {
                Independent => Independent,
                _ => Unsized,
            }
        }
        TypeReferenceNode::Callable { contract } => {
            let sig = &program.runtime_callable_contracts.get(*contract).signature;
            let mut usage = Independent;
            for parameter in program.state_signature_parameters(sig) {
                usage = usage.max(descriptor(storage(
                    program,
                    parameter.type_reference,
                    bound,
                    visiting,
                )));
                if usage == Invalid {
                    return Invalid;
                }
            }
            usage.max(descriptor(storage(
                program,
                sig.return_type,
                bound,
                visiting,
            )))
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let mut usage = storage(program, *base_type, bound, visiting);
            if usage >= Owned {
                return usage;
            }
            for constraint in table.constraints(*constraints) {
                if let TypeConstraintNode::Domain(domain) = constraint {
                    let is_resident_domain = program.core_vocabulary(domain.symbol)
                        == Some(CoreVocabulary::ExtentDomain(ExtentDomain::Resident));
                    for (argument_index, arg) in domain.arguments.iter().enumerate() {
                        // Resident<P,T> owns one T. Its policy P and ordinary
                        // proof indices do not convey ownership of their types.
                        let contribution = if is_resident_domain && argument_index == 1 {
                            Owned
                        } else {
                            Uniform
                        };
                        if contribution <= usage {
                            continue;
                        }
                        if storage(program, *arg, bound, visiting) != Independent {
                            usage = contribution;
                            if usage >= Owned {
                                return usage;
                            }
                        }
                    }
                }
            }
            usage
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            let count = match length {
                FixedArrayLength::Expression(expr) => storage(program, *expr, bound, visiting),
                FixedArrayLength::ConstParameter { symbol, .. } => binding(*symbol, bound),
                _ => Independent,
            };
            if count != Independent {
                Inline
            } else {
                storage(program, *element_type, bound, visiting)
            }
        }
        TypeReferenceNode::Generic {
            base_symbol,
            arguments,
            ..
        } => {
            let argument_handles = table.type_reference_handles(*arguments);
            if argument_handles.is_empty() {
                return Independent;
            }
            if argument_handles.len() <= 8 {
                let mut inline_args = [Independent; 8];
                let mut any_dependent = false;
                for (argument_index, argument) in argument_handles.iter().enumerate() {
                    let argument_usage = storage(program, *argument, bound, visiting);
                    any_dependent |= argument_usage != Independent;
                    inline_args[argument_index] = argument_usage;
                }
                if !any_dependent {
                    return Independent;
                }
                application_storage(
                    program,
                    *base_symbol,
                    &inline_args[..argument_handles.len()],
                    visiting,
                )
            } else {
                let args: Vec<_> = argument_handles
                    .iter()
                    .map(|arg| storage(program, *arg, bound, visiting))
                    .collect();
                application_storage(program, *base_symbol, &args, visiting)
            }
        }
        TypeReferenceNode::ConstExpression(expr) => {
            constant_storage(program, *expr, bound, visiting)
        }
    }
}

fn application_storage(
    program: &TypedTrees,
    base_symbol: SymbolHandle,
    args: &[Storage],
    visiting: &mut Traversal,
) -> Storage {
    use Storage::*;
    if args.iter().all(|arg| *arg == Independent) {
        return Independent;
    }
    // A recursive inline occurrence has no finite layout. A surrounding
    // reference still forms a uniform address to a sized nominal type.
    if let Some(usage) = visiting.completed.get(base_symbol, args) {
        return usage;
    }
    if visiting.active.contains(&base_symbol) {
        visiting.recursive_edges += 1;
        return Inline;
    }
    let Some(data) = program.unique_data_definition_by_symbol(base_symbol) else {
        return Invalid;
    };
    let formals = program.data_type_parameters(data);
    if formals.len() != args.len() {
        return Invalid;
    }
    let mut inline_actuals = [(SymbolHandle::default(), Independent); 8];
    let mut heap_actuals = Vec::new();
    let actuals: &Bindings = if formals.len() <= inline_actuals.len() {
        for (formal_index, (parameter, argument_usage)) in formals.iter().zip(args).enumerate() {
            inline_actuals[formal_index] = (parameter.symbol, *argument_usage);
        }
        &inline_actuals[..formals.len()]
    } else {
        heap_actuals.extend(
            formals
                .iter()
                .zip(args)
                .map(|(parameter, argument_usage)| (parameter.symbol, *argument_usage)),
        );
        &heap_actuals
    };
    let recursive_edges = visiting.recursive_edges;
    visiting.active.push(base_symbol);
    let mut usage = Uniform;
    for field in program.stored_data_fields(data) {
        usage = usage.max(storage(program, field.type_reference, actuals, visiting));
        if usage == Invalid {
            break;
        }
    }
    visiting.active.pop();
    // Results reached through an unfinished outer declaration depend on
    // which recursive edge was cut. Only complete subtrees are reusable.
    if visiting.recursive_edges == recursive_edges {
        visiting.completed.insert(base_symbol, args, usage);
    }
    usage
}

fn constant_storage(
    program: &TypedTrees,
    expr: ExpressionHandle,
    bound: &Bindings,
    visiting: &mut Traversal,
) -> Storage {
    use crate::source_state::{SubtreeEdges, SubtreeVisit, expression::ExpressionNode};
    use Storage::*;
    let found = program.subtree_any(expr, SubtreeEdges::STRUCTURAL, |_, node| {
        let uses_hidden = match node {
            ExpressionNode::Name(name) => name
                .resolved_symbol()
                .is_some_and(|s| binding(s, bound) != Independent),
            ExpressionNode::TypeExpression(ty) | ExpressionNode::ZeroValue(ty) => {
                storage(program, *ty, bound, visiting) != Independent
            }
            ExpressionNode::Call(call) => {
                let depends =
                    |argument: &crate::source_state::expression::StaticMachineArgument,
                     visiting: &mut Traversal| {
                        binding(argument.symbol, bound).max(storage(
                            program,
                            argument.type_reference,
                            bound,
                            visiting,
                        ))
                    };
                if let Some(operand) = call
                    .layout_query
                    .as_ref()
                    .and_then(|query| query.type_operand())
                {
                    depends(operand, visiting) >= Inline
                } else {
                    let authored = call.authored_machine_application;
                    call.machine_arguments
                        .iter()
                        .any(|arg| depends(arg, visiting) != Independent)
                        || (authored.is_valid()
                            && program
                                .expression_table
                                .static_machine_application_arguments(authored)
                                .iter()
                                .any(|arg| depends(arg, visiting) != Independent))
                }
            }
            _ => false,
        };
        if uses_hidden {
            SubtreeVisit::Found
        } else {
            SubtreeVisit::Descend
        }
    });
    if found { Inline } else { Independent }
}

#[cfg(test)]
mod tests {
    use crate::qualified_operator_home_tests::{checked, checked_diagnostic};
    use diagnostics::{RefusalKind, TypingRefusalKind};

    #[test]
    fn unused_package_rejects_witness_sized_fields_and_callable_abi() {
        for (prefix, field) in [
            ("", "S"),
            ("", "[S; 2]"),
            ("", "[u8; size_of::<S>()]"),
            ("", "@[S]"),
            (
                "data Maybe<T> { case None; case Some(val: T); }",
                "Maybe<S>",
            ),
            (
                "data Inner<T> { value: T; } data Outer<Q> { inner: Inner<Q>; }",
                "Outer<S>",
            ),
            (
                "data Op<T> = machine(value: T) -> u8 reaches none;",
                "Op<S>",
            ),
            ("data Op<T> = machine() -> T reaches none;", "Op<S>"),
        ] {
            let text = format!("{prefix} data Hidden<some S> {{ state: {field}; }}");
            let error = checked_diagnostic(&[("main.omg", &text)]).unwrap_err();
            assert_eq!(
                error.refusal_kind,
                Some(RefusalKind::Typing(
                    TypingRefusalKind::PackageFieldLayoutDependent
                )),
                "{field}: {error:?}"
            );
            assert!(error.source_span.is_some(), "{field}: {error:?}");
        }
    }

    #[test]
    fn nested_uniform_fields_and_uniform_by_value_callables_are_admitted() {
        let source = r#"
            data Inline<T> { value: T; }
            data Wrap<T> { state: @T; }
            data Use<T> = machine(value: Wrap<T>) -> Wrap<T> reaches none;
            data Hidden<'a, P, some S> {
                public_field: P; address: @'a Inline<S>; wrap: Wrap<S>;
                borrowed: [@'a S; 2]; width: [u8; size_of::<@S>()]; op: Use<S>;
            }
        "#;
        checked(&[("main.omg", source)]).unwrap();
    }
    #[test]
    fn resident_custody_through_a_provider_record_requires_a_linear_package() {
        use crate::qualified_operator_home_tests::{bundled_core_sources, packages_diagnostic};

        let files = bundled_core_sources();
        let owner = r#"
            use {omega}/language/core/memory/extent.omg as range;
            data Allocation<P, T> [linear] {
                storage: |range|::Extent in |range|::Extent::Granted & |range|::Extent::Resident<P,T>;
                provider_handle: u64;
            }
            data Finish<P, T> = machine(owner: Allocation<P,T>) reaches none;
            data Job<P, some S> [linear] { owner: Allocation<P,S>; finish: Finish<P,S>; }
            data Operations<P, some S> { finish: Finish<P,S>; }
        "#;
        let check = |text: &str| {
            let mut units: Vec<_> = files
                .iter()
                .map(|(path, text)| (0, path.as_str(), text.as_str()))
                .collect();
            units.push((31, "client.omg", text));
            packages_diagnostic(&units, &[])
        };
        check(owner).expect("owned fields and by-value consuming operations have uniform layout");
        let affine = owner.replace("Job<P, some S> [linear]", "Job<P, some S>");
        let error = check(&affine).expect_err("the owner field requires linearity");
        assert_eq!(
            error.refusal_kind,
            Some(RefusalKind::Typing(
                TypingRefusalKind::PackageFieldRequiresLinearity
            )),
            "{error:?}"
        );
        assert!(error.source_span.is_some(), "{error:?}");
    }

    #[test]
    fn completed_table_tracks_distinct_argument_lists_and_updates_in_place() {
        use super::{CompletedTable, Storage};
        use symbols::SymbolHandle;

        let mut table = CompletedTable::default();
        let wrap = SymbolHandle::from_parts(12, 1);
        let alloc = SymbolHandle::from_parts(19, 1);
        assert_eq!(table.get(wrap, &[Storage::Inline]), None);

        table.insert(wrap, &[Storage::Inline], Storage::Uniform);
        table.insert(
            alloc,
            &[Storage::Independent, Storage::Inline],
            Storage::Owned,
        );
        table.insert(
            alloc,
            &[Storage::Independent, Storage::Uniform],
            Storage::Uniform,
        );
        // Trigger growth and verify existing entries remain intact.
        for arena_index in 100..112 {
            let symbol = SymbolHandle::from_parts(arena_index, 1);
            table.insert(symbol, &[Storage::Inline], Storage::Uniform);
        }
        table.insert(wrap, &[Storage::Inline], Storage::Owned);

        assert_eq!(table.get(wrap, &[Storage::Inline]), Some(Storage::Owned));
        assert_eq!(
            table.get(alloc, &[Storage::Independent, Storage::Inline]),
            Some(Storage::Owned)
        );
        assert_eq!(
            table.get(alloc, &[Storage::Independent, Storage::Uniform]),
            Some(Storage::Uniform)
        );
        assert_eq!(
            table.get(SymbolHandle::from_parts(111, 1), &[Storage::Inline]),
            Some(Storage::Uniform)
        );
        assert_eq!(
            table.get(SymbolHandle::from_parts(999, 1), &[Storage::Inline]),
            None
        );
    }
}
