//! Builtin function/type/integer-family queries and display paths on
//! `SymbolTable`.

use super::*;

impl SymbolTable {
    pub fn builtin_function_symbol(&self, function: BuiltinFunction) -> Option<SymbolHandle> {
        let builtin_offset = BUILTIN_TYPE_COUNT.checked_add(function.ordinal())?;
        self.child_handles(self.root)?
            .nth(builtin_offset)
            .filter(|symbol| self.get(*symbol).kind == SymbolKind::BuiltinFunction)
    }

    /*
        Classify only an exact compiler-installed root builtin-function slot.
        Names are deliberately irrelevant: same-spelled package declarations
        and generated source-free symbols are not compiler functions.
    */
    pub fn builtin_function_for_symbol(&self, symbol: SymbolHandle) -> Option<BuiltinFunction> {
        if !symbol.is_valid() || self.get(symbol).kind != SymbolKind::BuiltinFunction {
            return None;
        }
        self.root_slot_ordinal(symbol, BUILTIN_TYPE_COUNT, BuiltinFunction::COUNT)
            .and_then(BuiltinFunction::from_ordinal)
    }

    /*
        The root child installed for `declaration`, if this table carries the
        fixed `core::*` vocabulary at its canonical slots.
    */
    pub fn fixed_core_declaration_symbol(
        &self,
        declaration: FixedCoreDeclaration,
    ) -> Option<SymbolHandle> {
        let offset = BUILTIN_TYPE_COUNT
            .checked_add(BuiltinFunction::COUNT)?
            .checked_add(declaration.ordinal())?;
        self.child_handles(self.root)?
            .nth(offset)
            .filter(|symbol| self.get(*symbol).kind == SymbolKind::MathematicalDefinition)
    }

    /*
        Classify only an exact compiler-installed fixed `core::*` slot. An
        authored mathematical definition with the same spelling is not one.
    */
    pub fn fixed_core_declaration_for_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> Option<FixedCoreDeclaration> {
        if !symbol.is_valid() || self.get(symbol).kind != SymbolKind::MathematicalDefinition {
            return None;
        }
        self.root_slot_ordinal(
            symbol,
            BUILTIN_TYPE_COUNT.checked_add(BuiltinFunction::COUNT)?,
            FixedCoreDeclaration::COUNT,
        )
        .and_then(FixedCoreDeclaration::from_ordinal)
    }

    /// The compiler's mathematical universe sorts. Their sole operand is a
    /// level in the proof calculus, with no ordinary constant carrier.
    pub fn universe_sort_for_symbol(&self, symbol: SymbolHandle) -> Option<FixedCoreDeclaration> {
        self.fixed_core_declaration_for_symbol(symbol)
            .filter(|sort| {
                matches!(
                    sort,
                    FixedCoreDeclaration::Type | FixedCoreDeclaration::Strict
                )
            })
    }

    /*
        The member's compiler-installed slot beneath its exact builtin owner.
        A package member with the same spelling never supplies this identity.
    */
    pub fn builtin_type_member_symbol(&self, member: BuiltinTypeMember) -> Option<SymbolHandle> {
        self.child_handles(
            self.child_handles(self.root)?
                .nth(member.owner().ordinal())?,
        )?
        .nth(member.ordinal())
        .filter(|symbol| self.get(*symbol).kind == SymbolKind::MathematicalDefinition)
    }

    pub fn builtin_type_member(&self, symbol: SymbolHandle) -> Option<BuiltinTypeMember> {
        symbol.is_valid().then_some(())?;
        let member = BuiltinTypeMember::AddressBound;
        (self.builtin_type_member_symbol(member) == Some(symbol)).then_some(member)
    }

    /// Scalar meaning is derived from the selected builtin, never its display name.
    pub fn primitive_type(
        &self,
        symbol: SymbolHandle,
    ) -> Option<crate::source_symbols::PrimitiveType> {
        self.builtin_type_atom(symbol)
            .and_then(crate::source_symbols::PrimitiveType::from_builtin_atom)
    }

    /*
        Classify only a compiler-installed root builtin type. A package
        declaration with the same spelling has a declaration kind, and a
        generated symbol has a derivation origin, so neither is a compiler
        atom.

        A fixed root slot answers for the roster. Every other installed
        builtin type is an integer carrier the compilation names
        (`integer_type_symbol`), and its name is that carrier's decimal
        spelling: the carrier is read back from it, so `u13` needs no row
        anywhere and has the same kind of identity `u32` has.
    */
    pub fn builtin_type_atom(&self, symbol: SymbolHandle) -> Option<BuiltinTypeAtom> {
        if !symbol.is_valid() {
            return None;
        }
        let entry = self.get(symbol);
        if entry.kind != SymbolKind::BuiltinType {
            return None;
        }
        if let Some(slot) = self.root_slot_ordinal(symbol, 0, BUILTIN_TYPE_COUNT) {
            return BuiltinTypeAtom::from_ordinal(slot);
        }
        if entry.parent != self.root || entry.generated_from.is_valid() {
            return None;
        }
        self.integer_family(symbol)
            .map(BuiltinTypeAtom::UnboundedInteger)
            .or_else(|| {
                FixedInteger::from_decimal_spelling(self.name(symbol)).map(BuiltinTypeAtom::Integer)
            })
            .filter(|atom| atom.roster_ordinal().is_none())
    }

    /*
        The symbol of a builtin type atom, when this table has one: the fixed
        slot of a roster member, otherwise the builtin type installed under
        an integer carrier's spelling. `None` for a carrier means no source
        of this compilation named it, so nothing can refer to it yet.
    */
    pub fn builtin_atom_symbol(&self, atom: BuiltinTypeAtom) -> Option<SymbolHandle> {
        if let Some(slot) = atom.roster_ordinal() {
            return self
                .child_handles(self.root)?
                .nth(slot)
                .filter(|symbol| self.get(*symbol).kind == SymbolKind::BuiltinType);
        }
        let name = atom.symbol_name();
        self.root_name_rows()
            .by_name
            .get(name.as_ref())
            .into_iter()
            .flatten()
            .map(|&(_, symbol)| symbol)
            .find(|symbol| self.builtin_type_atom(*symbol) == Some(atom))
    }

    /*
        Install a builtin type for each integer carrier that has no symbol
        yet, so a name such as `u13` resolves the way `u32` does. Carriers
        already present, including the eight with fixed slots, are left
        alone: one carrier has one symbol for the life of the table.
    */
    pub fn install_integer_types(&mut self, carriers: impl IntoIterator<Item = FixedInteger>) {
        let mut missing = carriers
            .into_iter()
            .filter(|carrier| {
                self.builtin_atom_symbol(BuiltinTypeAtom::Integer(*carrier))
                    .is_none()
            })
            .collect::<Vec<_>>();
        if missing.is_empty() {
            return;
        }
        if missing.len() == 1 {
            let name = missing[0].to_string();
            self.append_children(
                self.root,
                std::iter::once((SymbolKind::BuiltinType, SymbolNameRef::Borrowed(&name))),
            );
            return;
        }
        if !missing.is_sorted() {
            missing.sort_unstable();
        }
        missing.dedup();
        let names = missing
            .iter()
            .map(|carrier| carrier.to_string())
            .collect::<Vec<_>>();
        self.append_children(
            self.root,
            names
                .iter()
                .map(|name| (SymbolKind::BuiltinType, SymbolNameRef::Borrowed(name))),
        );
    }

    /*
        `u<N>` and `i<N>` apply a family of integers to a width, and the head
        of such an application needs a declaration to name, the way
        `Pair<u8>` names `Pair`. The two heads are builtin types installed
        beside the program's declarations under the spellings `u` and `i`, so
        they resolve like any other type name. They are installed only for a
        compilation that keeps such an application: every position a table
        without one publishes stays where it was.

        A bare head names the unbounded computational integer of its sign.
        Applying the head to a width selects a fixed-width carrier.
    */
    pub fn install_integer_families(&mut self) {
        let missing = [IntegerSign::Unsigned, IntegerSign::Signed]
            .into_iter()
            .filter(|sign| self.integer_family_symbol(*sign).is_none())
            .map(|sign| {
                (
                    SymbolKind::BuiltinType,
                    SymbolNameRef::Static(integer_family_name(sign)),
                )
            })
            .collect::<Vec<_>>();
        if !missing.is_empty() {
            self.append_children(self.root, missing);
        }
    }

    /* The sign of the integer family `symbol` is the head of, if it is one. */
    pub fn integer_family(&self, symbol: SymbolHandle) -> Option<IntegerSign> {
        if !symbol.is_valid() {
            return None;
        }
        let entry = self.get(symbol);
        if entry.kind != SymbolKind::BuiltinType
            || entry.parent != self.root
            || entry.generated_from.is_valid()
        {
            return None;
        }
        [IntegerSign::Unsigned, IntegerSign::Signed]
            .into_iter()
            .find(|sign| self.name(symbol) == integer_family_name(*sign))
    }

    pub fn integer_family_symbol(&self, sign: IntegerSign) -> Option<SymbolHandle> {
        self.root_name_rows()
            .by_name
            .get(integer_family_name(sign))
            .into_iter()
            .flatten()
            .map(|&(_, symbol)| symbol)
            .find(|symbol| self.integer_family(*symbol) == Some(sign))
    }

    /*
        Ordinal of `symbol` among the `count` compiler-installed root slots
        starting at root child `first`. The builder installs those slots as
        the root's first contiguous children, so an ordinal is an arena
        distance from the first child, confirmed by `nth` rather than a scan.
    */
    fn root_slot_ordinal(&self, symbol: SymbolHandle, first: usize, count: usize) -> Option<usize> {
        let start = self.child_handles(self.root)?.next()?;
        let ordinal = symbol.arena_index().checked_sub(start.arena_index())? as usize;
        let slot = ordinal.checked_sub(first).filter(|slot| *slot < count)?;
        (self.child_handles(self.root)?.nth(ordinal) == Some(symbol)).then_some(slot)
    }

    /*
        `display_path` for a roster member through the per-table snapshot:
        zero allocation on a hit, and handles minted after the snapshot
        (generated roots, late module registrations, extension children)
        miss the map and fall back to the parent walk.
    */
    pub(in crate::source_symbols) fn indexed_display_path(
        &self,
        symbol: SymbolHandle,
    ) -> std::borrow::Cow<'_, str> {
        match self.module_path_index.paths.get(&symbol) {
            Some(path) => std::borrow::Cow::Borrowed(path.as_ref()),
            None => std::borrow::Cow::Owned(self.display_path(symbol, "::")),
        }
    }

    /// Compare `display_path(symbol, "::")` against `authored` without
    /// allocating when `symbol` is in the eager path index.
    pub fn display_path_eq(&self, symbol: SymbolHandle, authored: &str) -> bool {
        self.indexed_display_path(symbol).as_ref() == authored
    }

    /// Whether two symbols share the same `"::"`-joined display path.
    pub fn same_display_path(&self, left: SymbolHandle, right: SymbolHandle) -> bool {
        left == right
            || self.indexed_display_path(left).as_ref() == self.indexed_display_path(right).as_ref()
    }

    pub fn display_path(&self, symbol: SymbolHandle, separator: &str) -> String {
        if !symbol.is_valid() || symbol == self.root {
            return String::new();
        }

        let parent = self.namespace_parent(symbol);
        if !parent.is_valid() || parent == self.root {
            return self.name(symbol).to_owned();
        }

        let mut names = vec![self.name(symbol)];
        let mut current = parent;

        while current.is_valid() && current != self.root {
            names.push(self.name(current));
            current = self.namespace_parent(current);
        }

        let byte_count = names.iter().map(|name| name.len()).sum::<usize>()
            + separator
                .len()
                .saturating_mul(names.len().saturating_sub(1));
        let mut path = String::with_capacity(byte_count);

        for (index, name) in names.iter().rev().enumerate() {
            if index > 0 {
                path.push_str(separator);
            }

            path.push_str(name);
        }

        path
    }

    pub fn symbols(&self) -> &SymbolHierarchy {
        &self.symbols
    }

    pub fn names(&self) -> &SymbolRows<SymbolName> {
        &self.names
    }
}
