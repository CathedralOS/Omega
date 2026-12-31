// Lexical lookup, domain-carrier resolution, overload selection, qualified/alias/trait
// path resolution, and refusal recording on `SideTableSymbolIndex`.

use super::*;

impl SideTableSymbolIndex {
    pub(super) fn find_public_direct_child_in_namespace(
        &self,
        parent: SymbolId,
        name_id: u32,
        namespace_mask: u32,
    ) -> Option<SymbolId> {
        let mut cursor = self.lookup_parent_name_last(parent, name_id);
        let mut found = None;
        while cursor != 0 {
            let slot = (cursor - 1) as usize;
            let Some(record) = self.record_by_slot(slot) else {
                break;
            };
            if record.is_public() && record.kind.in_namespace(namespace_mask) {
                found = Some(SymbolId::from_zero_based(slot));
            }
            cursor = record.parent_name_prev;
        }
        found
    }

    // A domain owns the qualified member, but its declaring file supplies
    // the lexical scope for the member's signature and body.
    fn lexical_parent(&self, record: &SymbolRecord) -> Option<SymbolId> {
        let parent = record.parent()?;
        if record.kind == SideTableSymbolKind::Machine
            && self.record(parent)?.kind == SideTableSymbolKind::Domain
        {
            return self.source_module(record.source_id());
        }
        Some(parent)
    }

    fn source_module(&self, source_id: SourceId) -> Option<SymbolId> {
        let dense_slot = source_id.0;
        if let Some(prefix) = &self.installed {
            if dense_slot < DENSE_SOURCE_MODULE_LIMIT {
                if let Some(&raw) = prefix.source_modules_dense.get(dense_slot)
                    && let Some(existing) = SymbolId::new(raw)
                {
                    return Some(existing);
                }
            } else if let Ok(position) = prefix
                .source_modules
                .binary_search_by_key(&source_id.0, |(existing, _)| existing.0)
            {
                return Some(prefix.source_modules[position].1);
            }
            if !self.local.source_modules.is_empty()
                && let Ok(position) = self
                    .local
                    .source_modules
                    .binary_search_by_key(&source_id.0, |(existing, _)| existing.0)
            {
                return Some(self.local.source_modules[position].1);
            }
            return None;
        }
        if dense_slot < DENSE_SOURCE_MODULE_LIMIT {
            return SymbolId::new(*self.local.source_modules_dense.get(dense_slot)?);
        }
        let position = self
            .local
            .source_modules
            .binary_search_by_key(&source_id.0, |(existing, _)| existing.0)
            .ok()?;
        Some(self.local.source_modules[position].1)
    }

    pub(crate) fn ensure_source_module(&mut self, source_id: SourceId) -> SymbolId {
        let dense_slot = source_id.0;
        if let Some(prefix) = &self.installed {
            if dense_slot < DENSE_SOURCE_MODULE_LIMIT {
                if let Some(&raw) = prefix.source_modules_dense.get(dense_slot)
                    && let Some(existing) = SymbolId::new(raw)
                {
                    return existing;
                }
            } else if let Ok(position) = prefix
                .source_modules
                .binary_search_by_key(&source_id.0, |(existing, _)| existing.0)
            {
                return prefix.source_modules[position].1;
            }
            return match self
                .local
                .source_modules
                .binary_search_by_key(&source_id.0, |(existing, _)| existing.0)
            {
                Ok(position) => self.local.source_modules[position].1,
                Err(position) => {
                    let module_symbol = self.insert_symbol(
                        SideTableSymbolKind::Module,
                        Some(SymbolId::ROOT),
                        self.empty_name_id,
                        source_id,
                        true,
                        None,
                    );
                    self.local
                        .source_modules
                        .insert(position, (source_id, module_symbol));
                    module_symbol
                }
            };
        }
        if dense_slot < DENSE_SOURCE_MODULE_LIMIT {
            if let Some(&raw) = self.local.source_modules_dense.get(dense_slot)
                && let Some(existing) = SymbolId::new(raw)
            {
                return existing;
            }
            let module_symbol = self.insert_symbol(
                SideTableSymbolKind::Module,
                Some(SymbolId::ROOT),
                self.empty_name_id,
                source_id,
                true,
                None,
            );
            if dense_slot >= self.local.source_modules_dense.len() {
                self.local.source_modules_dense.resize(dense_slot + 1, 0);
            }
            self.local.source_modules_dense[dense_slot] = module_symbol.raw();
            return module_symbol;
        }
        match self
            .local
            .source_modules
            .binary_search_by_key(&source_id.0, |(existing, _)| existing.0)
        {
            Ok(position) => self.local.source_modules[position].1,
            Err(position) => {
                let module_symbol = self.insert_symbol(
                    SideTableSymbolKind::Module,
                    Some(SymbolId::ROOT),
                    self.empty_name_id,
                    source_id,
                    true,
                    None,
                );
                self.local
                    .source_modules
                    .insert(position, (source_id, module_symbol));
                module_symbol
            }
        }
    }

    pub(crate) fn find_direct_child_in_namespace(
        &self,
        parent: SymbolId,
        name_id: u32,
        namespace_mask: u32,
    ) -> Option<SymbolId> {
        let mut cursor = self.lookup_parent_name_last(parent, name_id);
        let mut found = None;
        while cursor != 0 {
            let slot = (cursor - 1) as usize;
            let Some(record) = self.record_by_slot(slot) else {
                break;
            };
            if record.kind.in_namespace(namespace_mask) {
                found = Some(SymbolId::from_zero_based(slot));
            }
            cursor = record.parent_name_prev;
        }
        found
    }

    pub(crate) fn find_direct_member_in_namespace(
        &self,
        parent: SymbolId,
        name_id: u32,
        namespace_mask: u32,
    ) -> Option<SymbolId> {
        let mut cursor = self.lookup_parent_name_last(parent, name_id);
        let mut found = None;
        while cursor != 0 {
            let slot = (cursor - 1) as usize;
            let Some(record) = self.record_by_slot(slot) else {
                break;
            };
            if record.kind.in_namespace(namespace_mask)
                && !matches!(
                    record.kind,
                    SideTableSymbolKind::GenericParam | SideTableSymbolKind::GenericConstParam
                )
            {
                found = Some(SymbolId::from_zero_based(slot));
            }
            cursor = record.parent_name_prev;
        }
        found
    }

    pub(crate) fn set_domain_carrier_name(
        &mut self,
        symbol: SymbolId,
        carrier_name_id: u32,
        path_name_id: u32,
    ) {
        if let Some(meta) = self.decl_meta_mut_by_slot(symbol.zero_based_index()) {
            meta.domain_carrier_name_id = carrier_name_id;
            meta.domain_path_name_id = path_name_id;
        }
    }

    pub(crate) fn find_direct_domain_for_carrier(
        &self,
        parent: SymbolId,
        leaf_name_id: u32,
        carrier_name_id: u32,
        alias_carrier_name_id: Option<u32>,
    ) -> Option<SymbolId> {
        let mut cursor = self.lookup_parent_name_last(parent, leaf_name_id);
        let mut matched = None;
        let mut matched_count = 0usize;
        let mut unqualified = None;
        let mut total_domains = 0usize;
        while cursor != 0 {
            let slot = (cursor - 1) as usize;
            let Some(record) = self.record_by_slot(slot) else {
                break;
            };
            if record.kind == SideTableSymbolKind::Domain {
                let symbol = SymbolId::from_zero_based(slot);
                let domain_carrier_name_id = self
                    .decl_meta_by_slot(slot)
                    .map_or(0, |meta| meta.domain_carrier_name_id);
                total_domains += 1;
                if domain_carrier_name_id == carrier_name_id
                    || alias_carrier_name_id.is_some_and(|id| domain_carrier_name_id == id)
                {
                    matched = Some(symbol);
                    matched_count += 1;
                } else if domain_carrier_name_id == 0 {
                    unqualified = Some(symbol);
                }
            }
            cursor = record.parent_name_prev;
        }
        if matched_count == 1 {
            return matched;
        }
        if matched_count == 0 && total_domains == 1 {
            return unqualified;
        }
        None
    }

    pub(crate) fn lexical_domain_for_carrier(
        &self,
        scope: SymbolId,
        leaf_name: &str,
        carrier_name_id: u32,
        raw_carrier_name: Option<&str>,
    ) -> Option<SymbolId> {
        let leaf_name_id = self.names.lookup(leaf_name)?;
        let raw_carrier_name_id = raw_carrier_name.and_then(|name| self.names.lookup(name));
        let mut current_scope = Some(scope);
        let mut depth = 0usize;
        while let Some(scope_symbol) = current_scope {
            if depth >= MAX_SCOPE_WALK_DEPTH {
                break;
            }
            depth += 1;
            if let Some(found) = self.find_direct_domain_for_carrier(
                scope_symbol,
                leaf_name_id,
                carrier_name_id,
                raw_carrier_name_id,
            ) {
                return Some(found);
            }
            let Some(record) = self.record(scope_symbol) else {
                break;
            };
            if record.kind == SideTableSymbolKind::Module {
                if self.is_build_scope_source(record.source_id())
                    && let Some(prelude_module) = self.build_prelude_module
                    && prelude_module != scope_symbol
                    && let Some(found) = self.find_direct_domain_for_carrier(
                        prelude_module,
                        leaf_name_id,
                        carrier_name_id,
                        raw_carrier_name_id,
                    )
                    && self.record(found).is_some_and(|row| row.is_public())
                {
                    return Some(found);
                }
                break;
            }
            current_scope = self.lexical_parent(record);
        }
        None
    }

    /// Carrier-qualified domains may share a leaf in one file. Namespace lookup
    /// alone cannot distinguish them, so never publish an arbitrary sibling.
    pub(in crate::side_table) fn unique_domain_declaration(&self, symbol: SymbolId) -> bool {
        let Some(domain) = self.record(symbol) else {
            return false;
        };
        if domain.kind != SideTableSymbolKind::Domain || self.item_handle(symbol).is_none() {
            return false;
        }
        let Some(parent) = domain.parent() else {
            return false;
        };
        let mut cursor = self.lookup_parent_name_last(parent, domain.name_id);
        if cursor == 0 {
            return false;
        }
        while cursor != 0 {
            let slot = (cursor - 1) as usize;
            let Some(record) = self.record_by_slot(slot) else {
                break;
            };
            if slot != symbol.zero_based_index() && record.kind == SideTableSymbolKind::Domain {
                return false;
            }
            cursor = record.parent_name_prev;
        }
        true
    }

    pub(crate) fn find_direct_child_by_name_and_kind(
        &self,
        parent: SymbolId,
        name_id: u32,
        kind: SideTableSymbolKind,
    ) -> Option<SymbolId> {
        let mut cursor = self.lookup_parent_name_last(parent, name_id);
        let mut found = None;
        while cursor != 0 {
            let slot = (cursor - 1) as usize;
            let Some(record) = self.record_by_slot(slot) else {
                break;
            };
            if record.kind == kind {
                found = Some(SymbolId::from_zero_based(slot));
            }
            cursor = record.parent_name_prev;
        }
        found
    }

    pub(crate) fn find_visible_runtime_binding(
        &self,
        scope: SymbolId,
        name_id: u32,
    ) -> Option<SymbolId> {
        if name_id == 0 {
            return None;
        }
        let mut current_scope = Some(scope);
        let mut depth = 0usize;
        while let Some(scope_symbol) = current_scope {
            if depth >= MAX_SCOPE_WALK_DEPTH {
                break;
            }
            depth += 1;
            let mut cursor = self.lookup_parent_name_last(scope_symbol, name_id);
            while cursor != 0 {
                let slot = (cursor - 1) as usize;
                let Some(record) = self.record_by_slot(slot) else {
                    break;
                };
                if record.kind.is_runtime_binding()
                    || record.kind == SideTableSymbolKind::GenericConstParam
                {
                    return Some(SymbolId::from_zero_based(slot));
                }
                cursor = record.parent_name_prev;
            }
            let Some(record) = self.record(scope_symbol) else {
                break;
            };
            if matches!(
                record.kind,
                SideTableSymbolKind::Machine | SideTableSymbolKind::State
            ) {
                break;
            }
            current_scope = self.lexical_parent(record);
        }
        None
    }

    pub(crate) fn find_lexical_child(
        &self,
        parent: SymbolId,
        name_id: u32,
        namespace_mask: u32,
        allow_runtime: bool,
    ) -> Option<SymbolId> {
        self.find_lexical_child_in_scope(parent, name_id, namespace_mask, allow_runtime, false)
    }

    #[inline(always)]
    fn find_lexical_child_in_scope_with_bloom(
        &self,
        parent: SymbolId,
        name_id: u32,
        bloom_mask: u64,
        namespace_mask: u32,
        allow_runtime: bool,
        crossed_data_boundary: bool,
    ) -> Option<SymbolId> {
        let mut cursor = self.lookup_parent_name_last_with_bloom(parent, name_id, bloom_mask);
        while cursor != 0 {
            let slot = (cursor - 1) as usize;
            let Some(record) = self.record_by_slot(slot) else {
                break;
            };
            let blocked_by_data_boundary =
                crossed_data_boundary && record.is_non_inheritable_data_value_param();
            if !blocked_by_data_boundary
                && (allow_runtime || !record.kind.is_runtime_binding())
                && record.kind.in_namespace(namespace_mask)
            {
                return Some(SymbolId::from_zero_based(slot));
            }
            cursor = record.parent_name_prev;
        }
        None
    }

    fn find_lexical_child_in_scope(
        &self,
        parent: SymbolId,
        name_id: u32,
        namespace_mask: u32,
        allow_runtime: bool,
        crossed_data_boundary: bool,
    ) -> Option<SymbolId> {
        if name_id == 0 {
            return None;
        }
        self.find_lexical_child_in_scope_with_bloom(
            parent,
            name_id,
            name_bloom_mask(name_id),
            namespace_mask,
            allow_runtime,
            crossed_data_boundary,
        )
    }

    #[inline]
    pub(crate) fn lexical_static_candidate(
        &self,
        scope: SymbolId,
        name: &str,
        namespace_mask: u32,
    ) -> Option<SymbolId> {
        let name_id = self.names.lookup(name)?;
        self.lexical_candidate_by_id_with_runtime(scope, name_id, namespace_mask, false)
    }

    #[inline]
    fn lexical_candidate_by_id(
        &self,
        scope: SymbolId,
        name_id: u32,
        namespace_mask: u32,
    ) -> Option<SymbolId> {
        self.lexical_candidate_by_id_with_runtime(scope, name_id, namespace_mask, true)
    }

    #[inline]
    fn lexical_candidate_by_id_with_runtime(
        &self,
        scope: SymbolId,
        name_id: u32,
        namespace_mask: u32,
        initial_allow_runtime: bool,
    ) -> Option<SymbolId> {
        let bloom_mask = name_bloom_mask(name_id);
        let declaration_count = self.declaration_count();
        let has_build_scopes = self.has_build_scope_sources();
        let mut current_scope = Some(scope);
        let mut allow_runtime = initial_allow_runtime;
        let mut crossed_data_boundary = false;
        let mut depth = 0usize;
        while let Some(scope_symbol) = current_scope {
            if depth >= MAX_SCOPE_WALK_DEPTH {
                break;
            }
            depth += 1;
            let scope_slot = scope_symbol.zero_based_index();
            let Some(record) = self.record_by_slot(scope_slot) else {
                break;
            };
            let mut cursor = self.lookup_parent_name_last_for_record(
                scope_symbol,
                scope_slot,
                record.child_name_bloom,
                declaration_count,
                name_id,
                bloom_mask,
            );
            while cursor != 0 {
                let slot = (cursor - 1) as usize;
                let Some(child) = self.record_by_slot(slot) else {
                    break;
                };
                let blocked_by_data_boundary =
                    crossed_data_boundary && child.is_non_inheritable_data_value_param();
                if !blocked_by_data_boundary
                    && (allow_runtime || !child.kind.is_runtime_binding())
                    && child.kind.in_namespace(namespace_mask)
                {
                    return Some(SymbolId::from_zero_based(slot));
                }
                cursor = child.parent_name_prev;
            }
            let kind = record.kind;
            if kind == SideTableSymbolKind::Trait
                && let Some(found) =
                    self.find_inherited_trait_member(scope_symbol, name_id, namespace_mask)
            {
                return Some(found);
            }
            if kind == SideTableSymbolKind::Module {
                let module_source_id = record.source_id();
                if has_build_scopes && self.is_build_scope_source(module_source_id) {
                    if let Some(prelude_module) = self.build_prelude_module
                        && prelude_module != scope_symbol
                        && let Some(found) = self.find_public_direct_child_in_namespace(
                            prelude_module,
                            name_id,
                            namespace_mask,
                        )
                    {
                        return Some(found);
                    }
                    let scan_product_modules = |tables: &DeclarationTables| {
                        let entries = tables.build_package_product_groups.as_slice();
                        let start = entries.partition_point(|&(entry_source, _)| {
                            entry_source.0 < module_source_id.0
                        });
                        for &(entry_source, group_index) in &entries[start..] {
                            if entry_source.0 != module_source_id.0 {
                                break;
                            }
                            let Some(product_modules) =
                                tables.product_module_group(group_index as usize)
                            else {
                                continue;
                            };
                            for &product_module in product_modules {
                                if product_module != scope_symbol
                                    && let Some(found) = self.find_direct_child_in_namespace(
                                        product_module,
                                        name_id,
                                        namespace_mask,
                                    )
                                {
                                    return Some(found);
                                }
                            }
                        }
                        None
                    };
                    if let Some(found) = scan_product_modules(&self.local) {
                        return Some(found);
                    }
                    if let Some(prefix) = &self.installed
                        && !prefix.build_package_product_groups.is_empty()
                        && let Some(found) = scan_product_modules(prefix)
                    {
                        return Some(found);
                    }
                }
                if name_id == self.nat_name_id
                    && let Some(nat_module) = self.core_nat_module
                    && nat_module != scope_symbol
                    && let Some(found) = self.find_public_direct_child_in_namespace(
                        nat_module,
                        name_id,
                        namespace_mask,
                    )
                {
                    return Some(found);
                }
            }
            if matches!(
                kind,
                SideTableSymbolKind::Machine | SideTableSymbolKind::State
            ) {
                allow_runtime = false;
            }
            if kind == SideTableSymbolKind::Data {
                crossed_data_boundary = true;
            }
            current_scope = self.lexical_parent(record);
        }
        None
    }

    #[cold]
    #[inline(never)]
    fn resolve_dynamic_builtin_type(&mut self, name: &str) -> Option<SymbolId> {
        if !BuiltinTypeAtom::is_resolvable_type_spelling(name) {
            return None;
        }
        let interned = self.names.intern(name);
        if let Some(existing) =
            self.find_direct_child_in_namespace(SymbolId::ROOT, interned, NS_TYPE)
        {
            return Some(existing);
        }
        Some(self.insert_symbol(
            SideTableSymbolKind::BuiltinType,
            Some(SymbolId::ROOT),
            interned,
            SourceId(0),
            true,
            None,
        ))
    }

    pub(crate) fn lexical_candidate(
        &mut self,
        scope: SymbolId,
        name: &str,
        namespace_mask: u32,
    ) -> Option<SymbolId> {
        if let Some(name_id) = self.names.lookup(name)
            && let Some(found) = self.lexical_candidate_by_id(scope, name_id, namespace_mask)
        {
            return Some(found);
        }
        // Invalid decimal widths are reserved at declarations but cannot
        // acquire a symbol here and reach typing as ordinary data.
        if (namespace_mask & NS_TYPE) != 0 {
            return self.resolve_dynamic_builtin_type(name);
        }
        None
    }

    /// Checks whether `name` refers to a runtime binding (`Parameter`, `Local`, or
    /// `PatternBinding`) in an enclosing scope past a `Machine`/`State` boundary.
    pub(crate) fn enclosing_runtime_binding(
        &self,
        scope: SymbolId,
        name: &str,
    ) -> Option<SymbolId> {
        let name_id = self.names.lookup(name)?;
        let mut current_scope = Some(scope);
        let mut crossed_machine = false;
        let mut depth = 0usize;
        while let Some(scope_symbol) = current_scope {
            if depth >= MAX_SCOPE_WALK_DEPTH {
                break;
            }
            depth += 1;
            if crossed_machine
                && let Some(found) = self.find_lexical_child(scope_symbol, name_id, NS_VALUE, true)
                && self.record(found).is_some_and(|record| {
                    matches!(
                        record.kind,
                        SideTableSymbolKind::Parameter
                            | SideTableSymbolKind::Local
                            | SideTableSymbolKind::PatternBinding
                    )
                })
            {
                return Some(found);
            }
            let record = self.record(scope_symbol)?;
            if matches!(
                record.kind,
                SideTableSymbolKind::Machine | SideTableSymbolKind::State
            ) {
                crossed_machine = true;
            }
            current_scope = self.lexical_parent(record);
        }
        None
    }

    #[inline(always)]
    pub(crate) fn is_overloaded_machine(&self, symbol: SymbolId) -> bool {
        self.record(symbol)
            .is_some_and(|record| record.has_overload_group())
    }

    pub(crate) fn select_overload_by_arity(
        &self,
        candidate: SymbolId,
        argument_count: usize,
    ) -> Option<SymbolId> {
        let group = self
            .decl_meta_by_slot(candidate.zero_based_index())?
            .overload_group?;
        let mut matched: Option<SymbolId> = None;
        let mut scan = |entries: &[(SymbolId, SymbolId)]| -> bool {
            let start = entries.partition_point(|&(existing_group, _)| existing_group < group);
            for &(existing_group, member) in &entries[start..] {
                if existing_group != group {
                    break;
                }
                if let Some(meta) = self.decl_meta_by_slot(member.zero_based_index())
                    && meta.parameter_count as usize == argument_count
                {
                    if let Some(prev) = matched {
                        if prev != member {
                            return false;
                        }
                    } else {
                        matched = Some(member);
                    }
                }
            }
            true
        };
        if let Some(prefix) = &self.installed
            && !prefix.overload_group_members.is_empty()
            && !scan(&prefix.overload_group_members)
        {
            return None;
        }
        if !self.local.overload_group_members.is_empty()
            && !scan(&self.local.overload_group_members)
        {
            return None;
        }
        matched
    }

    fn record_overload_group_member(&mut self, group: SymbolId, member: SymbolId) {
        let key = (group, member);
        if let Err(position) = self.local.overload_group_members.binary_search(&key) {
            self.local.overload_group_members.insert(position, key);
        }
    }

    pub(crate) fn record_overload_pair(
        &mut self,
        side_table: &mut ResolvedSideTable,
        prior_symbol: SymbolId,
        new_symbol: SymbolId,
        new_parameter_count: u32,
        new_first_parameter_slot: u32,
    ) {
        let group = self
            .decl_meta_by_slot(prior_symbol.zero_based_index())
            .and_then(|meta| meta.overload_group)
            .unwrap_or(prior_symbol);

        if let Some(prior_record) = self.record_mut(prior_symbol) {
            prior_record.flags |= SYMBOL_FLAG_HAS_OVERLOAD_GROUP;
        }
        if let Some(prior_meta) = self.decl_meta_mut_by_slot(prior_symbol.zero_based_index()) {
            prior_meta.overload_group = Some(group);
            let prior_first_slot = prior_meta.first_parameter_slot;
            side_table.record_machine_overload(MachineOverloadEntry {
                machine_symbol: prior_symbol,
                free: true,
                group,
                first_parameter_slot: prior_first_slot,
            });
            self.record_overload_group_member(group, prior_symbol);
        }

        if let Some(new_record) = self.record_mut(new_symbol) {
            new_record.flags |= SYMBOL_FLAG_OVERLOAD_FREE | SYMBOL_FLAG_HAS_OVERLOAD_GROUP;
        }
        if let Some(new_meta) = self.decl_meta_mut_by_slot(new_symbol.zero_based_index()) {
            new_meta.overload_group = Some(group);
            new_meta.parameter_count = new_parameter_count;
            new_meta.first_parameter_slot = new_first_parameter_slot;
            self.record_overload_group_member(group, new_symbol);
        }
        side_table.record_machine_overload(MachineOverloadEntry {
            machine_symbol: new_symbol,
            free: true,
            group,
            first_parameter_slot: new_first_parameter_slot,
        });
    }

    pub(crate) fn lookup_file_alias(
        &self,
        side_table: &ResolvedSideTable,
        importer_source: SourceId,
        alias_text: &str,
    ) -> Option<FileAliasEntry> {
        let alias_name = self.names.lookup(alias_text)?;
        side_table.file_alias(importer_source, alias_name)
    }

    /// Resolve a bare service-reach authority name against top-level `public` traits
    /// across all loaded modules (mirroring legacy `service_for_name`), returning
    /// `None` if absent or ambiguous.
    pub(crate) fn find_unique_public_top_level_trait(&self, name: &str) -> Option<SymbolId> {
        let name_id = self.names.lookup(name)?;
        let mut found: Option<SymbolId> = None;
        for (slot, record) in self.declarations().enumerate() {
            if record.kind == SideTableSymbolKind::Trait
                && record.name_id == name_id
                && record.is_public()
                && record
                    .parent()
                    .and_then(|parent| self.record(parent))
                    .is_some_and(|parent| parent.kind == SideTableSymbolKind::Module)
            {
                if found.is_some() {
                    return None;
                }
                found = Some(SymbolId::from_zero_based(slot));
            }
        }
        found
    }

    /// Resolves a qualified path `head::member1::member2...`, handling pipe-delimited
    /// file aliases (`|alias|::Member`) as well as nominal type/variant/state paths.
    pub(crate) fn resolve_qualified_path(
        &mut self,
        side_table: &ResolvedSideTable,
        scope: SymbolId,
        source_id: SourceId,
        segments: &[&str],
        final_namespace_mask: u32,
    ) -> QualifiedNameLookup {
        if segments.is_empty() {
            return QualifiedNameLookup::NotFound;
        }
        let raw_head = segments[0];
        // The parser can supply one qualified identifier or a sequence of
        // identifiers. In both forms resolve the file alias in the importer's
        // scope before traversing any of its members.
        if names_file_alias(raw_head)
            && let Some(locator) = semantic_vocabulary::SourceLocator::parse(raw_head)
            && let Some(alias) = locator.alias
        {
            let mut stack = [""; 8];
            let mut length = 0usize;
            let mut overflow = None;
            push_segment(&mut stack, &mut length, &mut overflow, alias);
            for member in locator.components() {
                push_segment(&mut stack, &mut length, &mut overflow, member);
            }
            for &member in &segments[1..] {
                push_segment(&mut stack, &mut length, &mut overflow, member);
            }
            return self.resolve_alias_qualified_path(
                side_table,
                source_id,
                overflow.as_deref().unwrap_or(&stack[..length]),
                final_namespace_mask,
            );
        }
        if segments.len() == 1 {
            let seg = segments[0];
            let hash_low = hash_name_bytes(seg.as_bytes()) as u32;
            return self.resolve_single_segment_hashed(
                side_table,
                scope,
                source_id,
                seg,
                hash_low,
                final_namespace_mask,
            );
        }

        // Multi-segment path: first check if segment 0 is a pipe-delimited file alias.
        if names_file_alias(raw_head)
            && let Some(alias_name) = semantic_vocabulary::SourceLocator::alias_component(raw_head)
        {
            let mut stack = [""; 8];
            let mut len = 0usize;
            let mut overflow: Option<Vec<&str>> = None;
            push_segment(&mut stack, &mut len, &mut overflow, alias_name);
            for &tail in &segments[1..] {
                push_segment(&mut stack, &mut len, &mut overflow, tail);
            }
            let alias_segments = overflow.as_deref().unwrap_or(&stack[..len]);
            return self.resolve_alias_qualified_path(
                side_table,
                source_id,
                alias_segments,
                final_namespace_mask,
            );
        }
        // Source declarations own bare paths such as `cell::Stored` even
        // when a same-named import is visible through `|cell|::Stored`.
        let head_name_id = self.names.lookup(raw_head);
        let lexical_head = if let Some(name_id) = head_name_id {
            self.lexical_candidate_by_id(scope, name_id, NS_TYPE | NS_DOMAIN | NS_CONFORMANCE)
                .or_else(|| self.lexical_candidate_by_id(scope, name_id, NS_VALUE))
        } else {
            None
        }
        .or_else(|| self.resolve_dynamic_builtin_type(raw_head));
        let mut current = if let Some(found) = lexical_head {
            found
        } else if let Some(name_id) = head_name_id
            && side_table.file_alias(source_id, name_id).is_some()
        {
            return self.resolve_alias_qualified_path(
                side_table,
                source_id,
                segments,
                final_namespace_mask,
            );
        } else {
            return QualifiedNameLookup::NotFound;
        };
        let parameter = (segments.len() == 2
            && self.record(current).is_some_and(|record| {
                matches!(
                    record.kind,
                    SideTableSymbolKind::GenericConstParam | SideTableSymbolKind::GenericParam
                )
            }))
        .then_some(current);

        // Follow type alias / const-parameter target if walking into a variant/member
        // (e.g. `SumAlias::Present`, `Implementation::read`).
        for (segment_index, &segment) in segments[1..].iter().enumerate() {
            let is_last = segment_index + 1 == segments.len() - 1;
            let lookup_parent = self.follow_alias_target(current);
            let mask =
                self.member_lookup_namespace_mask(lookup_parent, is_last, final_namespace_mask);
            let resolved_member = self.names.lookup(segment).and_then(|segment_name_id| {
                self.find_direct_member_in_namespace(lookup_parent, segment_name_id, mask)
                    .or_else(|| {
                        self.find_inherited_trait_member(lookup_parent, segment_name_id, mask)
                    })
            });
            let Some(member) = resolved_member else {
                // The Build prelude splits a data declaration and its
                // operations across source units. Only the installed module
                // can supply the missing member of that same prelude owner.
                if segment_index == 0
                    && self.build_prelude_module.is_some()
                    && self.record(current).is_some_and(|owner| {
                        matches!(
                            owner.kind,
                            SideTableSymbolKind::Data | SideTableSymbolKind::TypeAlias
                        ) && owner.parent() == self.build_prelude_module
                    })
                    && let Some(alias) = self.lookup_file_alias(side_table, source_id, raw_head)
                    && let Some(installed) = self.build_namespace_source(alias.alias_name)
                    && self
                        .record(alias.target_scope)
                        .is_some_and(|module| module.source_id() == installed)
                {
                    return self.resolve_alias_qualified_path(
                        side_table,
                        source_id,
                        segments,
                        final_namespace_mask,
                    );
                }
                // Callable-contract and proof predicates (`F::ensures(...)`, `F::requires(...)`,
                // `Proof::holds(...)`) project a contract predicate from a callable/proof binder.
                if is_last
                    && matches!(segment, "ensures" | "requires" | "holds")
                    && self.record(current).is_some_and(|record| {
                        matches!(
                            record.kind,
                            SideTableSymbolKind::GenericConstParam
                                | SideTableSymbolKind::GenericParam
                                | SideTableSymbolKind::Parameter
                                | SideTableSymbolKind::Local
                                | SideTableSymbolKind::Machine
                                | SideTableSymbolKind::State
                                | SideTableSymbolKind::TypeAlias
                                | SideTableSymbolKind::Trait
                                | SideTableSymbolKind::Conformance
                        )
                    })
                {
                    return QualifiedNameLookup::Resolved {
                        symbol: current,
                        call_route: Some(match segment {
                            "requires" => CallRouteKind::Requires,
                            "ensures" => CallRouteKind::Ensures,
                            _ => CallRouteKind::Holds,
                        }),
                        public_only: false,
                    };
                }
                // Carrier-qualified domain names such as `u16::Small` or `f64::Marked` index
                // `Small`/`Marked` in the module's `NS_DOMAIN` namespace; allow resolving them
                // through the carrier prefix when looking up a domain.
                if (final_namespace_mask & NS_DOMAIN) != 0
                    && let Some(owner) = self.record(lookup_parent)
                    && let Some(domain) = self.lexical_domain_for_carrier(
                        scope,
                        segment,
                        self.domain_path_name_id(lookup_parent),
                        (owner.kind != SideTableSymbolKind::Domain)
                            .then_some(segments[segment_index]),
                    )
                {
                    current = domain;
                    continue;
                }
                return QualifiedNameLookup::UnknownMember {
                    parent: lookup_parent,
                };
            };
            current = member;
        }

        QualifiedNameLookup::Resolved {
            symbol: current,
            call_route: parameter.map(CallRouteKind::ParameterMember),
            public_only: false,
        }
    }

    fn member_lookup_namespace_mask(
        &self,
        lookup_parent: SymbolId,
        is_last: bool,
        final_namespace_mask: u32,
    ) -> u32 {
        if !is_last {
            return NS_TYPE | NS_VALUE | NS_CONFORMANCE | NS_DOMAIN;
        }
        if final_namespace_mask == NS_TYPE
            && self.record(lookup_parent).is_some_and(|record| {
                matches!(
                    record.kind,
                    SideTableSymbolKind::Trait | SideTableSymbolKind::Conformance
                )
            })
        {
            NS_TYPE | NS_VALUE
        } else {
            final_namespace_mask
        }
    }

    fn resolve_alias_qualified_path(
        &self,
        side_table: &ResolvedSideTable,
        importer_source: SourceId,
        segments: &[&str],
        final_namespace_mask: u32,
    ) -> QualifiedNameLookup {
        let Some(&alias_name) = segments.first() else {
            return QualifiedNameLookup::NotFound;
        };
        let Some(alias_entry) = self.lookup_file_alias(side_table, importer_source, alias_name)
        else {
            return QualifiedNameLookup::NotFound;
        };
        let mut current = alias_entry.target_scope;
        let require_public = !alias_entry.same_instance;

        if (final_namespace_mask & NS_DOMAIN) != 0 && segments.len() >= 3 {
            let leaf = segments[segments.len() - 1];
            let carrier_segments = &segments[1..segments.len() - 1];
            let carrier_name = if carrier_segments.len() == 1 {
                std::borrow::Cow::Borrowed(carrier_segments[0])
            } else {
                std::borrow::Cow::Owned(carrier_segments.join("::"))
            };
            if let (Some(leaf_name_id), Some(carrier_name_id)) = (
                self.names.lookup(leaf),
                self.names.lookup(carrier_name.as_ref()),
            ) && let Some(domain) = self.find_direct_domain_for_carrier(
                alias_entry.target_scope,
                leaf_name_id,
                carrier_name_id,
                None,
            ) {
                if require_public && !self.record(domain).is_some_and(|record| record.is_public()) {
                    return QualifiedNameLookup::NotFound;
                }
                return QualifiedNameLookup::Resolved {
                    symbol: domain,
                    call_route: None,
                    public_only: require_public,
                };
            }
        }

        for (segment_index, &segment) in segments[1..].iter().enumerate() {
            let is_last = segment_index + 1 == segments.len() - 1;
            let lookup_parent = self.follow_alias_target(current);
            let mask =
                self.member_lookup_namespace_mask(lookup_parent, is_last, final_namespace_mask);
            let Some(segment_name_id) = self.names.lookup(segment) else {
                return QualifiedNameLookup::UnknownMember {
                    parent: lookup_parent,
                };
            };
            let resolved_member = self
                .find_direct_member_in_namespace(lookup_parent, segment_name_id, mask)
                .or_else(|| self.find_inherited_trait_member(lookup_parent, segment_name_id, mask))
                .or_else(|| {
                    // Carrier-qualified domain names declared in the imported module
                    // (e.g. `|extent|::Extent::Granted`, `|numeric_policy|::i32::Wrapping`)
                    // are indexed directly in the module's `NS_DOMAIN` namespace.
                    if segment_index > 0 && (final_namespace_mask & NS_DOMAIN) != 0 {
                        let owner = self.record(lookup_parent)?;
                        let carrier_name_id = self.domain_path_name_id(lookup_parent);
                        let raw_carrier_name_id = (owner.kind != SideTableSymbolKind::Domain)
                            .then(|| self.names.lookup(segments[segment_index]))
                            .flatten();
                        let domain_sym = self.find_direct_domain_for_carrier(
                            alias_entry.target_scope,
                            segment_name_id,
                            carrier_name_id,
                            raw_carrier_name_id,
                        )?;
                        if require_public
                            && !self
                                .record(domain_sym)
                                .is_some_and(|record| record.is_public())
                        {
                            return None;
                        }
                        Some(domain_sym)
                    } else {
                        None
                    }
                });
            let Some(member) = resolved_member else {
                return QualifiedNameLookup::UnknownMember {
                    parent: lookup_parent,
                };
            };
            if segment_index == 0
                && require_public
                && !self.record(member).is_some_and(|record| record.is_public())
            {
                return QualifiedNameLookup::NotFound;
            }
            current = member;
        }

        QualifiedNameLookup::Resolved {
            symbol: current,
            call_route: None,
            public_only: require_public,
        }
    }

    pub(crate) fn record_trait_parent(&mut self, trait_symbol: SymbolId, parent_symbol: SymbolId) {
        if trait_symbol == parent_symbol {
            return;
        }
        let edge = (trait_symbol, parent_symbol);
        if !self.local.trait_parents.contains(&edge) {
            self.local.trait_parents.push(edge);
        }
    }

    fn find_inherited_trait_member(
        &self,
        lookup_parent: SymbolId,
        segment_name_id: u32,
        mask: u32,
    ) -> Option<SymbolId> {
        let parent_record = self.record(lookup_parent)?;
        if !matches!(
            parent_record.kind,
            SideTableSymbolKind::Conformance | SideTableSymbolKind::Trait
        ) {
            return None;
        }
        let mut queue = [SymbolId::ROOT; 32];
        let mut visited = [SymbolId::ROOT; 32];
        let mut head = 0usize;
        let mut tail = 0usize;
        let mut visited_count = 0usize;
        fn enqueue_parent(
            queue: &mut [SymbolId; 32],
            visited: &mut [SymbolId; 32],
            tail: &mut usize,
            visited_count: &mut usize,
            root_parent: SymbolId,
            candidate: SymbolId,
        ) {
            if candidate == root_parent
                || *tail >= queue.len()
                || visited[..*visited_count].contains(&candidate)
            {
                return;
            }
            visited[*visited_count] = candidate;
            *visited_count += 1;
            queue[*tail] = candidate;
            *tail += 1;
        }
        if let Some(target) = parent_record.alias_target_symbol() {
            enqueue_parent(
                &mut queue,
                &mut visited,
                &mut tail,
                &mut visited_count,
                lookup_parent,
                self.follow_alias_target(target),
            );
        }
        let installed_trait_parents = self
            .installed
            .as_ref()
            .map_or(&[][..], |prefix| prefix.trait_parents.as_slice());
        if parent_record.kind == SideTableSymbolKind::Trait {
            for &(child_trait, parent_trait) in installed_trait_parents
                .iter()
                .chain(&self.local.trait_parents)
            {
                if child_trait == lookup_parent {
                    enqueue_parent(
                        &mut queue,
                        &mut visited,
                        &mut tail,
                        &mut visited_count,
                        lookup_parent,
                        self.follow_alias_target(parent_trait),
                    );
                }
            }
        }
        while head < tail {
            let trait_target = queue[head];
            head += 1;
            if let Some(found) =
                self.find_direct_child_in_namespace(trait_target, segment_name_id, mask)
            {
                return Some(found);
            }
            if let Some(record) = self.record(trait_target)
                && record.kind == SideTableSymbolKind::Trait
            {
                if let Some(next_target) = record.alias_target_symbol() {
                    enqueue_parent(
                        &mut queue,
                        &mut visited,
                        &mut tail,
                        &mut visited_count,
                        lookup_parent,
                        self.follow_alias_target(next_target),
                    );
                }
                for &(child_trait, parent_trait) in installed_trait_parents
                    .iter()
                    .chain(&self.local.trait_parents)
                {
                    if child_trait == trait_target {
                        enqueue_parent(
                            &mut queue,
                            &mut visited,
                            &mut tail,
                            &mut visited_count,
                            lookup_parent,
                            self.follow_alias_target(parent_trait),
                        );
                    }
                }
            }
        }
        None
    }

    pub(crate) fn follow_alias_target(&self, mut symbol: SymbolId) -> SymbolId {
        let mut steps = 0usize;
        while steps < 16 {
            steps += 1;
            let Some(record) = self.record(symbol) else {
                break;
            };
            if matches!(
                record.kind,
                SideTableSymbolKind::TypeAlias | SideTableSymbolKind::GenericConstParam
            ) && let Some(target) = record.alias_target_symbol()
            {
                symbol = target;
                continue;
            }
            break;
        }
        symbol
    }

    #[inline]
    pub(crate) fn resolve_single_segment_hashed(
        &mut self,
        side_table: &ResolvedSideTable,
        scope: SymbolId,
        source_id: SourceId,
        segment: &str,
        hash_low: u32,
        final_namespace_mask: u32,
    ) -> QualifiedNameLookup {
        if let Some(name_id) = self.names.lookup_hashed(segment.as_bytes(), hash_low) {
            if let Some(symbol) = self.lexical_candidate_by_id(scope, name_id, final_namespace_mask)
            {
                if self.transient_active
                    && self.record(symbol).is_some_and(|record| {
                        record.kind.is_runtime_binding() && !record.has_overload_group()
                    })
                    && is_single_component(segment)
                {
                    self.last_runtime = Some(RuntimeLookup {
                        scope,
                        name_id,
                        namespace: final_namespace_mask,
                        symbol,
                    });
                }
                return QualifiedNameLookup::Resolved {
                    symbol,
                    call_route: None,
                    public_only: false,
                };
            }
            if (final_namespace_mask & NS_TYPE) != 0
                && let Some(symbol) = self.resolve_dynamic_builtin_type(segment)
            {
                return QualifiedNameLookup::Resolved {
                    symbol,
                    call_route: None,
                    public_only: false,
                };
            }
            if let Some(alias_entry) = side_table.file_alias(source_id, name_id) {
                return QualifiedNameLookup::Resolved {
                    symbol: alias_entry.target_scope,
                    call_route: None,
                    public_only: !alias_entry.same_instance,
                };
            }
            return QualifiedNameLookup::NotFound;
        }
        if (final_namespace_mask & NS_TYPE) != 0
            && let Some(symbol) = self.resolve_dynamic_builtin_type(segment)
        {
            return QualifiedNameLookup::Resolved {
                symbol,
                call_route: None,
                public_only: false,
            };
        }
        QualifiedNameLookup::NotFound
    }

    #[inline]
    pub(crate) fn resolve_path_str(
        &mut self,
        side_table: &ResolvedSideTable,
        scope: SymbolId,
        source_id: SourceId,
        text: &str,
        final_namespace_mask: u32,
    ) -> QualifiedNameLookup {
        let bytes = text.as_bytes();
        if bytes.is_empty() {
            return QualifiedNameLookup::NotFound;
        }
        let (hash_low, has_sep) = hash_and_check_sep(bytes);
        if !has_sep {
            return self.resolve_single_segment_hashed(
                side_table,
                scope,
                source_id,
                text,
                hash_low,
                final_namespace_mask,
            );
        }
        with_str_path_segments(text, |segments| {
            self.resolve_qualified_path(
                side_table,
                scope,
                source_id,
                segments,
                final_namespace_mask,
            )
        })
    }

    fn enclosing_declaration(&self, mut scope: SymbolId) -> Option<ItemHandle> {
        for _ in 0..(self.declaration_count() + self.transient_records.len()) {
            let row = self.record(scope)?;
            if matches!(
                row.kind,
                SideTableSymbolKind::Machine
                    | SideTableSymbolKind::Trait
                    | SideTableSymbolKind::Data
                    | SideTableSymbolKind::TypeAlias
            ) {
                return self.item_handle(scope);
            }
            scope = row.parent()?;
        }
        None
    }

    pub(in crate::side_table) fn missing_type(
        &self,
        side_table: &mut ResolvedSideTable,
        scope: SymbolId,
        reference: syntax_trees::types::TypeReferenceHandle,
        span: SourceSpan,
        related_symbol: Option<SymbolId>,
    ) {
        side_table.record_refusal(ResolveRefusal {
            kind: ResolveRefusalKind::UndeclaredType,
            span,
            existing_symbol: None,
            related_symbol,
            type_lookup: self.enclosing_declaration(scope).map(|declaration| {
                TypeLookup::Reference {
                    reference,
                    declaration,
                }
            }),
        });
    }

    pub(crate) fn record_refusal(
        side_table: &mut ResolvedSideTable,
        kind: ResolveRefusalKind,
        span: SourceSpan,
        existing_symbol: Option<SymbolId>,
        related_symbol: Option<SymbolId>,
    ) {
        side_table.record_refusal(ResolveRefusal {
            kind,
            span,
            existing_symbol,
            related_symbol,
            type_lookup: None,
        });
    }
}
