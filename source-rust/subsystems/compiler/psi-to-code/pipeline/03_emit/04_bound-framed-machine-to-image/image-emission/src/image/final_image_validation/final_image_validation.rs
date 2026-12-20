// We verify that a finished `EmittedImageOutput` faithfully realizes its
// `ObjectArtifact` and `PreparedParts` before publishing it. Validation runs
// top-down in one pass:
// 1. Format-specific loader/fixup/import-binding checks (Mach-O today).
// 2. Import and relocation counts, `.text`/`.data` base addresses and lengths,
//    placed region inventories (zero unclassified gaps), and entry-shim effects.
// 3. Exact 1-to-1 binding of every root function, private callback entry,
//    private helper, and entry shim to a `CompilerFunction` executable region
//    via `CompilerRegionIndex`.
// 4. Byte-level relocation envelopes for `.text` and `.data` (accounting for
//    Mach-O's appended 8-byte import pointer slots in `.data`).
// 5. Target-address decoding across every composed namespace (`namespaces`) for
//    code descriptors, native code layouts, byte-literal pools, and callback
//    registrar relocations (x86-64 `rel32` and AArch64 `ADRP`+`ADD`).
//
// Scope boundary: we only validate ordinary executable roots (enforced via
// `require_ordinary_image_root`). PE `.pdata`/`.xdata` unwind validation lives
// in `crate::unwind_check`, and shared-component entry checks live in
// `crate::object::component_shared_image`.

use diagnostics::Diagnostic;
use image::{
    EmittedImageOutput, FinalExecutableRegionOrigin, validate_final_text_relocation_envelope,
};

use crate::ObjectArtifact;
use crate::entries::hosted_unit_entry::validate_unit_shim;
use crate::entries::hosted_unit_entry::{EntrySurface, PreparedParts};
use crate::function_fragments::code_descriptors::validate_image_data_relocations;
use crate::object::private_object_composition::ObjectNamespace;
use crate::object::private_object_composition::namespaces;
use crate::object::private_object_composition::remap;

mod code_descriptors;

pub(crate) mod native_code_layouts;

pub(crate) fn validate_terminal_image(
    artifact: &ObjectArtifact,
    prepared: &PreparedParts<'_>,
    output: &EmittedImageOutput,
) -> Result<(), Diagnostic> {
    super::require_ordinary_image_root(artifact)?;
    let PreparedParts {
        object,
        relocations,
        text_bytes,
        entry_shim,
    } = *prepared;
    let expected_imports = object
        .layout
        .symbols
        .iter()
        .filter(|(_, symbol)| symbol.kind == native_object::SymbolKind::Import)
        .count();
    if artifact.target().object_format == target::ObjectFormat::MachO {
        image_macho::validate_macho_loader_mapping(
            &output.bytes,
            output.final_image_layout,
            &output.final_text_bytes,
            &output.final_data_bytes,
            output.bss_bytes,
            artifact.target(),
            super::image_output::macho_stack_size(artifact)?,
        )?;
        image_macho::validate_macho_object_fixups(
            object,
            relocations,
            text_bytes.len(),
            artifact.data_bytes().len(),
            output,
        )?;
        image_macho::validate_macho_import_binding_pairing(
            &output.final_text_bytes,
            &output.executable_regions,
            &output.data_regions,
            artifact.target(),
        )?;
    }
    if output.final_image_imports != expected_imports {
        return Err(Diagnostic::error(
            "terminal-Psi image import count drifted from its exact object plan",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    if output.final_image_relocations != relocations.record_count() {
        return Err(Diagnostic::error(format!(
            "terminal-Psi image retained {} relocation(s), expected {}",
            output.final_image_relocations,
            relocations.record_count()
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    if output.final_image_layout.text_address != output.executable_regions.text_address
        || output.final_text_bytes.len() != output.executable_regions.text_byte_count
        || output.final_image_layout.text_address == 0
        || output.final_image_layout.data_address != output.data_regions.data_address
        || output.final_data_bytes.len() != output.data_regions.data_byte_count
    {
        return Err(Diagnostic::error(
            "terminal-Psi image section layout does not match its exact placed inventories",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    image::validate_placed_executable_region_inventory(
        &output.executable_regions,
        &output.final_text_bytes,
    )?;
    image::validate_placed_data_region_inventory(&output.data_regions, &output.final_data_bytes)?;
    crate::image::entry_effects::validate(artifact, output, entry_shim)?;
    if !output.final_data_bytes.is_empty() {
        let text_end = output
            .final_image_layout
            .text_address
            .checked_add(output.final_text_bytes.len() as u64)
            .ok_or_else(|| {
                Diagnostic::error("terminal-Psi final text placement overflows").with_refusal_kind(
                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                )
            })?;
        if output.final_image_layout.data_address < text_end
            || !output.final_image_layout.data_address.is_multiple_of(8)
        {
            return Err(Diagnostic::error(
                "terminal-Psi initialized data has an invalid final placement",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
    }
    if let Some(gap) = output.executable_regions.unclassified_gaps.first() {
        return Err(Diagnostic::error(format!(
            "terminal-Psi executable inventory left {} unclassified byte(s) at .text offset {}",
            gap.byte_count, gap.section_offset
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    if let Some(gap) = output.data_regions.unclassified_gaps.first() {
        return Err(Diagnostic::error(format!(
            "terminal-Psi data inventory left {} unclassified byte(s) at .data offset {}",
            gap.byte_count, gap.section_offset
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    let compiler_regions =
        CompilerRegionIndex::new(&output.executable_regions.regions, placed_region_fields);
    let mut activation_regions = 0;
    for namespace in namespaces(artifact) {
        let publication = namespace.artifact.publication();
        if !publication.fixed_activations().is_empty() {
            let invalid = || {
                Diagnostic::error("fixed activation code differs from its issued object range")
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
            };
            let issued = namespace.artifact.emission_input.sections();
            let start = publication.object().text_section.bytes().len();
            let (handle, symbol) = issued
                .object
                .layout
                .symbols
                .iter()
                .find(|(_, symbol)| symbol.name == "omega_fixed_activation_code")
                .ok_or_else(invalid)?;
            let linked = namespace.symbol(handle).map_err(|_| invalid())?;
            let offset = namespace.text_offset(start)?;
            let end = start.checked_add(symbol.size).ok_or_else(invalid)?;
            if symbol.offset != start
                || symbol.size == 0
                || symbol.kind != native_object::SymbolKind::Function
                || symbol.section
                    != native_object::SymbolSection::Section(native_object::SectionKind::Text)
                || !object.layout.symbols.is_valid(linked)
                || compiler_regions.count_matching(
                    native_object::object_symbol_name(object, linked),
                    offset,
                    symbol.size,
                    placed_region_fields,
                ) != 1
                || issued.text_bytes.get(start..end).ok_or_else(invalid)?
                    != output
                        .final_text_bytes
                        .get(offset..namespace.text_offset(end)?)
                        .ok_or_else(invalid)?
            {
                return Err(invalid());
            }
            activation_regions += 1;
        }
    }
    let expected_region_count = artifact.functions.len()
        + activation_regions
        + artifact
            .private_functions
            .iter()
            .map(|private| {
                private.body.functions.len() + usize::from(private.entry_bridge.is_some())
            })
            .sum::<usize>()
        + usize::from(entry_shim.is_some());
    if compiler_regions.len() != expected_region_count {
        return Err(Diagnostic::error(format!(
            "terminal-Psi image retained {} compiler function region(s), expected {}",
            compiler_regions.len(),
            expected_region_count
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    for function in &artifact.functions {
        let symbol = native_object::object_symbol_name(object, function.symbol);
        let matching = compiler_regions.count_matching(
            symbol,
            function.text_offset,
            function.byte_count,
            placed_region_fields,
        );
        if matching != 1 {
            return Err(Diagnostic::error(format!(
                "terminal-Psi function {} must bind exactly one final executable region; found {matching}",
                function.machine
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
    }
    for private in &artifact.private_functions {
        let function = &private.function;
        let Some((symbol_handle, symbol_plan)) =
            native_object::object_function_symbol(object, private.identity)
        else {
            return Err(Diagnostic::error(
                "compiler-private callback function has no exact object identity binding",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        };
        if symbol_handle != function.symbol
            || symbol_plan.offset != function.text_offset
            || symbol_plan.size != function.byte_count
        {
            return Err(Diagnostic::error(
                "compiler-private callback function identity changed its exact object span",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
        let matching = compiler_regions.count_matching(
            &symbol_plan.name,
            function.text_offset,
            function.byte_count,
            placed_region_fields,
        );
        if matching != 1 {
            return Err(Diagnostic::error(format!(
                "compiler-private callback function must bind exactly one final executable region; found {matching}"
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
        for helper in
            private.body.functions.iter().filter(|helper| {
                helper.machine != private.body.entry || private.entry_bridge.is_some()
            })
        {
            let symbol = remap(&private.symbol_bindings, helper.symbol).map_err(|error| {
                Diagnostic::error(error.to_string()).with_refusal_kind(
                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                )
            })?;
            let name = native_object::object_symbol_name(object, symbol);
            let offset = private
                .text_offset
                .checked_add(helper.text_offset)
                .ok_or_else(|| {
                    Diagnostic::error("private helper text offset overflows").with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
                })?;
            if compiler_regions.count_matching(
                name,
                offset,
                helper.byte_count,
                placed_region_fields,
            ) != 1
            {
                return Err(Diagnostic::error(
                    "private helper has no exact final executable region",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
            }
        }
    }
    if let Some(shim) = entry_shim {
        match shim.surface {
            EntrySurface::Physical => {
                let (symbol, offset) = shim.symbol_offset();
                crate::entries::physical_entry::validate_image(
                    artifact,
                    object,
                    text_bytes,
                    relocations,
                    symbol,
                    offset,
                    output,
                )?;
            }
            EntrySurface::DarwinReceiver
            | EntrySurface::LinuxArguments
            | EntrySurface::LinuxReceiver
            | EntrySurface::LinuxArm64Receiver
            | EntrySurface::WindowsReceiver => {
                crate::entries::hosted_receiver::validate_image(
                    artifact,
                    object,
                    text_bytes,
                    relocations,
                    shim,
                    output,
                )?;
            }
            EntrySurface::ProvisionedUnit
            | EntrySurface::DarwinUnit
            | EntrySurface::DarwinX86_64Unit
            | EntrySurface::WindowsUnit
            | EntrySurface::WindowsArm64Unit
            | EntrySurface::LinuxUnit
            | EntrySurface::LinuxArm64Unit => {
                validate_unit_shim(shim, artifact, object, text_bytes, relocations, output)?
            }
        }
    }
    validate_final_text_relocation_envelope(text_bytes, &output.final_text_bytes, relocations)?;
    if output.data_bytes != output.final_data_bytes.len() {
        return Err(Diagnostic::error(
            "terminal-Psi image initialized-data count does not match its exact final bytes",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    let encoded_final_data =
        encoded_final_data_with_image_import_slots(artifact, object, relocations)?;
    output.validate_final_initialized_data_relocation_envelope(&encoded_final_data, relocations)?;
    validate_image_data_relocations(artifact, object, relocations).map_err(|error| {
        Diagnostic::error(error.to_string())
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
    })?;
    for namespace in namespaces(artifact) {
        code_descriptors::validate_targets(&namespace, output)?;
        native_code_layouts::validate_targets(&namespace, output)?;
        validate_byte_literal_address_targets(&namespace, output)?;
    }
    validate_callback_relocation_targets(artifact, object, relocations, output)?;
    Ok(())
}

fn validate_byte_literal_address_targets(
    namespace: &ObjectNamespace<'_>,
    output: &EmittedImageOutput,
) -> Result<(), Diagnostic> {
    let artifact = namespace.artifact;
    let Some(pool) = artifact.byte_literal_pool() else {
        return Ok(());
    };
    let pool_end = pool
        .text_offset
        .checked_add(pool.byte_count)
        .ok_or_else(|| {
            Diagnostic::error("literal pool range overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
    let ns_pool_start = namespace.text_offset(pool.text_offset)?;
    let ns_pool_end = namespace.text_offset(pool_end)?;
    let final_pool = output
        .final_text_bytes
        .get(ns_pool_start..ns_pool_end)
        .ok_or_else(|| {
            Diagnostic::error("final byte-literal pool is truncated")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
    if artifact.text_bytes().get(pool.text_offset..pool_end) != Some(final_pool) {
        return Err(
            Diagnostic::error("final byte-literal pool differs from its object octets")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed),
        );
    }
    if pool.addresses.is_empty() {
        return Ok(());
    }
    let pool_base_address = output
        .executable_regions
        .text_address
        .checked_add(ns_pool_start as u64)
        .ok_or_else(|| {
            Diagnostic::error("byte-literal target address overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
    let to_offset = |offset: u64| {
        usize::try_from(offset)
            .ok()
            .and_then(|offset| offset.checked_add(namespace.text_offset))
            .ok_or_else(|| {
                Diagnostic::error("byte-literal address field offset overflows").with_refusal_kind(
                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                )
            })
    };
    for address in &pool.addresses {
        let expected_target = pool_base_address
            .checked_add(address.pool_offset as u64)
            .ok_or_else(|| {
                Diagnostic::error("byte-literal target address overflows").with_refusal_kind(
                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                )
            })?;
        let actual_target = match address.fields {
            machine_code::ImageAddressFields::X86_64Relative32 { patch_offset } => {
                decode_x86_relative_target(output, to_offset(patch_offset)?)?
            }
            machine_code::ImageAddressFields::Aarch64PageAddress {
                page_patch_offset,
                page_offset_patch_offset,
            } => decode_aarch64_page_target(
                output,
                to_offset(page_patch_offset)?,
                to_offset(page_offset_patch_offset)?,
            )?,
        };
        if actual_target != expected_target {
            return Err(Diagnostic::error(
                "final byte-literal address does not resolve to its pool octets",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
    }
    Ok(())
}

fn placed_region_fields(
    region: &image::PlacedExecutableRegion,
) -> (FinalExecutableRegionOrigin, usize, usize, &str) {
    (
        region.origin,
        region.section_offset,
        region.byte_count,
        region.symbol.as_str(),
    )
}

// Zero-allocation fast path when placed regions arrive sorted by
// `(section_offset, byte_count, symbol)` (the common case from image writers).
// Falls back to a sorted pointer index of `CompilerFunction` rows otherwise so
// per-function lookup stays O(log N) instead of O(N * M).
enum CompilerRegionIndex<'a, R> {
    DirectSorted {
        regions: &'a [R],
        compiler_count: usize, // Count of `CompilerFunction` rows inside `regions`.
    },
    Sorted(Vec<&'a R>), // Filtered to `CompilerFunction` rows only, sorted by key.
}

impl<'a, R> CompilerRegionIndex<'a, R> {
    fn new(
        regions: &'a [R],
        fields: fn(&R) -> (FinalExecutableRegionOrigin, usize, usize, &str),
    ) -> Self {
        let mut sorted = true;
        let mut compiler_count = 0usize;
        let mut prev: Option<(usize, usize, &str)> = None;
        for row in regions {
            let (origin, offset, byte_count, symbol) = fields(row);
            if origin == FinalExecutableRegionOrigin::CompilerFunction {
                compiler_count += 1;
            }
            let current = (offset, byte_count, symbol);
            if let Some(previous) = prev
                && current < previous
            {
                sorted = false;
            }
            prev = Some(current);
        }
        if sorted {
            return Self::DirectSorted {
                regions,
                compiler_count,
            };
        }
        let mut indexed: Vec<&'a R> = Vec::with_capacity(compiler_count);
        for row in regions {
            if fields(row).0 == FinalExecutableRegionOrigin::CompilerFunction {
                indexed.push(row);
            }
        }
        indexed.sort_unstable_by(|left, right| {
            let (_, loff, lbytes, lsym) = fields(left);
            let (_, roff, rbytes, rsym) = fields(right);
            (loff, lbytes, lsym).cmp(&(roff, rbytes, rsym))
        });
        Self::Sorted(indexed)
    }

    fn len(&self) -> usize {
        match self {
            Self::DirectSorted { compiler_count, .. } => *compiler_count,
            Self::Sorted(rows) => rows.len(),
        }
    }

    fn count_matching(
        &self,
        symbol: &str,
        section_offset: usize,
        byte_count: usize,
        fields: fn(&R) -> (FinalExecutableRegionOrigin, usize, usize, &str),
    ) -> usize {
        let target = (section_offset, byte_count, symbol);
        match self {
            Self::DirectSorted { regions, .. } => {
                let start = regions.partition_point(|row| {
                    let (_, off, bytes, name) = fields(row);
                    (off, bytes, name) < target
                });
                regions[start..]
                    .iter()
                    .take_while(|row| {
                        let (_, off, bytes, name) = fields(row);
                        (off, bytes, name) == target
                    })
                    .filter(|row| fields(row).0 == FinalExecutableRegionOrigin::CompilerFunction)
                    .count()
            }
            Self::Sorted(rows) => {
                let start = rows.partition_point(|row| {
                    let (_, off, bytes, name) = fields(row);
                    (off, bytes, name) < target
                });
                rows[start..]
                    .iter()
                    .take_while(|row| {
                        let (_, off, bytes, name) = fields(row);
                        (off, bytes, name) == target
                    })
                    .count()
            }
        }
    }
}

// On Mach-O, the image writer appends one 8-byte zero-initialized pointer slot
// (8-byte aligned after `.data`) for each distinct referenced import symbol so
// dyld can bind it at load time. We reconstruct that expected `.data` buffer
// here so the initialized-data relocation envelope matches the emitted bytes.
fn encoded_final_data_with_image_import_slots<'a>(
    artifact: &'a ObjectArtifact,
    object: &native_object::ObjectPlan,
    relocations: &native_object::RelocationPlan,
) -> Result<std::borrow::Cow<'a, [u8]>, Diagnostic> {
    let base_data = artifact.data_bytes();
    if artifact.target().object_format != target::ObjectFormat::MachO {
        return Ok(std::borrow::Cow::Borrowed(base_data));
    }

    let symbols = &object.layout.symbols;
    let max_import_slot = symbols
        .iter()
        .filter(|(_, symbol)| symbol.kind == native_object::SymbolKind::Import)
        .map(|(handle, _)| handle.arena_index() as usize)
        .max();
    let Some(max_slot) = max_import_slot else {
        return Ok(std::borrow::Cow::Borrowed(base_data));
    };
    // Track distinct referenced import handles with a single inline u64 bitset
    // when all arena indices fit in 0..64, spilling to a Vec only for larger tables.
    let mut import_inline = 0u64;
    let mut import_words = if max_slot >= u64::BITS as usize {
        vec![0u64; (max_slot >> 6) + 1]
    } else {
        Vec::new()
    };
    let mut referenced_import_count = 0usize;
    for (_, relocation) in relocations.records() {
        let handle = relocation.symbol_handle;
        let slot = handle.arena_index() as usize;
        if slot <= max_slot {
            let already_seen = if import_words.is_empty() {
                import_inline & (1u64 << slot) != 0
            } else {
                import_words[slot >> 6] & (1u64 << (slot & 63)) != 0
            };
            if !already_seen
                && symbols.is_valid(handle)
                && symbols.get(handle).kind == native_object::SymbolKind::Import
            {
                if import_words.is_empty() {
                    import_inline |= 1u64 << slot;
                } else {
                    import_words[slot >> 6] |= 1u64 << (slot & 63);
                }
                referenced_import_count += 1;
            }
        }
    }
    if referenced_import_count == 0 {
        return Ok(std::borrow::Cow::Borrowed(base_data));
    }
    let aligned = base_data
        .len()
        .checked_add(7)
        .map(|length| length & !7)
        .ok_or_else(|| {
            Diagnostic::error("Mach-O import-pointer alignment overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
    let extra_bytes = referenced_import_count.checked_mul(8).ok_or_else(|| {
        Diagnostic::error("Mach-O import-pointer data size overflows")
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
    })?;
    let end = aligned.checked_add(extra_bytes).ok_or_else(|| {
        Diagnostic::error("Mach-O import-pointer data size overflows")
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
    })?;
    let mut encoded = Vec::with_capacity(end);
    encoded.extend_from_slice(base_data);
    encoded.resize(end, 0);
    Ok(std::borrow::Cow::Owned(encoded))
}

fn validate_callback_relocation_targets(
    artifact: &ObjectArtifact,
    object: &native_object::ObjectPlan,
    relocations: &native_object::RelocationPlan,
    output: &EmittedImageOutput,
) -> Result<(), Diagnostic> {
    for namespace in namespaces(artifact) {
        for call in &namespace.artifact.foreign_calls {
            if call.callback_addresses.is_empty() {
                continue;
            }
            let function = namespace
                .artifact
                .function_on_machine(call.machine)
                .ok_or_else(|| {
                    Diagnostic::error(
                        "callback registrar call has no exact semantic function in the final image",
                    )
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
                })?;
            let operation = match call.owner {
                target_vocabulary::CallSiteOwner::Operation(operation) => operation,
                target_vocabulary::CallSiteOwner::InvokeNoNormal(_)
                | target_vocabulary::CallSiteOwner::Installation { .. }
                | target_vocabulary::CallSiteOwner::CleanupAction { .. }
                | target_vocabulary::CallSiteOwner::ExternalCompletion(_) => {
                    return Err(Diagnostic::error(
                        "callback address relocation is not owned by a semantic registrar operation",
                    )
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ));
                }
            };
            let relocation_text_offset = |relative: usize| -> Result<usize, Diagnostic> {
                if relative
                    .checked_add(4)
                    .is_none_or(|end| end > function.byte_count)
                {
                    return Err(Diagnostic::error(
                        "callback relocation field escapes its registrar function",
                    )
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ));
                }
                namespace.text_offset(function.text_offset.checked_add(relative).ok_or_else(
                    || {
                        Diagnostic::error("callback relocation function offset overflows")
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                            )
                    },
                )?)
            };
            let expected_origin = native_object::RelocationOrigin::SemanticOperation {
                function_symbol_handle: namespace.symbol(function.symbol).map_err(|error| {
                    Diagnostic::error(error.to_string()).with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
                })?,
                operation_identity: operation.get(),
            };
            for callback in &call.callback_addresses {
                let (callback_symbol, callback_symbol_plan) =
                    native_object::object_function_symbol(
                        object,
                        callback.target.callback_function,
                    )
                    .ok_or_else(|| {
                        Diagnostic::error(
                            "callback address relocation lost its compiler-private function symbol",
                        )
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        )
                    })?;
                let (expected_buf, expected_len) = match callback.encoding {
                    machine_code::CallbackAddressEncoding::X86_64Relative32 {
                        relocation_offset,
                    } => (
                        [
                            (
                                relocation_text_offset(relocation_offset)?,
                                native_object::RelocationKind::X86_64Relative32,
                            ),
                            (0, native_object::RelocationKind::X86_64Relative32),
                        ],
                        1usize,
                    ),
                    machine_code::CallbackAddressEncoding::Aarch64PageAddress {
                        page_relocation_offset,
                        page_offset_relocation_offset,
                    } => (
                        [
                            (
                                relocation_text_offset(page_relocation_offset)?,
                                native_object::RelocationKind::Aarch64Page21,
                            ),
                            (
                                relocation_text_offset(page_offset_relocation_offset)?,
                                native_object::RelocationKind::Aarch64PageOffset12,
                            ),
                        ],
                        2usize,
                    ),
                };
                let expected = &expected_buf[..expected_len];
                let mut total_private = 0usize;
                let mut match_counts = [0usize; 2];
                for (_, relocation) in relocations.records() {
                    if relocation.symbol_handle != callback_symbol
                        || relocation.origin != expected_origin
                    {
                        continue;
                    }
                    total_private += 1;
                    if relocation.section == native_object::SectionKind::Text
                        && relocation.byte_width == 4
                        && relocation.addend == 0
                    {
                        for (index, &(offset, kind)) in expected.iter().enumerate() {
                            if relocation.offset == offset && relocation.kind == kind {
                                match_counts[index] += 1;
                            }
                        }
                    }
                }
                if total_private != expected_len
                    || match_counts[..expected_len].iter().any(|&count| count != 1)
                {
                    return Err(Diagnostic::error(
                        "callback address relocation set does not exactly target its private function",
                    ).with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
                }
                let expected_target = output
                    .executable_regions
                    .text_address
                    .checked_add(callback_symbol_plan.offset as u64)
                    .ok_or_else(|| {
                        Diagnostic::error("callback private function address overflows")
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                            )
                    })?;
                let actual_target = match callback.encoding {
                    machine_code::CallbackAddressEncoding::X86_64Relative32 { .. } => {
                        decode_x86_relative_target(output, expected_buf[0].0)?
                    }
                    machine_code::CallbackAddressEncoding::Aarch64PageAddress { .. } => {
                        decode_aarch64_page_target(output, expected_buf[0].0, expected_buf[1].0)?
                    }
                };
                if actual_target != expected_target {
                    return Err(Diagnostic::error(
                        "final callback address does not resolve to its exact private function",
                    )
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ));
                }
            }
        }
    }
    Ok(())
}

// x86-64 RIP-relative 32-bit displacements are measured from the end of the
// 4-byte field (`relocation_offset + 4`), not its start.
fn decode_x86_relative_target(
    output: &EmittedImageOutput,
    relocation_offset: usize,
) -> Result<u64, Diagnostic> {
    let displacement = output
        .final_text_bytes
        .get(relocation_offset..relocation_offset.saturating_add(4))
        .and_then(|bytes| <[u8; 4]>::try_from(bytes).ok())
        .map(i32::from_le_bytes)
        .ok_or_else(|| {
            Diagnostic::error("final callback rel32 field is truncated")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
    output
        .executable_regions
        .text_address
        .checked_add(relocation_offset as u64)
        .and_then(|address| address.checked_add(4))
        .and_then(|instruction_end| instruction_end.checked_add_signed(i64::from(displacement)))
        .ok_or_else(|| {
            Diagnostic::error("final callback rel32 target overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })
}

// Decode an AArch64 `ADRP` + `ADD (imm12)` pair back to its target virtual
// address. `ADRP` encodes a signed 21-bit 4 KiB page delta split across
// `immhi` (bits 23..5) and `immlo` (bits 30..29), anchored to the instruction's
// own 4 KiB page (`pc & !0xfff`). `ADD` supplies the unsigned 12-bit page
// offset in bits 21..10.
fn decode_aarch64_page_target(
    output: &EmittedImageOutput,
    page_relocation_offset: usize,
    page_offset_relocation_offset: usize,
) -> Result<u64, Diagnostic> {
    let read_word = |offset: usize| {
        output
            .final_text_bytes
            .get(offset..offset.saturating_add(4))
            .and_then(|bytes| <[u8; 4]>::try_from(bytes).ok())
            .map(u32::from_le_bytes)
            .ok_or_else(|| {
                Diagnostic::error("final callback AArch64 address field is truncated")
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
            })
    };
    let adrp = read_word(page_relocation_offset)?;
    let add = read_word(page_offset_relocation_offset)?;
    let immediate = (((adrp >> 5) & 0x7ffff) << 2) | ((adrp >> 29) & 0b11);
    let signed_pages = i64::from((immediate << 11) as i32 >> 11);
    let instruction_page = output
        .executable_regions
        .text_address
        .checked_add(page_relocation_offset as u64)
        .map(|address| address & !0xfff)
        .ok_or_else(|| {
            Diagnostic::error("final callback ADRP address overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
    let page_target = instruction_page
        .checked_add_signed(signed_pages.checked_mul(4096).ok_or_else(|| {
            Diagnostic::error("final callback ADRP page delta overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?)
        .ok_or_else(|| {
            Diagnostic::error("final callback ADRP target overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
    let page_offset = u64::from((add >> 10) & 0xfff);
    page_target.checked_add(page_offset).ok_or_else(|| {
        Diagnostic::error("final callback ADD target overflows")
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
    })
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod compiler_region_index_tests {
    use super::CompilerRegionIndex;
    use image::FinalExecutableRegionOrigin;

    type Row = (FinalExecutableRegionOrigin, usize, usize, &'static str);

    fn fields(row: &Row) -> (FinalExecutableRegionOrigin, usize, usize, &str) {
        (row.0, row.1, row.2, row.3)
    }

    #[test]
    fn direct_sorted_and_unsorted_index_modes_agree_and_ignore_non_compiler_regions() {
        let sorted: [Row; 5] = [
            (FinalExecutableRegionOrigin::CompilerFunction, 0, 16, "f0"),
            (FinalExecutableRegionOrigin::ImportThunk, 16, 24, "f1"),
            (FinalExecutableRegionOrigin::CompilerFunction, 16, 24, "f1"),
            (FinalExecutableRegionOrigin::CompilerFunction, 64, 8, "dup"),
            (FinalExecutableRegionOrigin::CompilerFunction, 64, 8, "dup"),
        ];
        let direct = CompilerRegionIndex::new(&sorted, fields);
        assert!(matches!(direct, CompilerRegionIndex::DirectSorted { .. }));
        assert_eq!(direct.len(), 4);
        assert_eq!(direct.count_matching("f0", 0, 16, fields), 1);
        assert_eq!(direct.count_matching("f1", 16, 24, fields), 1);
        assert_eq!(direct.count_matching("dup", 64, 8, fields), 2);
        assert_eq!(direct.count_matching("missing", 32, 8, fields), 0);

        let mut unsorted = sorted;
        unsorted.reverse();
        let indexed = CompilerRegionIndex::new(&unsorted, fields);
        assert!(matches!(indexed, CompilerRegionIndex::Sorted(_)));
        assert_eq!(indexed.len(), 4);
        assert_eq!(indexed.count_matching("f0", 0, 16, fields), 1);
        assert_eq!(indexed.count_matching("f1", 16, 24, fields), 1);
        assert_eq!(indexed.count_matching("dup", 64, 8, fields), 2);
        assert_eq!(indexed.count_matching("missing", 32, 8, fields), 0);
    }
}
