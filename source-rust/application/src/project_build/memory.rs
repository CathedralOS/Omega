// Formats opt-in native stack-demand and per-block memory transfer statistics onto the optimization report, doing no work on normal builds.
use product_publication::CompletedProduct;
use std::fmt::Write;

pub(super) fn append(report: &mut String, product: &CompletedProduct) {
    let Some(program) = product.retained_native_program() else {
        return;
    };
    let object = product
        .retained_native_artifact()
        .map(|artifact| artifact.object())
        .or_else(|| {
            product
                .retained_dynamic_elf_artifact()
                .map(|artifact| artifact.object())
        });
    let Some(object) = object else {
        report.push_str("\nnative-memory unavailable for this product");
        return;
    };
    let metadata = program.psi_artifact().publication_metadata();
    let _ = write!(
        report,
        "\nnative-memory artifact={} arch={:?} scope=root static widths=1,2,4,8,16,32",
        program.identity(),
        object.target().architecture
    );
    match object.entry_stack_demand() {
        Ok(demand) => {
            let _ = write!(
                report,
                "\nentry-stack known_bytes={} host_frames_unknown={} peak_path=",
                demand.known_stack_bytes(),
                demand.requires_host_stack()
            );
            for (step_index, machine) in demand.peak_path().iter().enumerate() {
                if step_index != 0 {
                    report.push_str("->");
                }
                let _ = write!(report, "m{}", machine.get());
            }
        }
        Err(reason) => {
            let _ = write!(report, "\nentry-stack unknown ({reason})");
        }
    }
    let module = program.psi_artifact().semantic_module();
    let Some(rows) = object.memory_statistics() else {
        report.push_str("\ntransfer widths unavailable");
        return;
    };
    for row in rows {
        let provenance = metadata
            .as_ref()
            .map(|publication| publication.machine_provenance());
        let path = omega_source::complexity::display_path(module, row.machine);
        let name = provenance
            .and_then(|table| table.exact_name(row.machine))
            .unwrap_or("<generated>");
        let name = if path.is_empty() { name } else { &path };
        let location = provenance
            .and_then(|table| table.source_span(row.machine))
            .map(|span| {
                format!(
                    "{}@{}..{}",
                    span.source_id.0, span.span.start, span.span.end
                )
            })
            .unwrap_or_else(|| "unknown".into());
        let borrowed = module
            .machine(row.machine)
            .map(|machine| {
                machine
                    .structural_parameters
                    .iter()
                    .filter(|parameter| {
                        parameter.access != terminal_psi::StructuralAccess::Owned
                            && module
                                .structural_type(parameter.structural_type)
                                .is_some_and(|structural_type| {
                                    matches!(
                                        structural_type.shape,
                                        terminal_psi::StructuralTypeShape::ByteSequence(_)
                                            | terminal_psi::StructuralTypeShape::ElementView { .. }
                                    )
                                })
                    })
                    .count()
                    .to_string()
            })
            .unwrap_or_else(|| "unknown".into());
        let _ = write!(
            report,
            "\n  m{} {name} source={location} borrowed_views={borrowed} frame_bytes={} local_slots={} largest_slot_bytes={} copy_sites={} clear_sites={} temporary_sites={}",
            row.machine.get(),
            row.frame_bytes,
            row.local_slots,
            row.largest_slot_bytes,
            row.copies,
            row.clears,
            row.temporary_sites
        );
        for (target, live) in row.calls {
            let _ = write!(
                report,
                "\n    call m{} caller_live_bytes={live}",
                target.get()
            );
        }
        let mut site_origins = Vec::new();
        if let Some(machine) = module.machine(row.machine) {
            let mut cycle_membership = Vec::new();
            if let Ok(cycles) = terminal_semantics::control_graph::control_cycle_members(machine) {
                for cycle in cycles {
                    if let Some(&representative_block) = cycle.first() {
                        cycle_membership.extend(
                            cycle
                                .into_iter()
                                .map(|block_id| (block_id, representative_block)),
                        );
                    }
                }
                cycle_membership.sort_unstable();
            }
            for block in &machine.blocks {
                let cycle_representative = cycle_membership
                    .binary_search_by_key(&block.id, |entry| entry.0)
                    .ok()
                    .map(|index| cycle_membership[index].1);
                let charge_sites = block
                    .operations
                    .iter()
                    .map(|operation| terminal_work::WorkChargeSite::Operation(operation.id))
                    .chain(
                        block
                            .terminator
                            .edges()
                            .map(terminal_work::WorkChargeSite::Edge),
                    );
                site_origins.extend(
                    charge_sites.map(|charge_site| (charge_site, (block.id, cycle_representative))),
                );
            }
            site_origins.sort_unstable();
        }
        for block in row.blocks {
            let charge_sites = block
                .operations
                .into_iter()
                .map(terminal_work::WorkChargeSite::Operation)
                .chain(
                    block
                        .edges
                        .into_iter()
                        .map(terminal_work::WorkChargeSite::Edge),
                );
            let mut origins: Vec<_> = charge_sites
                .filter_map(|charge_site| {
                    site_origins
                        .binary_search_by_key(&charge_site, |entry| entry.0)
                        .ok()
                        .map(|index| site_origins[index].1)
                })
                .collect();
            origins.sort_unstable();
            origins.dedup();
            let mut psi_origins = String::new();
            for (block_id, cycle_representative) in origins {
                if !psi_origins.is_empty() {
                    psi_origins.push(',');
                }
                let _ = write!(psi_origins, "b{}", block_id.get());
                if let Some(cycle_representative) = cycle_representative {
                    let _ = write!(psi_origins, "/cycle{}", cycle_representative.get());
                }
            }
            if psi_origins.is_empty() {
                psi_origins.push_str("unknown");
            }
            let transfers = block.transfers;
            let store_count: u64 = transfers.stores.iter().sum();
            let distinct_byte_count = transfers
                .distinct_bytes
                .map_or_else(|| "unknown".into(), |byte_count| byte_count.to_string());
            // `transfers.stores` buckets store counts by log2 transfer width (1, 2, 4, 8, 16, 32 bytes),
            // so shifting each bucket count by its index sums total bytes stored.
            let stored_bytes: u64 = transfers
                .stores
                .iter()
                .enumerate()
                .map(|(width_exponent, store_count)| store_count << width_exponent)
                .sum();
            let _ = write!(
                report,
                "\n    b{} +{:#x} psi={psi_origins} loads={:?} stores={:?} store_count={store_count} store_bytes={stored_bytes} distinct_bytes={distinct_byte_count} sp_stores={} zero_stores={} zero_backedges={} repeat_candidates={} unclassified={}",
                block.block,
                block.function_offset,
                transfers.loads,
                transfers.stores,
                transfers.stack_stores,
                transfers.zero_stores,
                transfers.zero_backedges,
                transfers.repeat_candidates,
                transfers.unclassified
            );
        }
    }
}
