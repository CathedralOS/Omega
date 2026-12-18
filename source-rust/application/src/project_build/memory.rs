// Formats opt-in native stack-demand and per-block memory transfer statistics onto the optimization report, doing no work on normal builds.
use product_publication::CompletedProduct;
use std::fmt::Write;

pub(super) fn append(report: &mut String, product: &CompletedProduct) {
    let Some(program) = product.retained_native_program() else {
        return;
    };
    let object = product
        .retained_native_artifact()
        .map(|a| a.object())
        .or_else(|| product.retained_dynamic_elf_artifact().map(|a| a.object()));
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
            for (i, machine) in demand.peak_path().iter().enumerate() {
                if i != 0 {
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
        let provenance = metadata.as_ref().map(|m| m.machine_provenance());
        let path = omega_source::complexity::display_path(module, row.machine);
        let name = provenance
            .and_then(|p| p.exact_name(row.machine))
            .unwrap_or("<generated>");
        let name = if path.is_empty() { name } else { &path };
        let location = provenance
            .and_then(|p| p.source_span(row.machine))
            .map(|s| format!("{}@{}..{}", s.source_id.0, s.span.start, s.span.end))
            .unwrap_or_else(|| "unknown".into());
        let borrowed = module
            .machine(row.machine)
            .map(|m| {
                m.structural_parameters
                    .iter()
                    .filter(|p| {
                        p.access != terminal_psi::StructuralAccess::Owned
                            && module.structural_type(p.structural_type).is_some_and(|t| {
                                matches!(
                                    t.shape,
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
        let mut sites = Vec::new();
        if let Some(machine) = module.machine(row.machine) {
            let mut regions = Vec::new();
            if let Ok(cycles) = terminal_semantics::control_graph::control_cycle_members(machine) {
                for cycle in cycles {
                    if let Some(&first) = cycle.first() {
                        regions.extend(cycle.into_iter().map(|id| (id, first)));
                    }
                }
                regions.sort_unstable();
            }
            for b in &machine.blocks {
                let region = regions
                    .binary_search_by_key(&b.id, |r| r.0)
                    .ok()
                    .map(|i| regions[i].1);
                let ids = b
                    .operations
                    .iter()
                    .map(|op| terminal_work::WorkChargeSite::Operation(op.id))
                    .chain(
                        b.terminator
                            .edges()
                            .map(terminal_work::WorkChargeSite::Edge),
                    );
                sites.extend(ids.map(|id| (id, (b.id, region))));
            }
            sites.sort_unstable();
        }
        for block in row.blocks {
            let ids = block
                .operations
                .into_iter()
                .map(terminal_work::WorkChargeSite::Operation)
                .chain(
                    block
                        .edges
                        .into_iter()
                        .map(terminal_work::WorkChargeSite::Edge),
                );
            let mut origins: Vec<_> = ids
                .filter_map(|id| {
                    sites
                        .binary_search_by_key(&id, |s| s.0)
                        .ok()
                        .map(|i| sites[i].1)
                })
                .collect();
            origins.sort_unstable();
            origins.dedup();
            let mut psi = String::new();
            for (id, cycle) in origins {
                if !psi.is_empty() {
                    psi.push(',');
                }
                let _ = write!(psi, "b{}", id.get());
                if let Some(cycle) = cycle {
                    let _ = write!(psi, "/cycle{}", cycle.get());
                }
            }
            if psi.is_empty() {
                psi.push_str("unknown");
            }
            let t = block.transfers;
            let count: u64 = t.stores.iter().sum();
            let distinct = t
                .distinct_bytes
                .map_or_else(|| "unknown".into(), |n| n.to_string());
            // `t.stores` buckets store counts by log2 transfer width (1, 2, 4, 8, 16, 32 bytes),
            // so shifting each bucket count by its index sums total bytes stored.
            let bytes: u64 = t.stores.iter().enumerate().map(|(i, n)| n << i).sum();
            let _ = write!(
                report,
                "\n    b{} +{:#x} psi={psi} loads={:?} stores={:?} store_count={count} store_bytes={bytes} distinct_bytes={distinct} sp_stores={} zero_stores={} zero_backedges={} repeat_candidates={} unclassified={}",
                block.block,
                block.function_offset,
                t.loads,
                t.stores,
                t.stack_stores,
                t.zero_stores,
                t.zero_backedges,
                t.repeat_candidates,
                t.unclassified
            );
        }
    }
}
