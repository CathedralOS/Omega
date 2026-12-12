//! Opt-in readback for human build statistics. No extra work on a normal build.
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
        let name = provenance
            .and_then(|p| p.exact_name(row.machine))
            .unwrap_or("<generated>");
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
        for block in row.blocks {
            let t = block.transfers;
            let count: u64 = t.stores.iter().sum();
            let distinct = t
                .distinct_bytes
                .map_or_else(|| "unknown".into(), |n| n.to_string());
            let bytes: u64 = t.stores.iter().enumerate().map(|(i, n)| n << i).sum();
            let _ = write!(
                report,
                "\n    b{} +{:#x} loads={:?} stores={:?} store_count={count} store_bytes={bytes} distinct_bytes={distinct} sp_stores={} zero_stores={} zero_backedges={} repeat_candidates={} unclassified={}",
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
