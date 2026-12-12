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
    let Some(rows) = object.memory_statistics() else {
        report.push_str("\ntransfer widths unavailable");
        return;
    };
    for row in rows {
        let name = metadata
            .as_ref()
            .map(|m| m.machine_provenance().label(row.machine))
            .unwrap_or_default();
        let _ = write!(
            report,
            "\n  m{} {name} frame_bytes={} local_slots={} copy_sites={} clear_sites={} temporary_sites={}",
            row.machine.get(),
            row.frame_bytes,
            row.local_slots,
            row.copies,
            row.clears,
            row.temporary_sites
        );
        for block in row.blocks {
            let t = block.transfers;
            let bytes: u64 = t.stores.iter().enumerate().map(|(i, n)| n << i).sum();
            let _ = write!(
                report,
                "\n    b{} +{:#x} loads={:?} stores={:?} store_bytes={bytes} sp_stores={} zero_stores={} repeat_candidates={} unclassified={}",
                block.block,
                block.function_offset,
                t.loads,
                t.stores,
                t.stack_stores,
                t.zero_stores,
                t.repeat_candidates,
                t.unclassified
            );
        }
    }
}
