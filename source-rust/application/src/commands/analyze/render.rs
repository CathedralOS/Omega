// Support submodule for `commands::analyze`: formats analysis reports for brief, summary, detailed, and single-finding views.

use crate::arguments::analyze::View;
use omega_source::analysis::{
    Allocation, AllocationKind, Evidence, Finding, Lifetime, Report, Rule,
};

pub(super) fn print(report: &Report, view: View) {
    println!("Omega source analysis   {}", report.target);
    if let View::Finding(number) = view {
        finding(number, &report.findings[number - 1], true);
        return;
    }
    print!("{} types   {} machines", report.types, report.machines);
    if report.config.sparse || report.config.allocations {
        print!("   {} cyclic regions", report.cycles);
    }
    if let Some(lines) = report.source_lines {
        print!("   {lines} source lines");
    }
    println!();
    // Findings in `report.findings` are grouped in `Rule::ALL` order, so we
    // scan forward with a monotonic `start` cursor rather than filtering the
    // whole slice per rule.
    let mut start = 0;
    let mut omitted = false;
    for rule in Rule::ALL
        .into_iter()
        .filter(|rule| rule.selected(&report.config))
    {
        let count = report.findings[start..]
            .iter()
            .take_while(|row| row.rule() == rule)
            .count();
        let label = match rule {
            Rule::Padding => "Structure padding",
            Rule::Sparse => "Sparse field access",
            Rule::Allocation => "Repeated storage requests",
        };
        println!("  {label:<28}{count}");
        let shown = match view {
            View::Brief => count.min(3),
            View::Summary => 0,
            View::Details => count,
            View::Finding(_) => unreachable!(),
        };
        for (index, row) in report.findings.iter().enumerate().skip(start).take(shown) {
            finding(index + 1, row, matches!(view, View::Details));
        }
        if shown < count && matches!(view, View::Brief) {
            let last = start + count;
            if count - shown == 1 {
                println!("    … 1 more (#{last})");
            } else {
                let first = start + shown + 1;
                println!("    … {} more (#{first}–#{last})", count - shown);
            }
            omitted = true;
        }
        start += count;
    }
    println!(
        "{} {}   {} {} removed",
        report.findings.len(),
        if report.findings.len() == 1 {
            "finding"
        } else {
            "findings"
        },
        report.duplicates,
        if report.duplicates == 1 {
            "duplicate"
        } else {
            "duplicates"
        }
    );
    if !report.findings.is_empty() && matches!(view, View::Brief) {
        print!("Use --finding <number> for evidence");
        if omitted {
            print!(" or --details for all findings");
        }
        println!(".");
    }
}

fn finding(number: usize, row: &Finding, details: bool) {
    print!("    #{number} {}  {}", row.rule().id(), row.subject);
    if let Some(location) = &row.location {
        print!("  {}:{}:{}", location.path, location.line, location.column);
    }
    if !details {
        match &row.evidence {
            Evidence::Padding(data) => {
                println!("  {} → {} bytes if reordered", data.size, data.alternative)
            }
            Evidence::Sparse(data) => println!(
                "  {} / {} bytes of direct fields in {}",
                data.accessed_bytes, data.element_size, data.name
            ),
            Evidence::Allocation(data) => println!(
                "  {:?} request, {} in cycle #{}",
                data.kind,
                bytes(data.requested),
                data.cycle
            ),
        }
        return;
    }
    println!("  [id {}]", row.subject_id);
    println!(
        "      Observation  {:?}    Advice  {:?}",
        row.observation, row.advice
    );
    match &row.evidence {
        Evidence::Padding(data) => {
            println!(
                "      Size  {} bytes    Alignment  {} bytes    Fields  {} bytes",
                data.size, data.alignment, data.storage
            );
            println!(
                "      Interior padding  {} bytes    Trailing padding  {} bytes",
                data.interior, data.trailing
            );
            for field in &data.fields {
                println!(
                    "        {}  offset {}  size {}  alignment {}",
                    field.name, field.offset, field.size, field.alignment
                );
            }
            let order = data
                .order
                .iter()
                .map(|&index| data.fields[index as usize].name.as_str())
                .collect::<Vec<_>>();
            let savings = data.size - data.alternative;
            println!("      Candidate order  {}", order.join(", "));
            println!(
                "      Alternative  {} bytes    Savings  {savings} bytes per instance ({:.2}%)",
                data.alternative,
                percent(savings, data.size)
            );
            println!(
                "      Review ABI, serialization, reflection and cleanup order before reordering."
            );
        }
        Evidence::Sparse(data) => {
            println!(
                "      Cycle  #{}    Element  {} [id {}]",
                data.cycle, data.name, data.element
            );
            println!("      Possible direct fields  {}", data.fields.join(", "));
            println!(
                "      Accessed storage  {} / {} bytes ({:.2}%)",
                data.accessed_bytes,
                data.element_size,
                percent(data.accessed_bytes, data.element_size)
            );
            println!(
                "      This union covers direct projections. Indirect effects and cache traffic are unknown."
            );
            println!(
                "      Measure a separate collection for these fields against the full workload."
            );
        }
        Evidence::Allocation(data) => allocation(data),
    }
}

fn percent(part: u32, total: u32) -> f64 {
    100.0 * f64::from(part) / f64::from(total)
}

fn bytes(count: Option<u64>) -> String {
    count.map_or_else(|| "unknown size".into(), |size| format!("{size} bytes"))
}

fn allocation(data: &Allocation) {
    println!(
        "      Cycle  #{}    Block  #{}    Operation  #{}",
        data.cycle, data.block, data.operation
    );
    match data.max_visits {
        Some(bound) => println!("      Site visits  at most {bound} per machine invocation"),
        None => println!("      Site visits  unknown"),
    }
    let storage = match data.kind {
        AllocationKind::Activation => "activation-local stack storage",
        AllocationKind::Bump => "arena storage",
        AllocationKind::CollectionGrowth => "possible collection growth",
        AllocationKind::VirtualMemory => "virtual memory request",
    };
    println!(
        "      Kind  {:?} ({storage})    Requested  {}",
        data.kind,
        bytes(data.requested)
    );
    if let Some(bound) = data.bound {
        println!("      Bound  {bound} bytes");
    }
    if let Some(via) = &data.via {
        println!("      Via  {via}");
    }
    let advice = match data.lifetime {
        Lifetime::Iteration => {
            "Released on the success path. Check whether the backing is already reused."
        }
        Lifetime::Call => {
            "Confined to the callee. Check whether call-local storage is already reused."
        }
        Lifetime::Activation => {
            "Cannot escape this activation. Check live loans and release points before considering reuse."
        }
        Lifetime::Carried => {
            "Storage may leave this region. Preserve escaping values and their ownership."
        }
        Lifetime::Unknown => {
            "Escape and reuse are unknown. Check ownership and measure actual allocations."
        }
    };
    println!("      Lifetime  {:?}    {advice}", data.lifetime);
}
