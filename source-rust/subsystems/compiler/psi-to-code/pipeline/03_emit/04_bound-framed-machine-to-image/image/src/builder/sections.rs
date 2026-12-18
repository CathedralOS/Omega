// Extracts `.bss` byte size and alignment from an `ObjectPlan` section table.

use native_object::{ObjectPlan, SectionKind};

pub(super) fn bss_layout(object: &ObjectPlan) -> (usize, usize) {
    object
        .layout
        .sections
        .iter()
        .find(|(_, section)| section.kind == SectionKind::Bss)
        .map_or((0, 1), |(_, section)| (section.size, section.alignment))
}
