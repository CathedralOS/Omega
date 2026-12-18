// Opt-in `OMEGA_RECOVERY_TRACE` and `OMEGA_RECOVERY_PRIORITY` diagnostics for
// observing and reordering recovery candidates within one compilation without
// bypassing any rewrite legality check.
use super::VirtualRegisterId;

pub(super) fn enabled() -> bool {
    std::env::var_os("OMEGA_RECOVERY_TRACE").is_some()
}

pub(super) fn event(description: std::fmt::Arguments<'_>) {
    if enabled() {
        eprintln!("recovery {description}");
    }
}

pub(super) fn priorities() -> Vec<VirtualRegisterId> {
    if !enabled() {
        return Vec::new();
    }
    std::env::var("OMEGA_RECOVERY_PRIORITY")
        .ok()
        .and_then(|list| parse_priorities(&list))
        .unwrap_or_default()
}

#[cfg(test)]
use super::selection::consider;

// Cap priority overrides at 8 registers and reject the entire list on any
// malformed entry so partial parses never silently skew an experiment.
fn parse_priorities(list: &str) -> Option<Vec<VirtualRegisterId>> {
    let mut priorities = Vec::new();
    for item in list.split(',') {
        if priorities.len() == 8 {
            return None;
        }
        priorities.push(VirtualRegisterId(item.parse().ok()?));
    }
    Some(priorities)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_offered_candidates_can_override_the_default() {
        let priorities = parse_priorities("7,3,8").unwrap();
        let mut best = None;
        consider(&priorities, &mut best, VirtualRegisterId(2));
        assert_eq!(best, None);
        for candidate in [8, 3, 8, 9] {
            consider(&priorities, &mut best, VirtualRegisterId(candidate));
        }
        assert_eq!(
            best.map(|index| priorities[index]),
            Some(VirtualRegisterId(3))
        );
    }

    #[test]
    fn malformed_or_excessive_priorities_fall_back_as_a_unit() {
        assert_eq!(
            parse_priorities("8,3"),
            Some(vec![VirtualRegisterId(8), VirtualRegisterId(3)])
        );
        for invalid in ["", "8,", "1,-2", "2,bad", "1,2,3,4,5,6,7,8,9"] {
            assert_eq!(parse_priorities(invalid), None);
        }
    }
}
