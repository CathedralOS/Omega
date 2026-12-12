//! External benchmark summaries. Keep every case separate, including
//! siblings that share an executable. These screens are advisory only.
use std::{fmt::Write, io::Read, path::Path};

const COLUMNS: &str =
    "case\tn\ta1_ns\tb1_ns\tb2_ns\ta2_ns\ta_cycles\tb_cycles\ta_ref_ns\tb_ref_ns\taa1_ns\taa2_ns";

pub(super) fn read(path: &Path, key: &str) -> Result<(String, bool), String> {
    const LIMIT: u64 = 4 * 1024 * 1024;
    let file = std::fs::File::open(path).map_err(|e| e.to_string())?;
    let mut text = String::new();
    file.take(LIMIT + 1)
        .read_to_string(&mut text)
        .map_err(|e| e.to_string())?;
    if text.len() as u64 > LIMIT {
        return Err("measurement file exceeds 4 MiB".into());
    }
    compare(&text, key)
}

fn compare(text: &str, key: &str) -> Result<(String, bool), String> {
    let mut lines = text.lines();
    if lines.next() != Some(key) {
        return Err("target or Psi program fingerprints differ".into());
    }
    if lines.next() != Some(COLUMNS) {
        return Err(format!("expected columns {COLUMNS}"));
    }
    let mut report = String::from("External measurements · percent change · positive is slower\n");
    let mut cases = Vec::new();
    let mut review = false;
    for (index, line) in lines.enumerate() {
        let invalid = || format!("invalid measurement on line {}", index + 3);
        let mut fields = line.split('\t');
        let name = fields
            .next()
            .filter(|s| !s.is_empty() && !s.contains(char::is_control))
            .ok_or_else(invalid)?;
        let n = fields
            .next()
            .and_then(|s| s.parse::<u64>().ok())
            .filter(|n| *n >= 2 && n.is_multiple_of(2))
            .ok_or_else(invalid)?;
        let mut values = [0.0; 10];
        for v in &mut values {
            *v = fields
                .next()
                .and_then(|s| s.parse::<f64>().ok())
                .filter(|x| x.is_finite() && *x >= 0.0)
                .ok_or_else(invalid)?;
        }
        if fields.next().is_some() {
            return Err(invalid());
        }
        cases.push(name);
        if values.contains(&0.0) {
            let _ = writeln!(report, "  {name} n={n} unresolved (zero measurement)");
            continue;
        }
        let [a1, b1, b2, a2, ac, bc, ar, br, c1, c2] = values;
        let baseline = a1.midpoint(a2);
        let ratio = b1.midpoint(b2) / baseline;
        let [wall, cycles, relative, noise] =
            [ratio, bc / ac, ratio * (ar / br), c2 / c1].map(|x| (x - 1.0) * 100.0);
        if ![wall, cycles, relative, noise]
            .iter()
            .all(|x| x.is_finite())
        {
            return Err(invalid());
        }
        let verdict = if baseline < 10_000.0 || c1 < 10_000.0 {
            "below floor"
        } else if noise.abs() >= 5.0 {
            "noisy control"
        } else if wall >= 5.0 && cycles >= 5.0 && relative >= 5.0 && b1 > a1 && b2 > a2 {
            review = true;
            "regression"
        } else if wall <= -5.0 && cycles <= -5.0 && relative <= -5.0 && b1 < a1 && b2 < a2 {
            "improvement"
        } else {
            "unresolved"
        };
        let _ = writeln!(
            report,
            "  {name} n={n} wall={wall:+.2}% cycles={cycles:+.2}% relative={relative:+.2}% same_binary={noise:+.2}% {verdict}"
        );
    }
    cases.sort_unstable();
    if cases.is_empty() || cases.windows(2).any(|w| w[0] == w[1]) {
        return Err("expected distinct nonempty case names".into());
    }
    Ok((report, review))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sibling_and_control_remain_visible() {
        let rows = format!(
            "pair\n{COLUMNS}\nramp\t32\t20000\t17000\t18000\t20000\t90\t70\t50\t50\t20000\t20100\nnoise\t32\t20000\t24000\t22000\t20000\t70\t90\t50\t50\t20000\t20100"
        );
        let (text, review) = compare(&rows, "pair").unwrap();
        assert!(review && text.contains("improvement") && text.contains("regression"));
        let (text, review) = compare(&rows.replace("20100", "23000"), "pair").unwrap();
        assert!(!review && text.contains("noisy control"));
        assert!(compare(&rows, "stale").is_err());
        assert!(compare(&rows.replace("24000", "NaN"), "pair").is_err());
        assert!(compare(&rows.replace("ramp", "noise"), "pair").is_err());
    }
}
