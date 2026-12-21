use std::fmt::Write;

const KNOWN_GAPS: &str = include_str!("KNOWN_GAPS.txt");

#[test]
fn standard_modules() {
    let root = super::harness::repo_root().join("source/library/hardware/simd");
    let mut missing = Vec::new();
    for (family, sizes) in [
        ('f', &[32, 64][..]),
        ('i', &[8, 16, 32, 64][..]),
        ('u', &[8, 16, 32, 64][..]),
    ] {
        for size in sizes {
            for width in [128, 256, 512] {
                let module = format!("{family}{size}x{}", width / size);
                if !root.join(format!("{module}.omg")).try_exists().unwrap() {
                    missing.push(module);
                }
            }
        }
    }
    assert!(
        missing.is_empty(),
        "Missing standard SIMD modules: {missing:?}"
    );
}

#[derive(Default)]
pub struct Ledger {
    rows: Vec<(String, String, String, String)>,
}

impl Ledger {
    pub fn extend(&mut self, other: Self) {
        self.rows.extend(other.rows);
    }

    pub fn record(&mut self, target: &str, module: &str, name: &str, reason: &str) {
        self.rows
            .push((target.into(), module.into(), reason.into(), name.into()));
    }

    pub fn verify(mut self) {
        self.rows.sort();
        let mut actual = String::new();
        for group in self
            .rows
            .chunk_by(|left, right| left.0 == right.0 && left.1 == right.1 && left.2 == right.2)
        {
            let (target, module, reason, _) = &group[0];
            write!(actual, "{target} {module} | {reason} |").unwrap();
            for (_, _, _, name) in group {
                write!(actual, " {name}").unwrap();
            }
            actual.push('\n');
        }
        let expected = KNOWN_GAPS.replace("\r\n", "\n");
        if actual != expected {
            let mut changes = String::new();
            for line in expected
                .lines()
                .filter(|line| !actual.lines().any(|other| other == *line))
            {
                writeln!(changes, "- {line}").unwrap();
            }
            for line in actual
                .lines()
                .filter(|line| !expected.lines().any(|other| other == *line))
            {
                writeln!(changes, "+ {line}").unwrap();
            }
            panic!("SIMD lowering changed. Fix regressions and remove resolved gaps.\n{changes}");
        }
    }
}
