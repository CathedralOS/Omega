// Instantiates the `CopyKernel` and `WordKernel` Lean 4 proof obligations from audited
// register rows, passing only parsed decimal integers so trace text never enters Lean raw.
use super::{Row, literal_word, rows};
use std::fmt::Write as _;
use std::process::{Command, Stdio};

#[derive(Default)]
pub(crate) struct Batch {
    statements: Vec<std::sync::Arc<str>>, // Deduplicated Lean `example` obligations piped to `lean --stdin`.
    changed: usize, // Copy-only regions where emitted instructions differ from incoming.
    rewrites: usize, // Copy-only `rewrite` regions proved `Optimal` (not just `Preserves`).
    outside: usize, // Regions outside the selected Lean scope (non-scalar or non-copy).
    words: usize,   // Non-copy scalar regions delegated to `word_kernel::statement`.
}

fn pure(kind: &str) -> bool {
    kind == "CopyI64" || literal_word(kind).is_some()
}

fn program(sequence: &[Row<'_>]) -> String {
    let mut result = String::from("[");
    for (position, row) in sequence.iter().enumerate() {
        if position != 0 {
            result.push(',');
        }
        write!(result, "⟨{},", row.destination).unwrap();
        match row.reads.as_slice() {
            [source] if row.kind == "CopyI64" => write!(result, ".input {source}").unwrap(),
            [] => write!(
                result,
                ".literal {}",
                literal_word(row.kind).expect("expected literal")
            )
            .unwrap(),
            _ => panic!("unsupported retained copy or literal"),
        }
        result.push('⟩');
    }
    result.push(']');
    result
}

fn sequence<'row>(text: &'row str, live: &str) -> Vec<Row<'row>> {
    let result = rows(text, "0", live, None).expect("invalid scalar program");
    for fields in text.split_terminator(';') {
        assert_eq!(fields.split('~').nth(7), Some("[]"), "unexpected clobber");
    }
    result
}

impl Batch {
    pub(crate) fn observe(&mut self, line: &str, all: bool) {
        let mut fields = line.split(' ');
        assert_eq!(
            fields.next(),
            Some("DAGBYTES5"),
            "Lean requires indexed captures"
        );
        let witness = fields.nth(6).unwrap();
        let parts = witness.split('!').collect::<Vec<_>>();
        let [class, live, constants, original, _, emitted] = parts.as_slice() else {
            panic!("invalid witness")
        };
        // Membership depends only on the original program. Never let a
        // changed or missing output silently shrink the proof population.
        let copies = original
            .split_terminator(';')
            .all(|row| pure(row.split('~').nth(1).unwrap()));
        if *class != "0" || (!copies && !all) {
            self.outside += 1;
            return;
        }
        let incoming = if copies {
            sequence(original, live)
        } else {
            rows(original, class, live, None).unwrap()
        };
        assert!(!incoming.is_empty());
        let mut dead = Vec::new();
        for (position, row) in incoming.iter().enumerate() {
            assert!(
                !incoming[..position]
                    .iter()
                    .any(|prior| prior.destination == row.destination),
                "ambiguous use census"
            );
            let internal = incoming
                .iter()
                .flat_map(|other| &other.reads)
                .filter(|&&source| source == row.destination)
                .count();
            assert!(row.uses >= internal, "inconsistent copy use census");
            if row.uses == internal {
                dead.push(row.destination);
            }
        }
        let mode = fields.next();
        if !copies {
            assert!(
                matches!((mode, *emitted), (Some("keep"), "="))
                    || (mode == Some("rewrite") && *emitted != "=")
            );
            self.statements
                .push(std::sync::Arc::from(super::word_kernel::statement(
                    &incoming, live, constants, emitted, dead,
                )));
            self.words += 1;
            return;
        }
        let before = program(&incoming);
        let (after, property, proof) = match (mode, *emitted) {
            (Some("keep"), "=") => (before.clone(), "Preserves", "sound"),
            (Some("rewrite"), text) if text != "=" => {
                self.rewrites += 1;
                (program(&sequence(text, live)), "Optimal", "optimal")
            }
            _ => panic!("missing retained copy program"),
        };
        self.changed += usize::from(before != after);
        // A fresh register above the u32 inventory cannot be dead or
        // written by either program. Prove the perturbed program fails.
        self.statements.push(std::sync::Arc::from(format!(
            "example : {property} {before} {after} {dead:?} := {proof} _ _ _ (by decide +kernel)\nexample : accepts {before} ({after} ++ [⟨4294967296,.input 0⟩]) {dead:?} = false := by decide +kernel"
        )));
    }

    pub(crate) fn finish(mut self, regions: usize, require_all: bool) {
        let count = self.statements.len();
        assert_eq!(count + self.outside, regions, "missing proof population");
        assert!(self.changed > 0, "no changed copy programs");
        self.statements.sort_unstable();
        self.statements.dedup();
        assert!(
            !require_all || self.outside == 0,
            "regions without a Lean proof"
        );
        let mut child = Command::new("lean")
            .args(["-j1", "-DwarningAsError=true", "--stdin"])
            .stdin(Stdio::piped())
            .spawn()
            .expect("Lean 4 required on PATH");
        fn emit(statements: &[std::sync::Arc<str>], output: &mut impl std::io::Write) {
            writeln!(
                output,
                "{}\n{}\nopen CopyKernel",
                include_str!("WordKernel.lean"),
                include_str!("CopyKernel.lean")
            )
            .unwrap();
            for statement in statements {
                writeln!(output, "{statement}").unwrap();
            }
        }
        emit(&self.statements, &mut child.stdin.take().unwrap());
        assert!(
            child.wait().unwrap().success(),
            "Lean rejected a region certificate"
        );
        if let Some(path) = std::env::var_os("OMEGA_DAG_LEAN_FILE") {
            let mut file =
                std::fs::File::create_new(path).expect("expected a new Lean evidence file");
            emit(&self.statements, &mut file);
        }
        eprintln!(
            "DAG Lean proved={count} word_regions={} minimum_copy_writes={} changed_copies={} distinct={} outside={}",
            self.words,
            self.rewrites,
            self.changed,
            self.statements.len(),
            self.outside
        );
    }
}

#[test]
fn membership_cannot_depend_on_the_replacement() {
    let row = "0~CopyI64~0.0.Use,1.0.Def,~1~3~[]~[]~[]~;";
    let line = format!("DAGBYTES5 X86_64 1 0 0 1 - 0![]!!{row}!0,!{row} rewrite");
    let mut batch = Batch::default();
    batch.observe(&line, false);
    assert_eq!(batch.statements.len(), 1);
    assert!(std::panic::catch_unwind(|| batch.finish(1, false)).is_err());
    for changed in [
        line.replace("!0,!0~CopyI64", "!0,!0~Other"),
        line.replace("rewrite", "keep"),
        line.replace("DAGBYTES5", "DAGBYTES4"),
    ] {
        assert!(std::panic::catch_unwind(|| Batch::default().observe(&changed, false)).is_err());
    }
}
