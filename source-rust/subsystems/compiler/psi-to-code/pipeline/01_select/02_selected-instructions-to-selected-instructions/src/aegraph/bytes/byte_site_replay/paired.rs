// Support for `byte_site_replay`: ensures a body-removal experiment pairs
// against a full-body control with identical serial-0 input records and Psi
// fingerprint.
use super::Coverage;
use wire::digest_encoder::DomainDigestEncoder;

#[derive(Default)]
pub(in crate::aegraph) struct InputPair {
    control: Vec<[u8; 32]>, // Ordered digests of serial-0 input trace records from capture 0
    position: usize,        // Cursor comparing capture 1's serial-0 records against `control`
    fingerprint: Option<[u8; 32]>, // Sealed Psi module fingerprint from capture 0
    checked: usize,         // Number of completed captures (must reach 2 at `finish`)
}

impl InputPair {
    pub(in crate::aegraph) fn observe(&mut self, line: &str) {
        let Some((kind, rest)) = line.split_once(' ') else {
            return;
        };
        if !matches!(
            kind,
            "DAGSTAGE1" | "DAGFUNC1" | "DAGARGS2" | "DAGCALL1" | "DAGCONTRACT1" | "DAGABI1"
        ) {
            return;
        }
        if rest
            .split_once(' ')
            .map(|(serial, _)| serial.parse::<usize>().unwrap())
            != Some(0)
        {
            return;
        }
        let mut digest = DomainDigestEncoder::new(b"omega.selected.paired-input.v1\0");
        digest.raw(line.as_bytes());
        let digest = digest.finish();
        if self.checked == 0 {
            self.control.push(digest);
        } else {
            assert_eq!(
                self.control.get(self.position),
                Some(&digest),
                "changed paired input {kind} at record {}",
                self.position
            );
            self.position += 1;
        }
    }

    pub(in crate::aegraph) fn check(&mut self, coverage: &Coverage) {
        let [input, output] = coverage.plans.as_slice() else {
            panic!("paired check requires one stage per file")
        };
        assert_eq!((input.serial, input.owner, output.owner), (0, 0, 0));
        assert_eq!(input.target, output.target);
        assert!(input.functions > 0 && input.arguments.is_some() && coverage.outputs.is_some());
        let (_, fingerprint) = coverage.source.decode();
        coverage.sealed.main(0, *fingerprint);
        let machines = |serial| {
            let mut ids = coverage
                .functions
                .iter()
                .filter(|row| row.serial == serial)
                .map(|row| row.machine)
                .collect::<Vec<_>>();
            ids.sort_unstable();
            ids
        };
        let original = machines(0);
        let published = machines(output.serial);
        let mut visited = coverage
            .passes
            .iter()
            .map(|(_, visit)| visit.machine)
            .collect::<Vec<_>>();
        visited.sort_unstable();
        assert_eq!(visited, published, "expected one visit per published body");
        if self.checked == 0 {
            assert!(!self.control.is_empty());
            assert_eq!(original, published, "paired control must retain all bodies");
            self.fingerprint = Some(*fingerprint);
        } else {
            assert_eq!(self.checked, 1, "extra paired capture");
            assert_eq!(self.position, self.control.len(), "incomplete paired input");
            assert_eq!(self.fingerprint, Some(*fingerprint), "different paired Psi");
            assert!(
                published.len() < original.len(),
                "no bodies omitted in paired experiment"
            );
        }
        self.checked += 1;
    }

    pub(in crate::aegraph) fn finish(self) {
        assert_eq!(self.checked, 2, "missing paired capture");
        eprintln!("DAG paired inputs records={}", self.position);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paired_input_binds_instruction_number_and_every_operation() {
        let original = "DAGFUNC1 0 18 i0,i1.5.6,t2,";
        let control = || {
            let mut pair = InputPair::default();
            pair.observe(original);
            pair.checked = 1;
            pair
        };
        let mut matching = control();
        matching.observe("DAGFUNC1 19 18 i0,t1,");
        matching.observe(original);
        assert_eq!(matching.position, 1);
        for altered in ["i0,i1.6,t2,", "i0,i1.6.5,t2,", "i0,i3.5.6,t2,"] {
            assert!(
                std::panic::catch_unwind(|| control().observe(&format!("DAGFUNC1 0 18 {altered}")))
                    .is_err()
            );
        }
    }
}
