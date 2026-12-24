// Validated linked-image code layout metadata exposed to native-layout inspection.

use crate::boundary::errors::TerminalInterpretError;
use semantic_vocabulary::MachineId;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TerminalNativeCodeRegion {
    pub base: u64,   // Non-zero start address of the emitted code region.
    pub length: u64, // Non-zero byte length; base + length must not overflow u64.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalNativeCodeLayout {
    pub machine: MachineId,
    pub entry: u64, // Non-zero entry address; must fall inside one of `regions`.
    pub regions: Vec<TerminalNativeCodeRegion>, // Strictly increasing, non-overlapping regions.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalNativeCodeLayoutEnvironment {
    terminal_psi: terminal_psi::TerminalPsiIdentity,
    target: std::sync::Arc<str>,
    native_artifact: [u8; 32], // Non-zero digest tying these layouts to one linked image.
    layouts: Vec<TerminalNativeCodeLayout>, // Sorted by `machine` with no duplicate IDs.
}

impl TerminalNativeCodeLayoutEnvironment {
    pub fn linked_image(
        terminal_psi: terminal_psi::TerminalPsiIdentity,
        target: &str,
        native_artifact: [u8; 32],
        mut layouts: Vec<TerminalNativeCodeLayout>,
    ) -> Result<Self, TerminalInterpretError> {
        let invalid = || {
            TerminalInterpretError::UnsupportedSemanticVariant(
                "native layout supply has invalid completed-image metadata",
            )
        };
        if target.is_empty() || native_artifact == [0; 32] {
            return Err(invalid());
        }
        if !layouts.is_sorted_by_key(|layout| layout.machine) {
            layouts.sort_unstable_by_key(|layout| layout.machine);
        }
        let mut previous_machine = None;
        for layout in &layouts {
            if previous_machine == Some(layout.machine) || layout.entry == 0 {
                return Err(invalid());
            }
            previous_machine = Some(layout.machine);
            let mut previous_end = None;
            let mut contains_entry = false;
            for region in &layout.regions {
                let end = region.base.checked_add(region.length).ok_or_else(invalid)?;
                if region.base == 0
                    || region.length == 0
                    || previous_end.is_some_and(|previous| region.base <= previous)
                {
                    return Err(invalid());
                }
                contains_entry |= region.base <= layout.entry && layout.entry < end;
                previous_end = Some(end);
            }
            if !contains_entry {
                return Err(invalid());
            }
        }
        Ok(Self {
            terminal_psi,
            target: std::sync::Arc::from(target),
            native_artifact,
            layouts,
        })
    }

    pub(crate) fn accepts(
        &self,
        code: terminal_codec::TerminalExecutionIdentity,
        target: &str,
    ) -> bool {
        code == terminal_codec::TerminalExecutionIdentity::portable(self.terminal_psi)
            && self.target.as_ref() == target
    }

    pub(crate) fn layouts(&self) -> &[TerminalNativeCodeLayout] {
        &self.layouts
    }

    // Bounds-check endpoints and try a direct 1-based dense index before binary search.
    pub(crate) fn layout(&self, machine: MachineId) -> Option<&TerminalNativeCodeLayout> {
        let first = self.layouts.first()?;
        if machine < first.machine {
            return None;
        }
        if machine == first.machine {
            return Some(first);
        }
        let last_index = self.layouts.len() - 1;
        if last_index == 0 {
            return None;
        }
        let last = &self.layouts[last_index];
        if machine > last.machine {
            return None;
        }
        if machine == last.machine {
            return Some(last);
        }
        if last_index <= 1 {
            return None;
        }
        if let Ok(dense_index) = usize::try_from(machine.get() - 1)
            && let Some(candidate) = self.layouts.get(dense_index)
            && candidate.machine == machine
        {
            return Some(candidate);
        }
        self.layouts[1..last_index]
            .binary_search_by_key(&machine, |layout| layout.machine)
            .ok()
            .map(|offset| &self.layouts[offset + 1])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn valid_layout(machine_number: u64, base: u64) -> TerminalNativeCodeLayout {
        TerminalNativeCodeLayout {
            machine: MachineId::new(machine_number).unwrap(),
            entry: base + 16,
            regions: vec![
                TerminalNativeCodeRegion { base, length: 64 },
                TerminalNativeCodeRegion {
                    base: base + 128,
                    length: 32,
                },
            ],
        }
    }

    #[test]
    fn linked_image_sorts_validates_and_looks_up_layouts() {
        let identity = terminal_psi::TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([7; 32]),
        };
        let environment = TerminalNativeCodeLayoutEnvironment::linked_image(
            identity,
            "aarch64-apple-darwin",
            [1; 32],
            vec![valid_layout(5, 8192), valid_layout(2, 4096)],
        )
        .unwrap();
        assert_eq!(
            environment
                .layout(MachineId::new(2).unwrap())
                .unwrap()
                .entry,
            4112
        );
        assert_eq!(
            environment
                .layout(MachineId::new(5).unwrap())
                .unwrap()
                .entry,
            8208
        );
        assert!(environment.layout(MachineId::new(1).unwrap()).is_none());
        assert!(environment.layout(MachineId::new(3).unwrap()).is_none());
        assert!(environment.layout(MachineId::new(9).unwrap()).is_none());

        let dense_environment = TerminalNativeCodeLayoutEnvironment::linked_image(
            identity,
            "aarch64-apple-darwin",
            [1; 32],
            vec![
                valid_layout(1, 4096),
                valid_layout(2, 8192),
                valid_layout(3, 12288),
            ],
        )
        .unwrap();
        assert_eq!(
            dense_environment
                .layout(MachineId::new(2).unwrap())
                .unwrap()
                .entry,
            8208
        );
        assert!(
            dense_environment
                .layout(MachineId::new(4).unwrap())
                .is_none()
        );

        assert!(
            TerminalNativeCodeLayoutEnvironment::linked_image(
                identity,
                "",
                [1; 32],
                vec![valid_layout(1, 4096)],
            )
            .is_err()
        );
        assert!(
            TerminalNativeCodeLayoutEnvironment::linked_image(
                identity,
                "aarch64-apple-darwin",
                [0; 32],
                vec![valid_layout(1, 4096)],
            )
            .is_err()
        );
        assert!(
            TerminalNativeCodeLayoutEnvironment::linked_image(
                identity,
                "aarch64-apple-darwin",
                [1; 32],
                vec![valid_layout(2, 4096), valid_layout(2, 8192)],
            )
            .is_err()
        );
    }
}
